import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def s12871 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 720966) (lf 57349) (lf 57349)) (lf 134702322458773) (lf 1144050110474928310) (lf 85221278531592)) (node (lf 95118293049477) (lf 17114341567) (lf 3178821) (lf 1107970730417373204)) (node (lf 1269899) (lf 5973401673) (lf 1335368) (lf 129752774836294)) (node (lf 92919941079177) (lf 16577781927) (lf 139649520484396) (lf 1062926485121859596))) (node (node (lf 2483101701) (lf 135801968320663) (lf 140204511772862) (lf 698139315498287116)) (node (lf 122893) (lf 97926681115941660810297348) (lf 3260777) (lf 1044925283906158628)) (node (lf 303139) (lf 942187) (lf 117658213859356) (lf 1062977065811017832)) (node (lf 7315234853) (lf 1941613) (lf 117659824472116) (lf 7231952420594004721684))) (node (node (lf 1105927) (lf 105565532897460) (lf 3490073) (lf 698139315632504846)) (node (lf 98966046916740) (lf 57729259986953) (lf 3187075) (lf 16845684774)) (node (lf 1368103) (lf 7047258149) (lf 95668786282536) (lf 5534689829625983565832)) (node (lf 1071961176664260774) (lf 69826438291503) (lf 117653516222536) (lf 11006427172))) (node (node (lf 598025) (lf 4094074909) (lf 3162407) (lf 1130538755930636302)) (node (lf 5972877321) (lf 64327403610181) (lf 878297596391964716) (lf 107762542116932)) (node (lf 31338833174565) (lf 1892455) (lf 810742498443296812) (lf 74772696842248)) (node (lf 3691421747) (lf 68727329415253) (lf 17046683760) (lf 1107986671322464312)))) (node (node (node (node (lf 1138821) (lf 15838576710) (lf 1138821) (lf 1138821)) (lf 1098979476296204436) (lf 1040507) (lf 1044920334828765192)) (node (lf 94568470126730) (lf 17114325167) (lf 3162439) (lf 882790749182656534)) (node (lf 10478164998020038606860) (lf 1728715) (lf 16912769148) (lf 138005084799046)) (node (lf 128104447402121) (lf 13282128667113555558440) (lf 963865983540854830) (lf 90169483231246))) (node (node (lf 4630683653) (lf 1515577) (lf 3195139) (lf 1130494775330652172)) (node (lf 82814444134824463330082835) (lf 125357547602052) (lf 3195245) (lf 16845668388)) (node (lf 1400995) (lf 1990885) (lf 94568603549726) (lf 1130538761970434152)) (node (lf 95119165653132) (lf 62129722466349) (lf 12214403126) (lf 9076861015148939018260))) (node (node (lf 1543626759) (lf 1564843) (lf 3490077) (lf 1130494775464869902)) (node (lf 3691175955) (lf 57730333745161) (lf 3416479) (lf 138001057890360)) (node (lf 88859811120682653817520134) (lf 7852564517) (lf 105564391079976) (lf 6789077433839769534472)) (node (lf 385065) (lf 17114718383) (lf 16912449608) (lf 130852890460196))) (node (node (lf 92368171745412) (lf 8389107741) (lf 3244337) (lf 1130494775867523092)) (node (lf 5973155861) (lf 64327135043605) (lf 107213927055404) (lf 1062957274601717828)) (node (lf 2751782921) (lf 7047274535) (lf 105564659515436) (lf 1062924286098604040)) (node (lf 16308920467) (lf 138554908754148) (lf 698136016694919176) (lf 130854232637496)))) (node (node (node (node (lf 1138823) (lf 1099008059235991640) (lf 1138823) (lf 1138823)) (lf 65424633159703) (lf 2056435) (lf 1130534357481406472)) (node (lf 3154370575) (lf 565315) (lf 3490125) (lf 1062934734277804054)) (node (lf 10551960982613777399830) (lf 1663131) (lf 774704902915325980) (lf 2056262)) (node (lf 128105521160329) (lf 128108541542568) (lf 11677859886) (lf 9530032142))) (node (node (lf 11074084997) (lf 4362543157) (lf 3514795) (lf 85221547114508)) (node (lf 14161436819) (lf 12027736542807803314182) (lf 3162479) (lf 91269867552806)) (node (lf 88255274414891845003001860) (lf 1990887) (lf 105563719991326) (lf 1108015261108060268)) (node (lf 1433647) (lf 139104127639725) (lf 12885491776) (lf 9076626829067826954262))) (node (node (lf 4764917767) (lf 1466523) (lf 3440927) (lf 137998239318030)) (node (lf 819742003734659206) (lf 1663115) (lf 3383707) (lf 1130533261190987832)) (node (lf 127005338443943) (lf 15638241477) (lf 92366493614120) (lf 90169080578056)) (node (lf 368681) (lf 7584194665) (lf 917580) (lf 11140792358))) (node (node (lf 9597722763) (lf 8523358271) (lf 3506487) (lf 85222083837972)) (node (lf 1261056277933637640) (lf 65426915254295) (lf 107214061273134) (lf 1107993270875504708)) (node (lf 3825541157) (lf 7986798663) (lf 963864884029259820) (lf 9076861008551869251592)) (node (lf 64325255864357) (lf 2023543) (lf 1130485978969063432) (lf 1044942872669519940)))) (node (node (node (node (lf 1204363) (lf 9076861061328427384936) (lf 1204363) (lf 1204363)) (lf 101717107859607) (lf 16980590828) (lf 1130538755527983112)) (node (lf 11745222791) (lf 1728707) (lf 3162467) (lf 747687708499165220)) (node (lf 1302685) (lf 6241755165) (lf 98966515908636) (lf 130852286480472)) (node (lf 11611234443) (lf 7449976939) (lf 105565196386356) (lf 135249460641806))) (node (node (lf 13221601413) (lf 101717107974313) (lf 3358995) (lf 1098963530625744908)) (node (lf 46732801187861) (lf 57729259987013) (lf 3482023) (lf 1062940781927301158)) (node (lf 99517145063557) (lf 8929278100447367282850) (lf 10604118046) (lf 16846323828)) (node (lf 7449468943) (lf 138554371817644) (lf 117660629778496) (lf 10067050518))) (node (node (lf 11208302727) (lf 1126004372394033306) (lf 3195173) (lf 1062934733740933134)) (node (lf 1543675913) (lf 15973564558) (lf 878296495806578716) (lf 1130538758749208632)) (node (lf 8486322021408760414342) (lf 15906676901) (lf 6641611587432091074604) (lf 882780298453483528)) (node (lf 925737) (lf 16443662547) (lf 917588) (lf 107764488110136))) (node (node (lf 5167620109) (lf 8523341871) (lf 3350935) (lf 1130531059751780372)) (node (lf 221195) (lf 135254360342678) (lf 13087719478) (lf 10402594886)) (node (lf 3825541129) (lf 16577798375) (lf 11543412780) (lf 90169349013516)) (node (lf 134702591025331) (lf 1144050111280365782) (lf 828747552714588168) (lf 9076861041537218084932))))) (node (node (node (node (node (lf 548871) (lf 15570108486) (lf 548871) (lf 548871)) (lf 828761849185206420) (lf 9372058511608756486326) (lf 137997836664840)) (node (lf 774704907278172292) (lf 12819292335) (lf 3195205) (lf 16845537300)) (node (lf 1286173) (lf 5973385289) (lf 1597512) (lf 138004547862598)) (node (lf 128104447402149) (lf 1908841) (lf 7896026214343152943150) (lf 9395961868))) (node (node (lf 4630585349) (lf 7010591510958326464662) (lf 140204511707326) (lf 698140415009931276)) (node (lf 122889) (lf 97926681115943859833552900) (lf 3309929) (lf 1062939682415673380)) (node (lf 319523) (lf 106994141370981130044981282) (lf 10469900316) (lf 1071984265065775208)) (node (lf 7315234829) (lf 68726792478797) (lf 12080513076) (lf 828743701202665492))) (node (node (lf 1006706695) (lf 105565532897448) (lf 3375389) (lf 698140415144149006)) (node (lf 810733704834072708) (lf 57730333745221) (lf 3219847) (lf 882806692436803640)) (node (lf 88858040197222780681601030) (lf 7315693637) (lf 98967321215016) (lf 6789068426640514777096)) (node (lf 1071961176664260750) (lf 13503521126143666995246) (lf 688200) (lf 11006574628))) (node (node (lf 92368171745412) (lf 8389107765) (lf 3211559) (lf 16845488142)) (node (lf 5973155863) (lf 48933972254741) (lf 810742495423397932) (lf 138001863344196)) (node (lf 22542605918217) (lf 7449944167) (lf 9297969755648862617644) (lf 1044909887320539144)) (node (lf 7717969971) (lf 64329148440629) (lf 139654889193596) (lf 12348751928)))) (node (node (node (node (lf 1204357) (lf 15972810822) (lf 1204357) (lf 1204357)) (lf 1499191) (lf 1007723) (lf 1130531058946473992)) (node (lf 774704907278172292) (lf 1581121) (lf 3211591) (lf 1130511268676403222)) (node (lf 10537312397) (lf 2056403) (lf 16913031292) (lf 135250333057094)) (node (lf 101716168319113) (lf 13282160193960348811304) (lf 11677532206) (lf 91268994875406))) (node (node (lf 4630814725) (lf 3825655861) (lf 3219847) (lf 828747552983023628)) (node (lf 10134659219) (lf 125357547602052) (lf 3244397) (lf 1130504672680280102)) (node (lf 1466531) (lf 1876163) (lf 6715398556030482104350) (lf 16846225512)) (node (lf 129753983303844) (lf 68726792233005) (lf 12214435894) (lf 7231952421693516349462))) (node (node (lf 2617368583) (lf 1564827) (lf 3522845) (lf 1130504671069667342)) (node (lf 3691241495) (lf 7181279307) (lf 3506557) (lf 138001058037816)) (node (lf 88859811120685952352403462) (lf 6778560549) (lf 92364614467624) (lf 675614716802023432)) (node (lf 7583686697) (lf 1144045712696983726) (lf 17046683720) (lf 7231952430489609371686))) (node (node (lf 11275411590) (lf 95509714830349899516968988) (lf 3424565) (lf 828747553519894548)) (node (lf 5973155849) (lf 1761367) (lf 94568939651116) (lf 1071964473856475204)) (node (lf 7046766631) (lf 7986864231) (lf 94563100852268) (lf 1071931485487562760)) (node (lf 8929043885775664726162) (lf 1135041812513980596) (lf 1130481580922486792) (lf 107758045675588)))) (node (node (node (node (lf 1204359) (lf 1108015258624950360) (lf 1204359) (lf 1204359)) (lf 93696104730989123407855654) (lf 2056427) (lf 1098963530357309448)) (node (lf 10671480971) (lf 581699) (lf 3539277) (lf 1071941933532561430)) (node (lf 10551960982613777399822) (lf 137453047988378) (lf 7895981168451274506268) (lf 138004279394392)) (node (lf 828755251310133384) (lf 128108541542568) (lf 138550143057966) (lf 9530179598))) (node (node (lf 13221568645) (lf 3825639465) (lf 3358987) (lf 1044920335097200652)) (node (lf 7748434236364146507923) (lf 98531217821732469624815622) (lf 3285391) (lf 137999849930790)) (node (lf 88255274414894044026257412) (lf 1892547) (lf 963857187447832606) (lf 1130538762238869612)) (node (lf 3154468903) (lf 139104127590573) (lf 12885524544) (lf 101165136543766))) (node (node (lf 4765048839) (lf 2056371) (lf 3473695) (lf 85221681332238)) (node (lf 963857191810515078) (lf 59928551661581) (lf 3408255) (lf 1071957876786708536)) (node (lf 100617059360903) (lf 15638241445) (lf 117659019165736) (lf 747672310840082440)) (node (lf 532525) (lf 1990771) (lf 16912449612) (lf 9076861025044543668262))) (node (node (lf 7453250302387237781643) (lf 4228309039) (lf 3440955) (lf 137998641971220)) (node (lf 237595) (lf 65426780905495) (lf 107214061568046) (lf 1130538759554515012)) (node (lf 2751766537) (lf 7986798631) (lf 94565516804140) (lf 129751499767816)) (node (lf 64324987297813) (lf 69826975031351) (lf 738675560167014408) (lf 13154058308)))) (node (node (node (node (lf 1335435) (lf 9076870070726705397868) (lf 1335435) (lf 1335435)) (lf 135802102669479) (lf 139105000128748) (lf 10402988040)) (node (lf 11745353871) (lf 1613893) (lf 3195235) (lf 882795697320525860)) (node (lf 1581215) (lf 8389369885) (lf 105563585773596) (lf 138004682096728)) (node (lf 15772016811) (lf 109412288176133265261412394) (lf 98963563315252) (lf 6789077440436839301140))) (node (node (lf 11074183301) (lf 106115288719529) (lf 3391763) (lf 1107970729880502284)) (node (lf 810733704834072708) (lf 40136939708425) (lf 3195253) (lf 1130533259983028262)) (node (lf 8412526040113757855906) (lf 7315726437) (lf 138549069316126) (lf 16846340214)) (node (lf 105015105872015) (lf 138554371768492) (lf 12885819456) (lf 127553416003606))) (node (node (lf 10134610055) (lf 4362575925) (lf 3227941) (lf 1071941932995690510)) (node (lf 3825393685) (lf 16309215443) (lf 878297595318222876) (lf 16845832248)) (node (lf 8486322024707295297670) (lf 16443547845) (lf 783720898263105580) (lf 882780299661443080)) (node (lf 925761) (lf 16443662515) (lf 14362214486) (lf 101160975908920))) (node (node (lf 5167751181) (lf 8523341855) (lf 3375425) (lf 1062934734143586324)) (node (lf 1286299) (lf 16510541974) (lf 105564055928896) (lf 16845045830)) (node (lf 7046897705) (lf 15638257831) (lf 1135001672419541036) (lf 91268860657676)) (node (lf 101716973625493) (lf 1144050111280365750) (lf 1130504670667014152) (lf 129755526299716))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 1099008059235991622) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 1098979476296319140) (lf 2056315) (lf 85221278679048)) (node (lf 85771370446980) (lf 17114325175) (lf 3293509) (lf 1130494776001740822)) (node (lf 10478164980977407000588) (lf 778333) (lf 1335380) (lf 130852286480454)) (node (lf 101716168335497) (lf 13282160193960349040712) (lf 100067235512366) (lf 9076861010750892507148))) (node (node (lf 2483134469) (lf 9076653869361651925158) (lf 1148555360443678910) (lf 738675560435449868)) (node (lf 106505) (lf 15302435010) (lf 3506539) (lf 1071946881670430756)) (node (lf 1351843) (lf 1892581) (lf 138548935098396) (lf 1130534363923857512)) (node (lf 59926403915789) (lf 68727060930637) (lf 1135006070466281524) (lf 101165002326036))) (node (node (lf 2617319431) (lf 94905178124558540946620442) (lf 3391773) (lf 738675560569667598)) (node (lf 98966516703364) (lf 48933166948361) (lf 3375485) (lf 1130511270958104632)) (node (lf 88859811120685952419553314) (lf 7315693605) (lf 100066832859176) (lf 666607517547266056)) (node (lf 8781505959233624260750) (lf 16040943791) (lf 14362001480) (lf 9076861023945032040484))) (node (node (lf 9195012228) (lf 4094009373) (lf 3309863) (lf 1130485979774369812)) (node (lf 3825377289) (lf 64327403610133) (lf 864785697394393132) (lf 1044942876092203076)) (node (lf 57727112241189) (lf 7986815079) (lf 9371756731943835041836) (lf 9127378952)) (node (lf 12282405043) (lf 68727329169461) (lf 137999849668635) (lf 9076861034940148318264)))) (node (node (node (node (lf 1335429) (lf 16375513158) (lf 1335429) (lf 1335429)) (lf 31339772698647) (lf 2072827) (lf 1062934733338279944)) (node (lf 94568470126724) (lf 1441187619047702584) (lf 3293511) (lf 137998776188950)) (node (lf 86321998758028) (lf 1728667) (lf 86871887822876) (lf 138005219033158)) (node (lf 128105521160357) (lf 15638249700) (lf 11677564974) (lf 7231952417295469838350))) (node (node (lf 9463472261) (lf 4362543159) (lf 3293443) (lf 882790748511567884)) (node (lf 12013707411) (lf 125357547602052) (lf 3309933) (lf 882796796832153638)) (node (lf 1351717) (lf 1876131) (lf 7895990176750040891422) (lf 1071986464089030764)) (node (lf 129753983303820) (lf 110016824881924623630630956) (lf 12214730806) (lf 828744799506333718))) (node (node (lf 4764852231) (lf 2056383) (lf 3359007) (lf 882790748645785614)) (node (lf 5838725143) (lf 5167996939) (lf 3539325) (lf 1130531062167699512)) (node (lf 100617059377319) (lf 15906709733) (lf 11274879016) (lf 82472499068936)) (node (lf 532527) (lf 7584211053) (lf 7516880972) (lf 101166210285606))) (node (node (lf 11275411588) (lf 4362592311) (lf 3359031) (lf 1130504671472320532)) (node (lf 1261056275651919880) (lf 65426915254343) (lf 107213927350316) (lf 1130534361507938372)) (node (lf 57728185999399) (lf 7449927751) (lf 11543314476) (lf 9127526408)) (node (lf 1482805) (lf 134706416615604) (lf 698139315229851656) (lf 1044942872669372484)))) (node (node (node (node (lf 1335431) (lf 15838576728) (lf 1335431) (lf 1335431)) (lf 93696104730989123407855638) (lf 14020088513050138345532) (lf 1130537656016338952)) (node (lf 11745222795) (lf 1614019) (lf 3318163) (lf 1130537656955863062)) (node (lf 10671546511) (lf 6241820701) (lf 94568469331996) (lf 129752774836312)) (node (lf 1044936279962468488) (lf 15638249640) (lf 139649654702126) (lf 9076861011850404134926))) (node (node (lf 10000375941) (lf 4362543145) (lf 3490059) (lf 1062934733606715404)) (node (lf 3557007381) (lf 12027736550504384708614) (lf 3309935) (lf 137999850078246)) (node (lf 99517413531813) (lf 1990891) (lf 10603790366) (lf 16846258284)) (node (lf 3154436111) (lf 138554371817700) (lf 105560633147456) (lf 107762206408726))) (node (node (lf 9597689991) (lf 1400987) (lf 3490079) (lf 1044920335231418382)) (node (lf 963870386419851410) (lf 12249124504285601153036) (lf 3506559) (lf 1130534360702631992)) (node (lf 127005875364007) (lf 16443613413) (lf 11275206696) (lf 828737104132898824)) (node (lf 925741) (lf 7986913395) (lf 17046683724) (lf 129753513033766))) (node (node (lf 1155085) (lf 4228309023) (lf 3506491) (lf 85222083985428)) (node (lf 253979) (lf 16510542034) (lf 11678277678) (lf 13154607172)) (node (lf 7046766629) (lf 6912794663) (lf 11543347244) (lf 130851011411976)) (node (lf 93089501971846011145191444) (lf 140204310421687) (lf 747682759421771784) (lf 127556503011396)))) (node (node (node (node (lf 7158066364012550996100) (lf 130857722298476) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 135802102669463) (lf 14093884496544902398014) (lf 16845438984)) (node (lf 783713206178758790) (lf 46734412161093) (lf 3178857) (lf 90170355925028)) (node (lf 1581213) (lf 6376054815) (lf 10469572636) (lf 138005219033176)) (node (lf 1417261) (lf 16040960235) (lf 12080218164) (lf 675621313871790100))) (node (node (lf 13221666949) (lf 106115288703145) (lf 3375385) (lf 10403020812)) (node (lf 85771907383428) (lf 57730333745223) (lf 3252619) (lf 1071947981182058534)) (node (lf 8412490009117514285188) (lf 7852597349) (lf 6420241649148895789096) (lf 639585919782993928)) (node (lf 131403384938639) (lf 1957999) (lf 138551351017536) (lf 9076861016248450646038))) (node (node (lf 11208351879) (lf 4362575901) (lf 3309861) (lf 1130534357884059662)) (node (lf 5972877333) (lf 14430134419) (lf 11275624488) (lf 107762541969476)) (node (lf 1384489) (lf 16443547813) (lf 810742496027377708) (lf 8560172030501967134728)) (node (lf 11216124835161132335144) (lf 16309182643) (lf 138552827412566) (lf 1107986671322316856))) (node (node (lf 42334217805837) (lf 12953575607) (lf 3408193) (lf 1071941933398343700)) (node (lf 1302683) (lf 135254360342678) (lf 12886237248) (lf 127553751547974)) (node (lf 7046766601) (lf 16577847527) (lf 11543642156) (lf 8707745985290935238668)) (node (lf 134702591025317) (lf 1144050111280234678) (lf 882790748243132424) (lf 134153572876356))))) (node (node (node (node (node (lf 1106053) (lf 1108015258624950342) (lf 1106053) (lf 1106053)) (lf 1098977826827436180) (lf 1024123) (lf 137997836812296)) (node (lf 94567463469188) (lf 12819226783) (lf 3342661) (lf 1130504671606538262)) (node (lf 10478164998020038606868) (lf 1007709) (lf 1335408) (lf 138004682096710)) (node (lf 128105521160359) (lf 108807456308923179341512744) (lf 105564793733166) (lf 130851279847436))) (node (node (lf 4630618117) (lf 9076653869361651925142) (lf 3187075) (lf 747682759690207244)) (node (lf 149534520999944) (lf 13222035588) (lf 3178861) (lf 11007123492)) (node (lf 1368227) (lf 1925349) (lf 139648446742556) (lf 1130537662458789992)) (node (lf 130303739076749) (lf 68727060930605) (lf 105565330604086) (lf 9932832788))) (node (node (lf 4764803079) (lf 1564851) (lf 3440925) (lf 747682759824424974)) (node (lf 1237015) (lf 57729259970569) (lf 3391869) (lf 101165472202808)) (node (lf 88859811084653856798556166) (lf 7852564549) (lf 864783493069537320) (lf 81372987424776)) (node (lf 385069) (lf 16040911023) (lf 917576) (lf 129753378816036))) (node (node (lf 92368171745412) (lf 8389107757) (lf 3326247) (lf 747682760227078164)) (node (lf 5972860937) (lf 64327672045637) (lf 94568939356204) (lf 1130531062973005892)) (node (lf 3825541159) (lf 7047274567) (lf 100067101294636) (lf 1044909887320686600)) (node (lf 12282388627) (lf 13724936101522781798452) (lf 698134917183275016) (lf 129754720993336)))) (node (node (node (node (lf 1597573) (lf 15570108504) (lf 1597573) (lf 1597573)) (lf 65424767508519) (lf 2089211) (lf 1071941932593037320)) (node (lf 1171471) (lf 12953567416) (lf 3342663) (lf 1130531059885998102)) (node (lf 10551816850382935736334) (lf 2056395) (lf 774704902646890524) (lf 1269830)) (node (lf 128104447385737) (lf 128108541542568) (lf 11677630510) (lf 101164599672846))) (node (node (lf 10000343173) (lf 3825655849) (lf 3350935) (lf 85221546967052)) (node (lf 12013723795) (lf 12027736550504451858498) (lf 3342701) (lf 1130511269750145062)) (node (lf 88255274378863047984037892) (lf 1925351) (lf 95668115193886) (lf 1130534364192292972)) (node (lf 129753983254668) (lf 110016382146554406048989228) (lf 138550679928886) (lf 828744800714293270))) (node (node (lf 2617434119) (lf 1466539) (lf 3408159) (lf 85221681184782)) (node (lf 5838921751) (lf 1925323) (lf 3359103) (lf 1062950677531951160)) (node (lf 96218610196615) (lf 16443580645) (lf 11274911784) (lf 738665111585325064)) (node (lf 925743) (lf 7584211049) (lf 14362001484) (lf 11140644902))) (node (node (lf 80396297311661228071944203) (lf 4362592287) (lf 3408183) (lf 1130511268542185492)) (node (lf 1261056277933637652) (lf 48934106488855) (lf 11544059948) (lf 1130537660042870852)) (node (lf 57727112241161) (lf 7449927719) (lf 94563637755948) (lf 127552476479496)) (node (lf 31339638464533) (lf 1135041812513980596) (lf 698140414741495816) (lf 13153910852)))) (node (node (node (node (lf 1597575) (lf 16375513176) (lf 1597575) (lf 1597575)) (lf 101717107957927) (lf 16980590836) (lf 1107970729612066824)) (node (lf 10671480967) (lf 1663171) (lf 3514795) (lf 16845553686)) (node (lf 855771350710796430) (lf 8389369933) (lf 95667980976156) (lf 138004547862616)) (node (lf 11745468587) (lf 15638233256) (lf 100067638165556) (lf 129751902421006))) (node (node (lf 11074117765) (lf 106115288719541) (lf 3457297) (lf 1071941932861472780)) (node (lf 5704491029) (lf 48933166964805) (lf 3342703) (lf 1130531060959739942)) (node (lf 95119098552453) (lf 1990819) (lf 10603823134) (lf 16846274670)) (node (lf 7449468967) (lf 130307833233580) (lf 12885590080) (lf 10066903062))) (node (node (lf 10134560903) (lf 2056363) (lf 3178789) (lf 1130531059349127182)) (node (lf 963870386419851398) (lf 1958031) (lf 774708756574732316) (lf 1130537659237564472)) (node (lf 8486285992611741450374) (lf 15906676933) (lf 138549740404776) (lf 101164197019656)) (node (lf 532521) (lf 16577896691) (lf 14362001492) (lf 882806686732550200))) (node (node (lf 3020136461) (lf 4228243487) (lf 3277117) (lf 1044920335634071572)) (node (lf 221203) (lf 14430126230) (lf 12080930868) (lf 16845930564)) (node (lf 57727112224777) (lf 16040927463) (lf 94565516869676) (lf 9002749775282748817420)) (node (lf 101716973740197) (lf 140204310192311) (lf 1130494775062216712) (lf 9003074065242245660740)))) (node (node (node (node (lf 1089541) (lf 134156257230956) (lf 1089541) (lf 1089541)) (lf 100617327796375) (lf 14093884496544365527102) (lf 698136016963354636)) (node (lf 1006739465) (lf 97926681079912863791333380) (lf 3211625) (lf 137999715713060)) (node (lf 12886196380) (lf 8523603999) (lf 10469605404) (lf 2056280)) (node (lf 3020201997) (lf 9224444023324234301610) (lf 1135006070465986612) (lf 82473304375316))) (node (node (lf 13221798021) (lf 864792845495992488) (lf 3424537) (lf 16845471756)) (node (lf 98966516703378) (lf 48933166964745) (lf 3449251) (lf 1130534359494672422)) (node (lf 8412526037914533249156) (lf 7047258181) (lf 774711499985092648) (lf 78074452492296)) (node (lf 855780147877691534) (lf 69826572574767) (lf 139650862661696) (lf 101166076067876))) (node (node (lf 11208417415) (lf 8389140541) (lf 3326245) (lf 1130537656418992142)) (node (lf 3825393673) (lf 64327135158341) (lf 783720904101576748) (lf 138001863196740)) (node (lf 2751782949) (lf 15369543845) (lf 810742496564248620) (lf 107761266884616)) (node (lf 1466419) (lf 9224480056519836713138) (lf 16912449648) (lf 12348604472))) (node (node (lf 95118293049483) (lf 12953575599) (lf 3547567) (lf 1130537656821645332)) (node (lf 1269907) (lf 5973401685) (lf 117658683621448) (lf 138004279394374)) (node (lf 101716168335525) (lf 16040911015) (lf 138550008840236) (lf 1062926485121712140)) (node (lf 134702591025301) (lf 1112522164304265398) (lf 1130511267736879112) (lf 127550328864838))))))
set_option maxRecDepth 524288 in
private def p12871 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x3743d4416f86d205bc0a3446f88de085245bc37500a622d60db84b8916706f41bf815a914f0144453487386ce0cfc43948a1865e0ed20b3c16705650e3e1a6838e913b213c4264891867a0e221a3c347054121fe067829290f306d40a34875806612921c9c3790725219e06682b490c30624429c05900cd210e1b388788d3f1a7434f83129043208419f8029093e120c1504825809606d41b4814690430cfc1c344d1909a132643d8856897f013424b44b9892a2132259c357109512961a8884a892f21341ba81b5092b123c248c467028d12361c0886088ff00d4459447786d2214a23ac33b11410ab600582ac883b016c42140d380b6034a1cfc413073d0f5e1e688908567014c44e410f82422082062c3d70189041e079810681eb03d4087411381ea044a099c121026504c60908130821303cc084410581e60412151c2910545044607a81108297048c0a541438246050a149c2930565051e0918146828b048c0a2440988121072203c40710490ad614982b4882b101c20a441f8812107a239c2c310cd112e23f844a885b125c216446d892e1242220c4970881001624a800488d712542464437897210da21dc4bf08d510ce264843281531344054406f89a201ba21cc4d108d909ae259826a873712941cd426b88ee09aa122c475048910d62398244815310e40544433887602a2037c43300dd10b621a806e800b10b4002485780a621fa24dc2bf093504be1a2812e909b014c42b483f852a21321c8c37b072102ce07f80b287bf10441ef4421881e1082211c40f0845055e0938156827f049409f413b824a04ea09ec12502790a9e14a82a6882f103420b41eb825607aa08bc0fd022d106e206841a854b0a54152483b80be20ea1fbc05f107d0a1614283f6908b0a5442242af86ce0a4c43a82ae85570a54155482f858620ba433c02910cd22ce08580bb0032020a429c16b10a5208e1ab82a888f30a0c411418580b20614442446788f2119a450c17b114122c601783d8915f01540324853824606dc1e7885290d30d9c434482f8052022441788669077049c110883a915b21c41c34885824e2212433c291067e219a453c293114d0a8614882a08293048c0a448ab86ce0ac2454c0950039229e17782b290db048c43648a5867e0d8c1e7838691470d9c438488587022212212c3c9084922861e883868207040c261c28b023d12a626184a89123068c1a182d3112112de1e1846708f212da44fc15d00d52276106887e913700bc03245c385c2170a449c053112521f6029887d06e522660178062912f00b40314895805a0192154c29500720aa2449c37110f60dce091837291230e641d7488f83fe01b2446c10b0109222e085811e90f721ec2464889822a035243ec87d08cd221e1b683c290d321a42334859808e0ac224dc04706e10f6e1ed82588647130c24d832282b3049c0ac437386e62162442c21b02b1220e1488023054122060cd825890ff048c1ba8148907f0dec41f43ff84160bac1ff487d88f2123c42b437185260dc417682b290f71254232487987fa120243bc33b071121d6437838890e70e24438c2b110df213c24e486d836e051a435c291068e0b84150486988f2123c158486785c60a82432c03502162172431c211091101a602b8068906b0d3c1c9448982461222260c00b000e0342244c369009e052206bc2891069035606b801301a90eee11a8598877302ac05d432787760c9c1dc440186ce0e221fec4c109120ac2097c121004a0694097433187fa0cc4200483784fe20da156c29506520ab2430c3fb07f2088417b485f843a0bda42ec0710109216e08080fb010912ee26184ba833304a40cc801c90b3083c0a4485786ea0ac614982b090ab0a4c02982b2897b049c1bf833888d312f42344853870e051c230849c855700cc155429f85220a7a428c293055d213e26084888857048409743d980ae0192046c41107b20c4a044c33f05860e22004c089001202321fbc40f07ee108220cc0f504ea032c08843d7881e0a04210837d08320e7405f40c5881e0a0421140bf881a105c20c83d706aa0ce2036c0bf00160312035c06d000e01aa214c005085610a221fc4bf087d10961448424909b0d44152439186a6060c1c8483f824e08640c3815887170f3c1b1838a90430d0409740038006000441f40d3822a027400c80d2821b03ec086407b9042147c03d8514884b103c212484b852a0ab2424c295024a00fc00e433386660c94156465d832e06a2258c4c10961196e32e865b0625211e22c849e908b0d7c01f82a8890b12542424843822a034400c809c88b3130c22c4841815a096222fc0ab00760804060442f885e117a039c10100e520fe19f8389105e0a8241ec3bd038520ee1c0815882b7049c0ad40af815e034241cc09b106f065c0e14835881e0f2421144ab897a12aa419c40d0831120e26184829063121424a845c905f120c261849e905b065c0e044cb86f20e321cbc32507f50e561ca8325072d10c621884ca80eb01d41d0882890570df41fd482584ca2092414c1970359209e23e84458992111226ac1f709a9209618d83a70829208e0f284d5832e096224cc45708c313042304427884e126419144c78992131a267c47b089b1344226445589aa125c22a444989a2133a218c4310891208603b80790ae90e7e1cf82550625) (ReplayFast.packedGroup 6 0x9540d6810101fa137c29e415784aa06b403e813902d2135c1958625037205740ba815f0c66055c31341b9868a0f3400f80fb01fa10ac22d8469092e187c0dc84c303b90cae03e803304aa06b409c816909ae040407e832b096e04bc22d84ab07ae028404e864c896f00cc08080fd0d360b4c2ad81b9013a1912195c033096e1a6c169832a896f0574019817502be0cac16986e502ae1ab2195c1c90ab505a626b86370d4a05a425b860f00661bac169853f02ea057c19544b7814a18da0b4c3450c6e0574097845d090a05a401980a50c1d05a631b801f01f61bac1698511053e0a8c0b4860f005e072e05b867c82d30aec382413980fa09540d680ff01f6040442480310076072c37586370c1e19f416981a30a2205a409c80b50ab905a629f816902fa0cae35e872302af0dec0ab41cb820203fc424807d006209540d68399079a0cac25b85e70396189c0ab836106f618cc0be87f8839705a40e544b78346206c169855b039214fa195c03b0062040407f8849003e04e4195881b034603ec169834307ae156c288855d095a06dc242829f054602e433385ed03060b1c33b432b82ba0f341cc80310bce072c31381830c660d8c3fc41cb836e0dbc02284b7028d01f612a81ad01fe092c08081cb09da0494096832b003a136403e81a309c218dc31381c1079a06dc279407d84aa03ec12586350e5a20f40e086b9036e13c403e84da89b309540d684ed020203fc092801d01f6139c26c880704aa06b408080ff09da049400e812d0396092c27081c10de913b60e58255035a03fc125810109ae139c37a81c1024e007440c88130c6e0f34276481381f6204a40cc4d701f61364403c0790c691bd624b84e986220b6226fc1b9013a187a26bc4d7100e18d226bc19f03461a8a24bc10101fa02720e5c255035a03fc12581010dea206416b81bf0396135c424832b09be189c30f862d0c5e012c24b82b9057618cc0c785e689bf068c44684de89af092c12a81ad0dea0b5c0df881901fe040427481a309ae137c00e8295111b139c16986ad036a1932274c6270c3e18940da81a109bd135e12a81ad103203ec0d184d700f2139a0e5c6f501fe040427481a309be072c27684eb00390cae07f8101065513a60ae862702be05ac31288bf0c650cae09e812506560072273c0ff0202139c274801c8d331a640af81730be91a6634c81690be5206631a82d70142196237ac0ff0202049c00e832b0dea18d440c86a3027a20f60c08821814a183240cc0fb033e206237ac6f509c1125624a810e8deb0684274863d052a0b4c37a481b814a17f2270c32b01f613840d1881989d2204e03c84d889c303fc07d8625027a05fc0c0862b0bce039405e862089bf03fc08084e109be0072403c1a10c491fe608080ff109218b4018803b0bce1884163882105d218e41ae80e50c5605fc09dc1fd02751fde03e810880ef099403b81088fcb0b74059441f84f60c7c20f42d185a201ca19ac41710660d5419a83b6862f0c5c20a47d3811e20f23e2c135040504fe0d48359027d0fb609a8204811b02341f647bd874206b23d4c0b5020d1e560478836849309240d54453829a06fa21bc43708a500961a580248f0b0d3c1a887f68ee30dd40a3473380ba22ca024c8cd05ae01221a3c2e9068d1cc61b48088866b0cd41f6448780be08640ac447f80760d74100813e80e30d040124067808a21b2024c0490ee2019c052878480cf019c40c80490ee201c416387f900720a9a038c80700921dc4023881b00ce20641b187e500e200e43fc833f115a019c40c83cf103501c602487710f2a01c40248771111a204c07387a880cf01243b880a50f0a0aa43fc8023100e230c3f2847f006e00d43e287a90696019c460881280cf00dc3e288c30902121c44e842f00ce1f4a23fc0490ee202943c288cd100e230c40d836d008e1f9423f88b50fa511fe024877105521fe440388c3008e1ccc398805d11761f1403383fd87fa115a033c34b00921dc40118131085607b40ce847f0f52036446480670f790aa61a882a89177060c45d486d86de21b2466c0490ee21e560518794869307c41a448cb869e0e321a4c3490261089e0f2822690630b8c41848c380921dc446182bb00721fe23f2c8cd119e2064024877102d205e40b987d30fca1f141fb803b11961ef2467c04902fa1dc2466c0490ee223340b987c4918701243b882bb118523360248771119e1f9446681690fa5233e02481790ee123360ae80490ee205f440c835307ee04fc3de81fb119703643d44025804a067c21548c9805207bc09848c785d60ad2027c04f041a052245fc3530279125622c849f070d01264098049100e125445f87c5118e007c019802f005a1fe43d48785056e0b8c0cf8830918f0f6402448c580a60dd443648c185c60a8245fc049117300c41ec449582ba12543e2803100d112560ba815f02e220643e9806787ee1f92024c8070f7a22fc3ca804911721e14016881305de12543e9805910c2019c40c815d03020d9c15e87c505260d04460449585de012401681b506ea125440c88c5091e119c44f8878918b0bbc14982b7118712943fc449586ea0af40b58495052523064378400917f22e43c288bd80aa225245cc7bd102602843ca8055117120c61a5842b10620a8245dc37b06a605640ab813f08f204f245cc065005e)) (q (ReplayFast.packedGroup 6 0x16c0e5c0a30cb104ee35c813b00ce0954125830d00aa015c32c81bf0e021a4438a82f7036a0bbc2c4413b82761c02033c16900cd072601c885a82d3095407d8101010a00dc0d58008829703ec00440c3863e044a05dc4cf0519028605d80c30142028c2f340c38176009406185e70c3e016c31180e10c61030e05d8025008202942f4805d00b618042fa85ef06ea181417781cb091e119c0b481c90186052c1088616839717d40dcc375056905a643682d70c1d030e05d85f502ba1a640b5860906a60e4a05dc02500ae015406180bb0c5e028432740c38c46028432140bb804a015406180fb01fa047c12582ef051e009402a80c300b2001c05e80bb01ba199a05dc025000e03ec07e811f017a01540618057061a0bdc125825500b206fc05d80dd0c81030e31880a10ca502ee07f80fb01fa02840da852d01ba032c3108583046e02ea012c06704aa00940b480310352030c07d824b01fa047c147823d066a0c9a0b4c0650049055e1ab82aa818701ac012c02502ae05a406184e882d3040412a81690352030c12580fd013a0e440e0416980ce0d341db832f0719056e0ad82bf05761b820adc6dd058a1be20abc633014a182209cc2bb0df904ce12a824b079604c616b81be818704c416b80c2826304e42f34025804a019c09982c7058204c436e4133804a019c30082b90bfa04c61ab82a481730b1c16086dc804b009409880a50172040407f88490c5a05f41b188a5093a18bc42788588263009409883cf026602e605c8636826702940124131804a02940be8625068218bc1b380471159030e05180a50c3d0096012860480e3014c23b402581fe040401280c30bce17f442485f302ea01c422c849f020203fc42485f302ea0d0420086008187030c052862c818705f407f80fb02022124052862506820084061849f08b204c40f680e101ce188c310803d0771030e08080ff109218941a084010c5d009e0238292804b00940be8157067e009c241849f114a0224090840106d21b1c31787050e161ac404f821b0e66193a013c02308e621ac01380a50c55009e05280fb0c42223c31c402582ae0cfc2f385f9004e00940ae817502d617cc2fa80c308e621ac2f6847f0c25030e442861706ca1204241884f093e0e141e7860f06fe121c2f788a70c0100960998027067e03fc07d8389105e127c2f6848308b221ac01286130be607fc01d80c282af0cfc07f80fb02f6055c1c4882f093e120c22c80eb0bce17b4013802510d617cc309803b0402030a0abc36701d61802099c3670e1d04861b28388817b03fc07d80bc80fb119423582b480cf01f412a81ad00ce18d409086e90266183401884d70e0203ec09d850f00f215aa09dc2b70e2904ce03380a50c69048631a80331041019e03e8255035a019c090813b005e04cc0d1815b05a615bc0b4867502ae19c20b4c0fb016e14420adc03305ae02843264157856e15aa09dc07d00ce048412a81ad026604e616b80a10bd104ce00f85e7006600c4017862d09ae189409c863302660ddc46541338c4218943168251026504e61a183d102ea043c22c849f0c5e0ae41b383868243029403380b985ae028c30f406780fa00340078255035a0c44125830d073e019c0e0812102ba02e40b9817d02f204ec128830d0c4a18cc315835306f6221409c413b814a02e209cc33902760f7a05cc12102ba0954125806703820c44186839f00fa003400782510172055c14d813902ea05c430485f906f60d444428339106a0f7a0abc0b90bce095403e824b00ce07040908157079a0e640d881b90bf902e603e803109ae00cc12a81ad0496019c0e0812102ae03ec18680b9027218b40ba81710dca1b0c0c283f70de21a2437082f905e2144c03c857081730954125806700fa00c426b8311005e0f341cc8121038206c400f81ad061a02e431283d7094e12c41e1836d0d3d02e61e6815d04a205d40b880b905a618cc310837b106a04ce31c820705d207cc2af40b986860e6407d8511075e129c25684af0962121421783c3054604cc1b0836b01720564335821b0d01055e307815b005e05d40b8867d0e461b4c1fb869301ba1c62090c06700fa007c0908157027206841a2842b08ae12c40b4860f00661baa0b4c1b107320f341e1836d0c0200cc36e415784aa06b40d8815702b60e641e681690bce06e61eb84a70962221c30041698062135c31282d30ae5056e30780310d49055e1a1801f01f60684215845708b6117425884ab090a055c31b860f05a600bc28881cb0545055e1cc83cd07860f5c1014139827200fc01985f2827317f4018869a8243019c03e801f0272135c09083450856115c25881b1014a18dc1cc83cd04060f0a09cc067036203fc0808849014a18dc09c8399079a18bc1b6804707860ac423584b4827318b415d862e82430294312406780ce055c08080fd0142048404e85e882430294033c15704aa06b403e813902d2135c188830d073e007c31285e7068a05cc215845708c206e409080670c4d04861cc83cd0c4a0d1400f81730856116424f845702420034007825103ba18cc1bd818702b618ac0f7862d0522080c21383d306720d3c31c820503e21582101c36d0c5d07be3158625024200340078251007a0d443108203067207bc1e984e30ab2109c1b583c10c760fd42b241dd86c60e1c160862e8373) (q (ReplayFast.packedGroup 6 0xb5c25f864a86770d9c1b486b28393104c20781c906fa0f2a0e4c33b067e1bcc0e4871c867f083c1a3833f09a21b7a19dc6b306b21aba024c4130822049414a835f06720d841be80490d5611d40ab86ba80930dac19d84750092224c0ab87028093055c024433b8db2048419d836c86d71b2c23a836a86ff0dfc1c5870686ff0d9c1c586d50d7e11d4397837f02ae1bb21bfc1c90e350db60ab86d086d7055c38b43658dfe1b9c15d860a867b0cfc19e86ee86c70dd40af81bd093201021acc33f057210021a3c369071100860b08020868b0d143b680e90e8d0d1607580e50f4d0d0e071874c866b039c3d2432f86ea2152195c05911310c9e2bb83ab0b990816102828e84db0c64136425584aa1ef400f410984ba0a6c084431790760bd2132c2c70eb60c5c3b34205848e08120bcc26502f205f436642c7858e1fc415d87fe862f0ae43b042c785820b1c3f541c3824a04ac19b832d03850b6618482d884f30d741f74207826e081a057c05f015d025e13c809684c3098444c4307807606a2134c25f0829021e0438894812703ec049810b05ba02cc129831284070784115820284c3004c06041f581020432079c22b042902d605a826101e609a40fa8307064d09a613080b5062e072a05ec269017901d613f8074861b09ec1864263829a0a0c41640198032002c0424113889a112408941ef84c607ba0e2c44d0892030c20f808f077a071211dc27d04760a3a193c43b08690c761e481c080eb065c03a84d3089e044a0d7c353035d01d6134831b088a131c03a411384f6044a05ec067086207ba03ac0bd00ea105218bc447087607d218ac27f051d021e0088007010d0c4618f827b0221030e13d80c2861b0a34267820080ef0eac03b42ff88262202174c3c5078e0ce215ac37f02b10a9644c889702190a8e23682d485430e041fd429f888609e422680968537209c1464107862a02dc083424984920a3a143c197026220b2136c0790209019e134806681e303c422841df84f60c7c0ef841e842309ec108426781ba1d1a049c093022d09962fd817b0c1509461bc83fa842709dc109424f8872110a125c7e30f72037c3b64211832e06fc416808f077a08440614213877e025c108c455083d081e04081a88407032c10a4201863e10620ffc26d045a0a320efc4550221044e20f87d30185022e1e4808a812f0c7c0894093812e024a04cc0991151070e1f482048127024c00e408b851220e203bc2670636022c03b40f1887e03c202ec1c100ba070a0a0c1df049e084c0a081c480bb01740ac41138122044a05dc0bb083107de0cb801f09aa06a20f9c1ab03ee09620f7c3a5062d01de18d807683db101c18d843100ed016e15c805a80430dd401041dd857221ca0e5c2610f5107260b68730805300a446041bd809621e2054c0f70151069e205839a82ef03dc219416f81f210b2037c0f900dd04d6132813482670c7c09940bd84d202f20a5c0530ee104f61a68784827700a41a3413982d62092016c35b005904d618c87f6826709ec20440678632019a087c2870136045a066c31d019a0442080c28308a503f61278135035502f618d81088173032c07a408b8896133420a406780f2042202dc367067e1004011849f093a120c42782a100ab0bfc0134035808a05ba016c03d10950086453887b009d007e010802d0c0a028402a80fb10b60724004801f006a00dc30085fd033a17b42f982b7106100b6050802d10b5010e029808a808300ac1a5842a8043008442d80a080430104010804306f603ec12580fd023e0e3c0c3828e8087010c020802100b6001c03380a30c8d010e00380210082050402d8067000e009401a80a30086039c329405b873a0ddc09983c900b5022e1ba84b880cf095412581c1092d016e006800f069a0e741e5805b0769008602080a10042208c05c80210142010441181390dc9008601080a10dfa019c350803710b5019e02380670dca008c02a80fb0696028c32a82d700121c8c0ce836d07fa10aa033c8230081010e0518640804302840338043003e008c010808a813b21c4448408b808203ec080808b034e12cc34d404390b6052c01b800700aa06740218459021e028c16b86448087010c24580a311560b5c3274043820203f4023804500861ac432781bd0139019e050805501f6019c0238367017a216c004801f006e067435283fd021d02f61b3805501f60f3c05e885b0012007c01c8037033a1a6c1a08494817b0d9c023805510e22292033c05501f61c1442d81c90012007c01b86dd033a1a744528847021d016e05f824b0841015e19f829e80ab010402b815d014200dc02a4057913e186c0b986a680ab0d640d3813c805b00b400380248083019c02080570cb2015409d40578082019c02d869100ae04ea02dc05b008202f43808715057a038c39081910d9d02f63068067000e036405e867a80b7016c0e5413b8e02183415f8714813f0324214405b82761ba40e4809f0c690106020805b00cd01060bb80fd00ce0104186805500b2015c32c86b90e021a4438a82f706ea0bbc4538533091e0244248417782ba05dc0e5c06b0c1905de0bb81cb0e4105de09d86e900ce001c0bb86a306be212a0e5c13b0dd2019c00382a902ba09540d68173117e1a8a09dc06702760164306805d039504ee033813b00b7183438a80e10d22) (ReplayFast.packedGroup 6 0x772018c0050e3e00d401180010dce00c439382e10a9500c601a86e7000a1c7c011800108fe19e4171854a800b1c7c01a8001006200fc3058005006a00fc373871f0046170c393403f806200fc0be85fe807f00d40188411081a05e4098871f0062008c2e1817d0c2900c6022871f006a00c401f804700c61a3a023c0e30d9900fe01f867900c6037434740318e3e00c4011800106ce0cf402386ef009a229c0348694809b008c2458483005219fc01f817b0dad00fe000803e808f1c7c185804d00ae031c17782f7008e1c7c0b580e30d55015e02680310002015c034868502da1a1a02bc0310e3e008c000805700c61a14029803f0cca210c239406380620004034405780d21a2a026c059006200040314047881a17742eb83e505c20b942d081fb0cdd01161ae818080871044207838104360fea01fc03103f6098201ac0010729008e021800100d5001623f80f680030004011800502fe01343644001804600043014023800218740118005030605fc36680eb0e25008e002815d082610441b382c100460a541af84bd037e104c206887707160ed43974023800a05fc36d804702ba077401186ef01ca037c337845f0d15009e208840f07020884201402382ba0b041b380470139001600280010bee1ad405280a30c521924432818a800b03e40008005004e05741b48023093a118409c85eb007e213c01a861910c617c43018053118e045a01fc8570c0500d601a820b043a12242f840358822103c4158603118a1842011c00500020454000800501f205741ac8602800b03e40028023058201144344023800a118424e80f9004e05744228147067a0d1c16486fa800b03e400282c905821bea002c027028e057402280f9007e04e41b48149041600d40d8818d0046001432f8709083a051434a4023807e127444e86de800b01140ae802701f200fc0c684a3014a127c24184a909420cf401a81b302720da40a48273024608a420282910046015c441813b05ce0b7c4358005039e07340e3806f0646078c1ea83e107c60eb404982cd085203240bb846e8127027c16a8245092609ac225810480df057401380f9007e0634011849f090621ac022833d11060b7c173813b00ae0a4405284bb006a06cc436813906d20524091822906420b2c0d3809f07420e8c23883e703c2024c43180ef087a01bc0548428812704b407c803502ba009c0d9822906d201140a4827303c202d40e38203042a031c0678257061e093420681250afe142c292853b0bba04dc04981ac813f11040b7809f01dd069e16582a3034d063619e815d068d051e208840d026307f413c403f826200fc19941178416222207cc117004e063435b815d0dfe22dc25f80f90e49045e013818d0002045a013c001004e065207cc2d70cad03de07386788093104420783f907f60bac10580f6804f000412682530616009c1bc822500860bd420785a90b9617141f9873a808721140694027824a0d4c02480430002104c20881310672013401382bb0a0503de264832e804f0574208840f0d5e0dd407b86f307f20fec175820b01a6215c43d802681ef1abc126825307e2083c11284f88093051c02180010c160d4c1c685f704ae0934129837906ee089430c81c100921842002c0f701f217940918004837f0b0402388a28317039c3344181882210341f4404d81d61bea021c6c900861b1409880010bf605740a386cd06f20ddc36c804d08ca11ac24d86ca808700040ca80010bf61b2415d86ab02ba010c1bb818080871aac0ae8043030322dc36a404382ba104c20783cb0362010a0a3c001070606520a2c369008a1274230884f10fe215a08bc84506c9045642285fe8093083c02440d381a6181c37d82bb0dc5034e06985ff057e1b7a069c2b7058a180a028c411081e0942026c6ab0daa0d844364049836e1612000c04900022114026404f845a16ea026c04d05720af4371404d8df60b0c36f40499172063c0c086b703161b34347820d049a095c0ae80310dfe094c11182b3115e06fc32b81b5022e14ac232846b06ea014c4334001831e000437f8001031e07240c0889d0d6d00060e4884f08c2062c0ae800100920134426868c809b0da4027884d0d9101260c080010392213c342833b0d660144158400183020cec0ae81c908c200040248139028e05240d8804d109e0574230886d0292082c0a381b102720c3c208840f0616034c201837d083a196a069c2eb05261074328404d8416062c026841d0c9501360ae81c908c20dcc20e8660809300040c081c9109e0ac43594001822a00040ae818103160724024849f090611840268053067e034c0a281b705ae1c1a0a2c15d028a082c20e40d384ae09340e0837d02621b7c37d847310d619cc22f8708809b06040e4884f04ae093406981c10d66013416b864881a71acc026864906d6034a08ac181031607244278461022a0cfc359804d0c910cfe09c80530ca104561b0815d067e06c408a8053028a083c386411584a6093411286b3022a03541b5c2eb10a10cfe129824d067d0d8636480530d550cfe112841c839312740c58181031e057402486cd0d6e1bfc43e818f030205740c5849d00921adc37f8043031e1ca437f81810d6e0574208840f036e1c94268820b105504c62098411024a0a541af83388093095c126837f009204c40e486c90d56)))) (q (q (ReplayFast.packedGroup 6 0x1d02040c7490f5e039c3cd406f82020b5c131406d809a04b42dd404d83b600da024c327074e0e942b7403f83aa145201bc1d30af9007e04083c7003d00660588018806b03140364025884a0f241f880248063099404f8035006200fa00fc11505ed006e026874a80330f740f5400f882e20cc1aa840d04fe065c18a801f003602a408e81f90092003c037803702a207ac0058019020d027e1328035013d04b60ea85688257073c297412981fe0302093c1d50a5100de41b806f006e055402440bb84de02ea091c1350af9024e0498233077501ce0f6851e80d301a403940af843e02ba080c1970201007e00f812304a9049603f810b0fc9015602a81f2822b045417d4037832e00da050c01f0142048e1d0816882430d340d7411786520e5a08ac2db07f500de4148037035504261a28757066a1f8a083c197027e20a2082c325114103fe07f884080e7007403f8072806f00dc42e4015881e065c00a40f781b61f8a05fc0f7017e169a07ec1db01f307342c840f7817e08c42cb40f38b3216f41f285b681df161c0e785ba81cb1f8c3d980e10ead03660f887c281a7065c103408185b20bda03fc07f0101001e00980070181033e2ed81db0b710206040801c80930ecc1d8804881930a7c03340c38bba030c0ed85da8187030c29085cf017a176a061c11d0b71029e0618437014d02ee11680ba80cb113c269813306220fc40638064807b08dc18a40398072043401e802d10960d5c20d400d85120032062c10b060e0302001c1cb049e000a05fc22b045a166205ac16106e502ce17882ed0f5901463d687b105da1eba025c1b50096050a006c00d00a1003e006800e80e30034038405b801a016a024c00d00910076006801c81530f6c20b40a58432085c05940858f4603643aa4031857e00c2012c2470281006e2068258802b0a2412c400d814a003408e84fc801b003400d80850252049400a81a900490056094812503520052052c1db0a0d022612e808881471db43dc80d90f4d009605184fb03aa139200ac01504fe13d40e384ee802b0054052840d004a02941968337002a10341f58738814b005420680a5047a070a052c4dd03a213ba041c1a303421dda00ac1290256005412c40258a1213dc1f28504802b003400a801b01f6020c01240a383a6076c275409f80621d62008c011000e021204ec31900f2042204ac19700fe0254168409985021082028c42100a2108a044c29b020d01461be8833073a014201cc0391046212c1ad841a801f003c1744071801e0262034c00f0331016e00780c480a3003c05f4049801e0ce200ec00f003900ce01982a68087010c024855d074a1582024c3ab074e166a021c59f0ac60ea42d24029807a1292013c22d0619008600086a90e2201243958027013a1a0c02886f706961c7c15b80290902213c01086c100a60cbc1b882eb00b61cea010c0210e22012439580270e3e027434180010d52014437b834b056e00a4240884f0086187417183f700e2061434b80890b81010e00086a902c6126c36080430e750146007871100921cac013815d06a20e4c39d809d0d060004354841308220c2c38f82f505da014427f833906f61b040b1861d006601a406e869680a31c7c024872b06a21c4415f82ab0c39009e024872b00420c2c013805110be016a013c30b05ea027c013855300921cac38880210322187415f871e813f0124395871105d6016c39d82ed0e3d016e208840f06f20fe2013c0490e56008401386c1030e1532013c00f0e22012439584130822027c39b8377004e00043548351069a1bdc02d8734813f22dc388407186160fdc02182fc80931c4400086a906821c7c15e80490e760bb404f82ae8093008402186c10e22012439b871f057a0004354834100e10126388871f0822103c18580490d821234388871f057a0c2c39d82f50149012615e80010d520d040b2805300921cec090886f06e1012600086a902ca0af41be8048813f00040ba86a8804f140419c40218db6008430e80eb0e3d008601086c10822103c1858027091a0bd2013c71f0e22027c05180270e76029617685c481471c7c36d80e30d2d027e00781270826104415e82b70e561bdc1bd83510671008638f80010d521b6c0b8809f0d2e1c440b3802108c61164051409f8db61c7c04f846508d6118c22c80010d5205c4388884d0147000435482bd056e1cac37b82a902ae18fc0978734813f000435481710e220dd442b814b037a082c0d8841d0cc502760ae80010d5205cc0af861d06561b02049c54304621522023c25b008d0226179873a80cb09f4032406f84fe20b2032c237044d018e0d0877880b7227422b802280af02dc13640558002095c0d5404d81ca1e72023c2310519011607e83ec8083097c0ff400f801e140a011c1a10081005e0d08362801f003c00b8065004500d616382bf05920b143f64031856e0af43ae4023852a034c0188035056e0afc2fe8022807f0b0c3b14035852a034c01a8601004500d614a80d302b6008a018c29501a6008c14a815b0c09008e14b8299062500160f287c4800707840794001908a1c44022803106ce001438f8023067a000c1c4849d109e229c345800100c601542ff4001804600042a540038062001438f805b06ce008c00182e10c2a018c0448695093a213c45340038062001401183670006) (ReplayFast.packedGroup 6 0x5c0744025803601ac0c8818f005e22bc430801d00360054012801781c6005a012c8010fe61f0c3e8879306c606740cf80870f05007e02785ac803b00cc00dc01b002a007407080f2803b1db4407808f1001006e00d8134802b1ee400e87bb017600543da80330e99007600e88750f6a1ee401287b6803b1d343dc80c5107e1ed200dc0290085000e11d828f0b5608f413a80cb0006167200bc0450066005c01287de802f01ac0ae80b10f5603743d0802f113622bc02c878d0fae1f2c1ba807d0379004e09185d08017002c40080170fdd002e009800b0fe500060cb81a9000220a41d0827f03ee0c5200cc7731012022440a40178176200a009c027004a203a005c0850fe9001e07d8119032e047400b80190016001c1528013021a01fc00d828303ce096418580a5012619b42fd80e70d95006e11f80d50165004e00c811d0232065c44581a90076041a003c007002e016402f811d0032054c11f811900360432005c019002e047408c800b021a07d4429801302a6017c11f801a802701fc16e81108017002c0cb80348017006400b80fb0016004c16e80ad015600740ac80fd0002049432e401d87020bf200dc88b0035006600b814f029a034c08e8197023203ec05f824101ae006400e8309061609640dd806905ba010200ec01701ae053408c811d029e00741508331022e0bdc06882ad026600c200ec241017e007c17a80d48033035c00b814d023a090405f8151029e065c08c824704a60064057802b01fe025400e402b8232043403f81e907f6007e17c8040802f005c015811d0151005e08e801f005609040248195002e064c0698119008a0354422809f00610126015801f023a090408440458496039407583428087028c02182670e99010e07380e10f3d007e03580d307b2010c17b8043032e00ac022806b01a60b74038801e808700ac08e8197008a0904021404585120c72021c11d0056046405f8041819e0354198805080570a0c143401d81a6053c00e402384ea02e200bc34d06a604b400b8249069a008c00b8351023a002403d877d0f0200943bf402380460d3c1a9812d002e0d3420d82050492047402180090056012403d8062805703643f14023869e0d4c0968017069a106c0118249023a00240418049102d008e1a7834d027a20440128804802f04dc1a98351069a0d3c0ae80170ff6207c3e3802b0692115c23080230f2e0b5c0858809103a062446287d480470574085880903121f541ba81bc802f0d4409a8041008a04dc1a6834f08360d4c096815d031202d40298023002e115c4068461009608343db88b1027d02d609c87d080a71f0401287c28083011409b834d06a6057405a85d105a6010422b84610962014c16b80f1031222f43bd812f0f0d03c61a88134808304c401180410f121de445e8750816b0d4c022815d079a02d4231845900461e2416b87c8816b011409b8353079a014c16b81410f9222f4090813b0f0d014e1a9815d0f221e2402080230e7e115c0c4884f0f16014c05a81290f3101161a7834d06a204b43fe841b00da01140784129864a0ca442b83ff0251050640580410ee904de096835306a20d343ec87e70f7e05740118457096204dc0c4875700821f7a09bc7cd025e1fa416b8136827f0824078413b85a606942ba40498102012209bc7df0f9a1efc00b878e826b04dc09a4139804a1f3a09bc137011203143f741378eca00943af41358eda1fcc02088008267226c44a810c825b04b40c883510ebe1fbc0448351025a1fca098c7c100462022096c12d00820314400412d83221d940c38191004a04c40968752826306441a984570e9e06441a6815d00461da2096c15d032200942308375037a014c436812d0e7904be1e68399036e0dbc1e1412d85ae1daa094c0530371045614285ac82230c5c17b410b8ee6202402087fa81b7036c28d40fd832e0a0c23c81288167042c00d40a9848601ac05480610eaa020405940f5810203dc3ad40f38eda1dbc042876481df03f407740f181e2076c07940b38166076c0eb8550816716d40ec854680fb0dd403e405180a202cc3ed82f30fc102ce17780b281bf02042db40c98ba216442f085390a4603242ef40c5858a031205dc2c3018902c618080c4811f0b040624089857e0312042c2bd0189010615d80c4804f0ae40624025856e031200ac2c9018900362dd800d0bbe009c12f822d019609d402080bb08f611f4182844d0872131c07a8269010a148c00a857d0756174200ac0fb011e09d40488591004a0052042c0890bb1009e2dd800d0bbe097c013400d8b761764006808186060312006c22d019600342f080610101003600680f8804f009c2f0406180c2031200dc0850162006a03ec05300f900c606282f5099600c206dc0b70b6d021600d808501ba03843a140c181821552058c0db01c6037c3a240a9816202a207bc29d018b03dc06285b081ef171c07b85c9039e162c00781d50ad903de07b811b0a6903de08885cb0426162c08a807501ed04562b681ed01ed04462e381cf01ae162a07bc11d0a3903c62d185df07ca1762039c57500e6174a074c7b901ee1e9a062c1db0b8d001611c8004818308d42dd40a981521522059c0b30fb902c611a822f0b4d02a611a822d0a89027e16e80c081030c7c13d80f102210126024857a8037020400d80eb01d2)) (q (ReplayFast.packedGroup 4 0xc29185df019201dc03a857c802b016c06b85df0b22019c0488277088611340668023022a030a008c11f0007000408e85ba8003000408e85310002000c08e80d701dd000e000811d0b66000408e8011074a000c2de4011800204742df82130b0e004401080610016001c26083d9003212cc07a85b68023000408e806c8007047401c80df002e16da000c11f002a000402d800f0256004400185270426145a008c0110ba9000e007805b039e1654001826d03b2110c2a0844d047608042c24003816e163a000c0010a76143405e85368003005408f8029000202f400185d5004a0046109858c800700a4000831b017a0a0404c83f1000600a400080bd03b2153a000c0010a4e035c0e785168003147c109851704fe065c1088113014213140f78519062a00f40008055047a004408282b500b900a629285d300f207640e785570b2601bc06b85af0bc6032c03081df014e0ef43ca4015823e00a401f8073017a0052014c127007e0754014857900ae15d2014c05b0b020c7c419841706aa110c222844d083201ec00483b70ace18f416780650119009e2268311018e002a003c0fb000d009628f85d300e6175403a8536803b020400b401b81f216ea003c479000d005e07b87f2802b07542bf400b802a00740054015803601ac0c88025002a) (q (ReplayFast.packedGroup 3 0xc00281db0ba10016000809b000e046c0ed809d003e001406040078002046c07780010236046406d80010236046428d85b300c2043c063826d088e10fc06f80ec800b040403640038002046c07740018002076c00085390516000c291800d0b5a00142f0840f009a001c0774005806e009c2e8828b001a16b4137847b03ae011c2aa85a30472079400283ed005a00742ec40038206000600085d1002214e40018523002a17840048591012e113c22280570bb1002600880010006148c29c85d1002a005c20b883306aa178403c827f001e004c00483b7088618f40cd82ff038a02bc0054017800200442f085d10a72) (ReplayFast.packedGroup 1 0x408c80070006076c2914003800e000408d800303b6006a001c003000e00040ed85e1011600da001c00704e2)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok12871 : (runProg 6 (evenMask 217) (s12871,get4 s12871 0) p12871).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3368 := (m.bitC 4 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5902 := (m.poolC false [18] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h8 h12 h24 h60 h64 h72 h76 h80 h94 h99 h103 h104 h106 h112 h124
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u88 := (R u24 Z1201 24)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u40 := (R u104 Z2030 104)
  have u102 := (R u112 (R u104 (R u103 Z2058 103) 104) 112)
  have u100 := (R u112 (R u104 (R u103 Z2061 103) 104) 112)
  have u120 := (R u112 (R u104 (R u103 Z2064 103) 104) 112)
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u112 (R u109 (R u103 Z2410 103) 109) 112)
  have u110 := (R u112 (R u104 (R u80 Z2476 80) 104) 112)
  have u108 := (R u112 (R u104 (R u80 Z2479 80) 104) 112)
  have u128 := (R u112 (R u104 (R u80 Z2481 80) 104) 112)
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s12871 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R (R (R Z7781 u64 64) u99 99) u108 108) u128 128),(R u1 Z3 1),(R u1 Z3 1)⟩,Z1353,(R Z3050 u124 124),(R Z5994 u99 99)⟩,⟨Z290,(R u93 Z1583 93),Z3632,Z6226⟩,⟨(R u109 (R u93 Z664 93) 109),(R u12 Z2251 12),(R (R (R Z4578 u60 60) u100 100) u124 124),(R Z6582 u99 99)⟩,⟨Z1018,(R u113 Z2616 113),(R (R Z5507 u60 60) u124 124),(R Z7017 u108 108)⟩⟩,⟨⟨(R u1 Z38 1),Z1406,(R (R Z3260 u111 111) u128 128),Z6034⟩,⟨(R u24 (R u8 Z356 8) 24),Z1736,Z3797,Z6378⟩,⟨(R u49 (R u1 Z840 1) 49),(R u49 Z2499 49),(R (R Z5180 u60 60) u124 124),Z6654⟩,⟨(R u24 Z1108 24),Z2734,(R (R Z5640 u60 60) u124 124),Z7238⟩⟩,⟨⟨Z88,(R (R Z1462 u76 76) u124 124),Z3437,Z6102⟩,⟨(R (R Z509 u76 76) u106 106),Z1828,Z3866,(R (R Z6448 u64 64) u128 128)⟩,⟨Z936,(R u49 Z2526 49),(R (R Z5337 u60 60) u124 124),Z6748⟩,⟨(R Z1196 u88 88),Z2805,(R (R Z5768 u100 100) u106 106),(R (R (R Z7538 u64 64) u99 99) u128 128)⟩⟩,⟨⟨(R u12 (R u8 Z159 8) 12),(R u29 Z1506 29),Z3498,Z6164⟩,⟨(R u12 Z574 12),Z2150,Z4316,(R Z6542 u108 108)⟩,⟨Z991,Z2575,(R Z5439 u120 120),(R (R Z6849 u99 99) u108 108)⟩,⟨(R u29 Z1255 29),Z2952,(R (R (R Z5870 u60 60) u120 120) u124 124),(R Z7716 u108 108)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z7790 u64 64) u99 99) u128 128),(R u65 Z20 65),(R u65 Z20 65)⟩,(R Z1359 u94 94),(R u45 (R u29 Z3121 29) 45),Z6006⟩,⟨(R (R Z297 u72 72) u102 102),(R u93 Z1594 93),Z3642,Z6254⟩,⟨(R Z695 u16 16),(R u109 Z2322 109),(R (R Z4722 u60 60) u124 124),(R Z6592 u99 99)⟩,⟨Z1025,(R Z2652 u60 60),(R Z5545 u100 100),(R (R Z7094 u64 64) u128 128)⟩⟩,⟨⟨(R u1 Z44 1),Z1413,Z3319,Z6052⟩,⟨Z429,(R (R Z1761 u100 100) u102 102),Z3811,(R (R Z6400 u64 64) u128 128)⟩,⟨(R u113 (R u65 Z875 65) 113),(R u113 Z2508 113),(R (R Z5219 u60 60) u124 124),Z6668⟩,⟨(R (R Z1142 u88 88) u94 94),Z2750,(R (R (R Z5669 u60 60) u100 100) u124 124),Z7285⟩⟩,⟨⟨(R u1 Z99 1),(R u93 Z1490 93),Z3456,Z6120⟩,⟨(R u12 Z515 12),Z1838,Z3875,(R Z6500 u99 99)⟩,⟨Z960,(R u49 Z2531 49),(R (R Z5370 u60 60) u124 124),Z6768⟩,⟨(R u24 (R u8 Z1207 8) 24),(R u103 Z2833 103),(R (R (R Z5786 u60 60) u100 100) u124 124),(R (R Z7563 u64 64) u128 128)⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),(R u29 Z1510 29),Z3547,Z6184⟩,⟨(R u12 Z581 12),Z2156,(R Z4336 u102 102),Z6550⟩,⟨(R u24 Z995 24),(R u49 Z2579 49),(R (R Z5461 u60 60) u124 124),(R Z6864 u108 108)⟩,⟨(R u93 Z1299 93),(R (R Z2993 u106 106) u124 124),Z5958,(R (R Z7729 u64 64) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z7824 u108 108),(R u65 Z24 65),(R u65 Z24 65)⟩,Z1380,(R u109 (R u93 Z3150 93) 109),Z6016⟩,⟨(R u8 Z308 8),(R u49 (R u1 Z1669 1) 49),Z3677,Z6274⟩,⟨(R Z747 u16 16),(R u109 Z2326 109),(R Z5093 u102 102),(R (R (R Z6600 u64 64) u99 99) u128 128)⟩,⟨Z1035,(R (R Z2677 u100 100) u120 120),(R (R (R Z5581 u60 60) u120 120) u124 124),(R (R (R Z7144 u64 64) u99 99) u128 128)⟩⟩,⟨⟨(R u65 Z64 65),(R u12 Z1425 12),Z3337,(R Z6074 u108 108)⟩,⟨(R u65 Z452 65),(R Z1788 u39 39),Z3818,(R Z6414 u99 99)⟩,⟨Z907,(R u113 Z2512 113),(R (R Z5265 u60 60) u124 124),Z6682⟩,⟨Z1148,Z2769,(R (R (R Z5714 u60 60) u100 100) u124 124),Z7351⟩⟩,⟨⟨(R u1 Z103 1),(R u93 Z1494 93),Z3463,(R Z6136 u99 99)⟩,⟨(R Z559 u76 76),(R u109 (R u103 Z1912 103) 109),Z3881,Z6516⟩,⟨Z969,(R u113 Z2551 113),(R (R Z5399 u106 106) u120 120),(R (R Z6805 u64 64) u128 128)⟩,⟨(R u24 (R u8 Z1213 8) 24),(R u24 Z2853 24),(R (R (R (R Z5811 u60 60) u102 102) u120 120) u124 124),(R (R (R Z7617 u64 64) u108 108) u128 128)⟩⟩,⟨⟨(R u65 Z221 65),(R u29 Z1557 29),Z3578,(R Z6198 u99 99)⟩,⟨(R (R u12 Z590 12) u16 16),Z2199,(R Z4388 u102 102),Z6562⟩,⟨(R u24 Z1000 24),(R u49 Z2589 49),(R Z5475 u102 102),Z6876⟩,⟨Z1322,Z2999,Z5968,(R Z7748 u108 108)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z7835,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1394,(R (R (R Z3208 u94 94) u110 110) u128 128),Z6024⟩,⟨(R u103 Z345 103),(R u113 (R u65 Z1705 65) 113),Z3765,Z6350⟩,⟨(R u112 (R u80 Z807 80) 112),(R u45 Z2338 45),(R (R Z5124 u60 60) u124 124),(R Z6638 u108 108)⟩,⟨(R u93 Z1076 93),(R u49 Z2682 49),(R (R Z5605 u60 60) u124 124),(R (R Z7172 u64 64) u128 128)⟩⟩,⟨⟨(R u65 Z68 65),Z1441,Z3401,Z6090⟩,⟨Z478,Z1821,Z3830,Z6430⟩,⟨Z923,(R u113 Z2521 113),(R (R (R Z5307 u60 60) u120 120) u124 124),(R (R Z6708 u64 64) u128 128)⟩,⟨(R u24 Z1158 24),(R (R Z2784 u102 102) u120 120),(R (R Z5740 u60 60) u124 124),(R (R (R Z7382 u64 64) u108 108) u128 128)⟩⟩,⟨⟨(R u65 Z117 65),(R (R u93 Z1499 93) u94 94),Z3489,Z6150⟩,⟨(R u12 Z567 12),(R (R u103 (R Z2029 u99 99) 103) u111 111),Z4132,Z6528⟩,⟨Z986,(R u113 Z2555 113),Z5418,(R Z6839 u99 99)⟩,⟨(R u24 (R u8 Z1220 8) 24),(R u113 Z2927 113),(R (R (R (R Z5847 u60 60) u106 106) u120 120) u124 124),(R (R Z7696 u64 64) u128 128)⟩⟩,⟨⟨(R u8 Z262 8),(R u29 Z1568 29),Z3613,Z6212⟩,⟨(R u45 (R u29 Z638 29) 45),(R (R Z2238 u108 108) u111 111),(R (R Z4504 u60 60) u124 124),(R (R Z6574 u99 99) u108 108)⟩,⟨(R u24 Z1006 24),(R u113 Z2603 113),(R (R (R Z5491 u60 60) u106 106) u124 124),(R (R Z6958 u64 64) u128 128)⟩,⟨Z1337,(R Z3046 u124 124),Z5986,Z7761⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R (R (R Z7786 u64 64) u99 99) u128 128),(R u1 Z11 1),(R u1 Z11 1)⟩,(R Z1354 u94 94),Z3051,(R Z5996 u99 99)⟩,⟨(R Z294 u72 72),(R u93 Z1590 93),Z3633,(R (R Z6232 u64 64) u128 128)⟩,⟨Z671,(R u12 Z2257 12),(R (R (R Z4580 u60 60) u100 100) u124 124),(R Z6584 u99 99)⟩,⟨Z1019,Z2628,Z5526,(R (R (R Z7021 u64 64) u108 108) u128 128)⟩⟩,⟨⟨(R u1 Z39 1),Z1407,(R (R Z3261 u111 111) u128 128),Z6038⟩,⟨(R u24 (R u8 Z359 8) 24),Z1737,Z3799,Z6382⟩,⟨(R u49 (R u1 Z846 1) 49),(R u49 Z2505 49),(R (R (R Z5187 u60 60) u120 120) u124 124),Z6658⟩,⟨(R u24 Z1111 24),Z2742,(R (R (R Z5647 u60 60) u120 120) u124 124),(R Z7241 u108 108)⟩⟩,⟨⟨(R u1 Z89 1),(R (R Z1464 u76 76) u124 124),Z3451,Z6106⟩,⟨(R Z510 u106 106),Z1832,Z3868,Z6494⟩,⟨Z957,(R u49 Z2528 49),(R (R Z5349 u60 60) u124 124),Z6753⟩,⟨(R Z1198 u88 88),(R Z2810 u39 39),(R (R (R (R Z5771 u60 60) u100 100) u106 106) u124 124),(R (R (R Z7551 u64 64) u108 108) u128 128)⟩⟩,⟨⟨(R (R Z188 u72 72) u76 76),(R u29 Z1507 29),Z3500,(R (R Z6168 u64 64) u128 128)⟩,⟨(R u12 Z575 12),Z2151,Z4319,(R Z6544 u108 108)⟩,⟨Z992,(R u49 Z2576 49),Z5441,(R Z6850 u99 99)⟩,⟨(R u29 Z1267 29),Z2956,(R (R Z5872 u60 60) u124 124),(R (R (R Z7717 u64 64) u108 108) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z7793 u64 64) u99 99) u128 128),(R u65 Z21 65),(R u65 Z21 65)⟩,Z1360,(R u45 (R u29 Z3125 29) 45),Z6008⟩,⟨(R Z298 u102 102),Z1606,Z3644,Z6256⟩,⟨(R u80 Z708 80),(R u109 Z2323 109),(R (R Z4724 u60 60) u124 124),(R Z6594 u99 99)⟩,⟨Z1029,(R Z2653 u60 60),(R (R (R Z5548 u60 60) u100 100) u124 124),(R (R Z7106 u64 64) u128 128)⟩⟩,⟨⟨(R u1 Z45 1),(R u12 Z1416 12),Z3320,Z6058⟩,⟨(R u65 Z434 65),(R (R Z1762 u100 100) u106 106),Z3813,Z6408⟩,⟨(R u113 (R u65 Z876 65) 113),(R u113 Z2509 113),Z5223,(R (R Z6672 u64 64) u128 128)⟩,⟨(R (R Z1143 u88 88) u94 94),Z2754,(R (R (R Z5677 u60 60) u102 102) u124 124),Z7343⟩⟩,⟨⟨(R u1 Z100 1),(R u93 Z1491 93),Z3458,Z6128⟩,⟨(R u12 Z518 12),(R u45 Z1879 45),Z3878,(R Z6508 u108 108)⟩,⟨Z962,(R u49 Z2532 49),(R (R Z5375 u100 100) u106 106),(R Z6772 u108 108)⟩,⟨(R u24 Z1208 24),(R Z2835 u120 120),(R (R (R Z5787 u60 60) u100 100) u124 124),Z7578⟩⟩,⟨⟨(R (R (R Z192 u72 72) u76 76) u100 100),Z1526,Z3566,Z6190⟩,⟨(R u12 Z585 12),Z2189,(R Z4354 u120 120),Z6554⟩,⟨(R u24 Z996 24),(R u49 Z2586 49),(R (R Z5464 u100 100) u102 102),(R Z6865 u108 108)⟩,⟨Z1304,(R Z2994 u124 124),Z5960,(R (R Z7734 u99 99) u108 108)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z7825 u108 108),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1382,(R u109 (R u93 Z3151 93) 109),Z6018⟩,⟨(R u103 Z341 103),(R u49 (R u1 Z1675 1) 49),Z3679,Z6278⟩,⟨(R Z748 u16 16),(R (R (R u109 Z2328 109) u110 110) u111 111),Z5096,(R Z6632 u108 108)⟩,⟨(R Z1036 u88 88),(R (R Z2678 u100 100) u124 124),(R (R Z5584 u60 60) u124 124),(R (R (R Z7157 u64 64) u108 108) u128 128)⟩⟩,⟨⟨(R u65 Z65 65),(R u12 Z1427 12),Z3361,Z6078⟩,⟨Z455,Z1789,Z3823,(R Z6416 u99 99)⟩,⟨Z908,(R u113 Z2513 113),(R Z5271 u100 100),Z6684⟩,⟨(R u24 Z1149 24),Z2778,(R (R (R Z5722 u60 60) u102 102) u124 124),(R (R Z7352 u64 64) u128 128)⟩⟩,⟨⟨(R u1 Z104 1),(R u93 Z1495 93),Z3464,(R Z6142 u108 108)⟩,⟨(R Z560 u76 76),Z1943,Z3882,Z6518⟩,⟨Z979,(R u113 Z2552 113),(R (R Z5405 u60 60) u124 124),(R Z6811 u108 108)⟩,⟨(R u24 (R u8 Z1215 8) 24),Z2893,(R (R (R Z5814 u60 60) u102 102) u124 124),Z7625⟩⟩,⟨⟨Z244,(R u29 Z1564 29),Z3593,(R Z6200 u99 99)⟩,⟨(R u45 (R u29 Z628 29) 45),Z2209,(R Z4408 u120 120),Z6564⟩,⟨(R u24 Z1001 24),(R u49 Z2590 49),(R (R Z5477 u102 102) u120 120),(R (R Z6877 u64 64) u128 128)⟩,⟨Z1327,Z3018,Z5974,(R (R (R Z7753 u64 64) u108 108) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z7844,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1395,(R (R Z3209 u94 94) u110 110),(R (R Z6026 u64 64) u128 128)⟩,⟨(R u103 Z346 103),Z1712,Z3767,Z6362⟩,⟨(R u112 (R u80 Z813 80) 112),(R u45 Z2339 45),(R (R Z5145 u60 60) u124 124),(R Z6640 u108 108)⟩,⟨(R u93 Z1083 93),Z2705,(R (R Z5621 u102 102) u120 120),Z7177⟩⟩,⟨⟨(R u65 Z69 65),Z1444,Z3403,Z6094⟩,⟨(R Z506 u76 76),Z1822,Z3843,Z6432⟩,⟨Z931,(R u49 Z2523 49),(R (R Z5310 u60 60) u124 124),(R (R Z6712 u64 64) u128 128)⟩,⟨Z1191,(R (R Z2786 u102 102) u120 120),(R (R (R Z5747 u60 60) u120 120) u124 124),(R (R Z7387 u64 64) u128 128)⟩⟩,⟨⟨(R u65 Z125 65),(R u29 Z1501 29),Z3491,Z6154⟩,⟨(R u12 Z568 12),(R u109 Z2121 109),Z4136,(R (R Z6532 u64 64) u128 128)⟩,⟨Z988,(R u113 Z2556 113),(R Z5422 u102 102),(R Z6841 u108 108)⟩,⟨(R u24 (R u8 Z1221 8) 24),(R u113 Z2928 113),(R (R (R Z5857 u60 60) u120 120) u124 124),(R (R Z7698 u99 99) u108 108)⟩⟩,⟨⟨(R u8 Z263 8),(R u29 Z1569 29),Z3614,Z6214⟩,⟨(R u109 (R u93 Z654 93) 109),(R (R (R Z2240 u99 99) u108 108) u111 111),(R Z4538 u120 120),(R (R Z6576 u99 99) u108 108)⟩,⟨(R u24 Z1007 24),(R u113 Z2605 113),(R Z5492 u106 106),(R (R Z6970 u64 64) u128 128)⟩,⟨Z1347,(R Z3047 u124 124),Z5988,(R (R Z7762 u64 64) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z7788 u99 99),(R u1 Z18 1),(R u1 Z18 1)⟩,(R Z1355 u94 94),Z3105,(R Z6002 u108 108)⟩,⟨(R (R Z295 u72 72) u102 102),(R u93 Z1592 93),Z3639,Z6244⟩,⟨(R Z693 u16 16),(R u45 Z2297 45),(R (R (R Z4662 u60 60) u106 106) u124 124),(R Z6586 u99 99)⟩,⟨Z1023,(R Z2649 u60 60),(R (R Z5529 u60 60) u124 124),Z7029⟩⟩,⟨⟨(R u1 Z41 1),Z1408,(R Z3263 u111 111),Z6046⟩,⟨(R u24 (R u8 Z365 8) 24),(R (R (R Z1759 u100 100) u102 102) u106 106),Z3808,Z6386⟩,⟨(R u113 (R u65 Z866 65) 113),(R u113 Z2506 113),(R (R Z5190 u60 60) u124 124),Z6660⟩,⟨Z1114,Z2748,(R Z5648 u120 120),(R (R Z7247 u64 64) u128 128)⟩⟩,⟨⟨(R u1 Z91 1),(R u29 Z1483 29),Z3452,Z6114⟩,⟨(R (R Z511 u76 76) u106 106),Z1833,Z3873,Z6496⟩,⟨Z958,(R u49 Z2529 49),(R (R Z5360 u60 60) u124 124),(R Z6757 u108 108)⟩,⟨Z1200,(R u103 Z2829 103),(R (R (R Z5776 u60 60) u100 100) u124 124),Z7559⟩⟩,⟨⟨(R (R (R Z189 u72 72) u76 76) u100 100),(R u29 Z1508 29),Z3505,Z6172⟩,⟨(R u12 Z579 12),Z2152,Z4326,Z6546⟩,⟨Z993,(R u49 Z2577 49),Z5442,(R (R (R Z6855 u64 64) u99 99) u128 128)⟩,⟨(R u93 Z1281 93),Z2965,Z5902,Z7725⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z7795 u64 64) u99 99) u128 128),(R u65 Z22 65),(R u65 Z22 65)⟩,Z1368,(R u109 (R u93 Z3141 93) 109),Z6010⟩,⟨(R (R Z299 u72 72) u102 102),(R (R Z1629 u16 16) u64 64),Z3649,(R Z6260 u99 99)⟩,⟨(R (R Z722 u94 94) u110 110),(R u109 Z2324 109),(R (R Z5070 u60 60) u124 124),(R Z6596 u99 99)⟩,⟨Z1030,(R (R (R Z2675 u100 100) u120 120) u124 124),(R (R (R Z5556 u60 60) u102 102) u124 124),Z7118⟩⟩,⟨⟨(R u65 Z62 65),(R u12 Z1419 12),Z3325,Z6062⟩,⟨(R u65 Z440 65),(R (R Z1763 u102 102) u106 106),Z3816,Z6410⟩,⟨Z883,(R u113 Z2510 113),Z5229,Z6674⟩,⟨(R (R Z1145 u88 88) u94 94),Z2756,(R (R (R Z5702 u60 60) u120 120) u124 124),(R Z7344 u99 99)⟩⟩,⟨⟨(R u1 Z101 1),(R u93 Z1492 93),Z3460,Z6130⟩,⟨(R u12 Z519 12),(R u45 Z1880 45),Z3879,Z6512⟩,⟨Z967,(R u113 Z2549 113),(R (R (R Z5379 u60 60) u100 100) u124 124),(R (R Z6778 u64 64) u128 128)⟩,⟨(R u24 (R u8 Z1209 8) 24),(R u24 Z2844 24),(R (R (R Z5798 u102 102) u106 106) u120 120),(R (R Z7587 u64 64) u128 128)⟩⟩,⟨⟨(R (R (R Z193 u72 72) u76 76) u100 100),(R u29 Z1554 29),Z3572,Z6192⟩,⟨(R (R u12 Z587 12) u16 16),Z2197,(R Z4356 u120 120),Z6556⟩,⟨Z998,(R u49 Z2587 49),(R (R (R Z5470 u60 60) u100 100) u124 124),(R (R (R Z6868 u64 64) u108 108) u128 128)⟩,⟨Z1307,(R (R Z2996 u106 106) u124 124),Z5962,(R Z7735 u99 99)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R Z7826 u64 64) u108 108) u128 128),(R u65 Z26 65),(R u65 Z26 65)⟩,Z1383,(R Z3182 u64 64),Z6020⟩,⟨(R u103 Z342 103),(R u113 (R u65 Z1695 65) 113),Z3756,Z6284⟩,⟨(R u80 Z755 80),(R u45 Z2336 45),(R (R Z5099 u60 60) u124 124),(R Z6634 u108 108)⟩,⟨(R Z1040 u88 88),(R (R (R Z2679 u100 100) u120 120) u124 124),(R (R Z5585 u60 60) u124 124),Z7165⟩⟩,⟨⟨(R u65 Z66 65),(R u12 Z1430 12),Z3368,Z6082⟩,⟨(R u12 Z471 12),(R Z1791 u39 39),Z3824,(R Z6424 u108 108)⟩,⟨Z920,(R u113 Z2515 113),(R (R (R Z5274 u60 60) u100 100) u124 124),(R (R Z6688 u64 64) u128 128)⟩,⟨(R u24 Z1154 24),(R (R Z2781 u102 102) u120 120),(R (R Z5734 u106 106) u120 120),(R (R Z7361 u64 64) u128 128)⟩⟩,⟨⟨(R u65 Z115 65),(R u93 Z1496 93),Z3465,Z6146⟩,⟨(R Z561 u76 76),(R Z1948 u40 40),Z3885,Z6520⟩,⟨Z980,(R u113 Z2553 113),(R (R (R Z5412 u60 60) u120 120) u124 124),(R Z6832 u108 108)⟩,⟨(R u24 (R u8 Z1217 8) 24),(R u49 Z2895 49),(R (R (R Z5815 u60 60) u102 102) u124 124),(R (R Z7626 u64 64) u128 128)⟩⟩,⟨⟨Z247,(R u29 Z1565 29),Z3595,(R Z6206 u108 108)⟩,⟨(R u45 (R u29 Z634 29) 45),(R (R (R Z2236 u99 99) u108 108) u111 111),(R (R Z4410 u60 60) u124 124),(R (R Z6566 u64 64) u128 128)⟩,⟨(R u24 Z1002 24),(R u49 Z2591 49),(R (R (R Z5478 u60 60) u102 102) u124 124),(R (R Z6880 u64 64) u128 128)⟩,⟨Z1328,Z3038,Z5978,(R (R Z7758 u64 64) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R (R Z7845 u64 64) u128 128),(R u65 Z34 65),(R u65 Z34 65)⟩,Z1396,(R Z3234 u64 64),(R (R Z6028 u64 64) u128 128)⟩,⟨(R Z347 u72 72),Z1723,Z3793,(R Z6366 u99 99)⟩,⟨(R u112 (R u80 Z819 80) 112),(R u45 Z2395 45),(R (R (R Z5154 u60 60) u100 100) u124 124),(R Z6648 u108 108)⟩,⟨Z1095,(R u113 Z2708 113),(R (R (R Z5622 u60 60) u102 102) u124 124),(R Z7181 u108 108)⟩⟩,⟨⟨(R u65 Z70 65),Z1450,Z3432,(R (R Z6098 u64 64) u128 128)⟩,⟨(R (R Z507 u76 76) u106 106),Z1826,Z3854,Z6434⟩,⟨Z932,(R u49 Z2524 49),Z5313,(R Z6741 u108 108)⟩,⟨Z1193,Z2787,(R (R Z5750 u60 60) u124 124),Z7390⟩⟩,⟨⟨(R u65 Z126 65),(R u29 Z1503 29),Z3495,Z6156⟩,⟨(R u12 Z569 12),(R u109 Z2122 109),(R (R Z4302 u60 60) u124 124),(R Z6534 u99 99)⟩,⟨Z989,(R u113 Z2557 113),(R Z5434 u102 102),Z6842⟩,⟨(R u24 Z1223 24),(R u113 Z2939 113),(R (R Z5860 u60 60) u124 124),(R Z7703 u99 99)⟩⟩,⟨⟨Z267,(R u93 Z1580 93),Z3615,Z6218⟩,⟨(R u109 (R u93 Z660 93) 109),(R (R Z2241 u99 99) u111 111),(R (R Z4542 u60 60) u124 124),(R Z6578 u99 99)⟩,⟨(R u24 Z1008 24),(R u113 Z2612 113),(R (R (R Z5503 u60 60) u120 120) u124 124),Z6996⟩,⟨Z1348,(R Z3048 u124 124),Z5990,(R (R Z7767 u64 64) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z7789 u99 99),(R u65 Z19 65),(R u65 Z19 65)⟩,(R Z1358 u94 94),(R u45 (R u29 Z3115 29) 45),(R Z6004 u108 108)⟩,⟨(R (R Z296 u72 72) u102 102),(R u93 Z1593 93),Z3641,Z6252⟩,⟨(R Z694 u16 16),(R u45 Z2300 45),(R (R (R Z4710 u60 60) u120 120) u124 124),(R Z6588 u99 99)⟩,⟨Z1024,Z2651,(R (R Z5539 u60 60) u124 124),(R (R Z7033 u64 64) u128 128)⟩⟩,⟨⟨(R u1 Z42 1),Z1409,Z3318,Z6050⟩,⟨(R (R (R u8 Z375 8) u16 16) u40 40),(R (R (R Z1760 u100 100) u102 102) u106 106),Z3810,(R (R Z6398 u64 64) u128 128)⟩,⟨(R u113 (R u65 Z872 65) 113),(R u113 Z2507 113),(R (R Z5191 u60 60) u124 124),Z6664⟩,⟨Z1140,Z2749,(R (R Z5660 u60 60) u124 124),(R (R (R Z7277 u64 64) u108 108) u128 128)⟩⟩,⟨⟨(R u1 Z92 1),(R u93 Z1489 93),Z3454,Z6118⟩,⟨Z512,Z1834,Z3874,(R Z6498 u99 99)⟩,⟨Z959,(R u49 Z2530 49),(R Z5366 u106 106),(R (R Z6763 u64 64) u128 128)⟩,⟨(R u24 (R u8 Z1204 8) 24),(R u103 Z2832 103),(R (R (R (R Z5783 u60 60) u100 100) u120 120) u124 124),(R (R Z7560 u64 64) u128 128)⟩⟩,⟨⟨(R (R Z190 u72 72) u100 100),(R u29 Z1509 29),Z3506,Z6182⟩,⟨(R u12 Z580 12),Z2153,(R Z4334 u102 102),Z6548⟩,⟨(R u24 Z994 24),(R u49 Z2578 49),(R (R Z5451 u60 60) u124 124),(R Z6863 u108 108)⟩,⟨(R u93 Z1292 93),(R Z2968 u60 60),Z5954,(R (R Z7726 u64 64) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z7822 u64 64) u108 108) u128 128),(R u65 Z23 65),(R u65 Z23 65)⟩,Z1369,(R u109 (R u93 Z3147 93) 109),Z6014⟩,⟨Z300,(R (R (R Z1654 u88 88) u94 94) u128 128),Z3651,Z6272⟩,⟨(R Z745 u16 16),(R u109 Z2325 109),(R Z5092 u100 100),(R (R (R Z6598 u64 64) u99 99) u128 128)⟩,⟨Z1031,(R (R Z2676 u120 120) u124 124),(R (R (R Z5569 u60 60) u106 106) u124 124),(R (R Z7127 u64 64) u128 128)⟩⟩,⟨⟨(R u65 Z63 65),(R u12 Z1421 12),Z3328,(R Z6066 u99 99)⟩,⟨(R u65 Z446 65),(R Z1786 u39 39),Z3817,Z6412⟩,⟨Z906,(R u113 Z2511 113),(R (R Z5232 u60 60) u124 124),Z6676⟩,⟨(R (R Z1147 u88 88) u94 94),Z2757,(R (R Z5705 u60 60) u124 124),(R Z7346 u108 108)⟩⟩,⟨⟨(R u1 Z102 1),(R u93 Z1493 93),Z3462,(R Z6134 u99 99)⟩,⟨(R u12 Z522 12),(R u109 (R u103 Z1911 103) 109),Z3880,Z6514⟩,⟨Z968,(R u113 Z2550 113),(R (R (R Z5387 u60 60) u102 102) u124 124),(R Z6799 u108 108)⟩,⟨(R u24 (R u8 Z1211 8) 24),(R u24 Z2847 24),(R (R (R Z5804 u60 60) u102 102) u124 124),(R (R (R Z7604 u64 64) u99 99) u128 128)⟩⟩,⟨⟨Z218,(R u29 Z1556 29),Z3574,Z6196⟩,⟨(R (R u12 Z588 12) u16 16),Z2198,(R (R Z4358 u60 60) u124 124),Z6560⟩,⟨Z999,(R u49 Z2588 49),(R (R Z5474 u102 102) u106 106),(R (R Z6873 u64 64) u128 128)⟩,⟨Z1321,(R Z2997 u106 106),Z5966,(R (R (R Z7740 u64 64) u99 99) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R (R Z7831 u64 64) u108 108) u128 128),(R u65 Z27 65),(R u65 Z27 65)⟩,Z1388,(R (R (R Z3207 u94 94) u110 110) u128 128),Z6022⟩,⟨(R u103 Z344 103),(R u113 (R u65 Z1704 65) 113),Z3763,(R (R Z6292 u64 64) u128 128)⟩,⟨(R Z776 u111 111),(R u45 Z2337 45),(R (R Z5112 u60 60) u124 124),(R Z6636 u108 108)⟩,⟨(R u93 Z1070 93),(R (R (R Z2680 u100 100) u120 120) u124 124),(R (R Z5595 u60 60) u124 124),(R (R Z7166 u64 64) u128 128)⟩⟩,⟨⟨(R u65 Z67 65),Z1440,Z3395,Z6086⟩,⟨(R u12 Z472 12),Z1820,Z3825,Z6428⟩,⟨Z921,(R u113 Z2519 113),(R (R (R Z5282 u60 60) u102 102) u124 124),(R (R Z6700 u64 64) u128 128)⟩,⟨(R u24 Z1155 24),(R (R Z2783 u102 102) u120 120),(R (R (R Z5735 u60 60) u106 106) u124 124),(R (R (R Z7369 u64 64) u99 99) u128 128)⟩⟩,⟨⟨(R u65 Z116 65),(R u93 Z1497 93),Z3488,Z6148⟩,⟨(R Z563 u76 76),(R u104 (R u103 Z2013 103) 104),Z4130,Z6524⟩,⟨Z985,(R u113 Z2554 113),(R (R Z5415 u60 60) u124 124),(R (R Z6838 u64 64) u128 128)⟩,⟨(R u24 (R u8 Z1218 8) 24),(R u113 Z2921 113),(R (R (R Z5840 u60 60) u106 106) u124 124),(R Z7688 u99 99)⟩⟩,⟨⟨(R u8 Z261 8),(R u29 Z1567 29),Z3602,Z6210⟩,⟨(R u45 (R u29 Z637 29) 45),(R (R (R Z2237 u99 99) u108 108) u111 111),(R (R Z4458 u60 60) u124 124),(R (R Z6568 u64 64) u128 128)⟩,⟨Z1005,(R u113 Z2602 113),(R (R Z5490 u106 106) u120 120),Z6956⟩,⟨Z1335,Z3044,Z5980,Z7760⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z7847 u64 64) u128 128),Z35,Z35⟩,Z1400,(R Z3235 u64 64),Z6030⟩,⟨(R u8 Z354 8),Z1735,Z3794,(R Z6368 u99 99)⟩,⟨(R u80 (R (R Z824 u72 72) u76 76) 80),(R u45 Z2398 45),(R (R (R Z5162 u60 60) u102 102) u124 124),(R (R (R Z6652 u64 64) u108 108) u128 128)⟩,⟨(R u24 Z1107 24),Z2731,(R Z5623 u102 102),(R (R Z7187 u64 64) u128 128)⟩⟩,⟨⟨(R u65 Z71 65),(R Z1460 u76 76),Z3434,(R (R Z6100 u64 64) u128 128)⟩,⟨(R (R Z508 u76 76) u106 106),Z1827,Z3861,Z6436⟩,⟨Z933,(R u49 Z2525 49),(R Z5318 u102 102),(R (R Z6747 u64 64) u128 128)⟩,⟨(R Z1195 u88 88),Z2796,(R (R Z5751 u60 60) u124 124),(R (R Z7521 u64 64) u128 128)⟩⟩,⟨⟨(R u65 Z128 65),(R u29 Z1504 29),Z3496,Z6160⟩,⟨(R u12 Z573 12),Z2144,Z4314,(R Z6536 u99 99)⟩,⟨(R u24 Z990 24),(R u113 Z2558 113),(R Z5436 u106 106),(R (R Z6847 u64 64) u128 128)⟩,⟨Z1254,Z2942,(R (R (R Z5869 u60 60) u120 120) u124 124),(R (R (R Z7704 u64 64) u99 99) u128 128)⟩⟩,⟨⟨Z281,(R u93 Z1581 93),Z3620,Z6224⟩,⟨(R u109 (R u93 Z663 93) 109),(R u12 Z2246 12),(R Z4566 u100 100),(R Z6580 u99 99)⟩,⟨Z1017,(R u113 Z2614 113),(R (R Z5506 u60 60) u124 124),(R Z7004 u99 99)⟩,⟨Z1349,(R Z3049 u124 124),Z5992,(R (R Z7776 u99 99) u108 108)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p12871 ok12871)
