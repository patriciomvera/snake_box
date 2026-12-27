import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1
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
private def s36298 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3391803) (lf 8707908146763358076998) (lf 57349)) (node (lf 31338833174565) (lf 10469670940) (lf 31338833174565) (lf 31338833174565)) (node (lf 1441187619047702584) (lf 900818889037381684) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7852564549) (lf 1108019656671526939) (lf 7852564549) (lf 7852564549))) (node (node (lf 9740205152082650513412) (lf 3228009) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 103915460010125) (lf 123157516910646) (lf 103915460010125) (lf 103915460010125)) (node (lf 128106595147913) (lf 1130538755527983112) (lf 128106595147913) (lf 128106595147913)) (node (lf 68726792233005) (lf 1153055654153191432) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 29139004465157) (lf 13690830915) (lf 29139004465157) (lf 29139004465157)) (node (lf 103916265447589) (lf 918820091528314908) (lf 103916265447589) (lf 103916265447589)) (node (lf 7583965261) (lf 137999715434528) (lf 7583965261) (lf 7583965261)) (node (lf 7986896951) (lf 1107976775717404704) (lf 7986896951) (lf 7986896951))) (node (node (lf 990895282651873428) (lf 107213658914856) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 499763) (lf 7527172394363048755240) (lf 499763) (lf 499763)) (node (lf 1663131) (lf 1044936279022436408) (lf 1663131) (lf 1663131)) (node (lf 3514795) (lf 8707691956389057855526) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1597587) (lf 3342661) (lf 8781713142954398154832) (lf 1597587)) (node (lf 15637749927) (lf 10604118046) (lf 15637749927) (lf 15637749927)) (node (lf 680003) (lf 9298077853035035983936) (lf 680003) (lf 680003)) (node (lf 7047274567) (lf 882780298318970888) (lf 7047274567) (lf 7047274567))) (node (node (lf 13624270987) (lf 3424633) (lf 13624270987) (lf 13624270987)) (node (lf 16040452267) (lf 13690896460) (lf 16040452267) (lf 16040452267)) (node (lf 876619) (lf 1130531059214909452) (lf 876619) (lf 876619)) (node (lf 925807) (lf 936826793187606542) (lf 925807) (lf 925807))) (node (node (lf 10256632915856606773254) (lf 16912769148) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 31339772796951) (lf 774706002963824670) (lf 31339772796951) (lf 31339772796951)) (node (lf 1089988771729391762) (lf 138004682096672) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 7852597305) (lf 1071965570347876384) (lf 7852597305) (lf 7852597305))) (node (node (lf 53330676293663) (lf 900827140072210486) (lf 53330676293663) (lf 53330676293663)) (node (lf 2056383) (lf 7527082324569524437036) (lf 2056383) (lf 2056383)) (node (lf 16980353229) (lf 1130533261996294212) (lf 16980353229) (lf 16980353229)) (node (lf 3162391) (lf 7674728341350577111096) (lf 3162391) (lf 3162391)))) (node (node (node (lf 13221568645) (lf 3539279) (lf 9076897092324469669996) (lf 13221568645)) (node (lf 3154485291) (lf 105564659515436) (lf 3154485291) (lf 3154485291)) (node (lf 1026930679425286276) (lf 1135030259721961556) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15503777959) (lf 8707610875103090622472) (lf 15503777959) (lf 15503777959))) (node (node (lf 774704907278172292) (lf 3441023) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 12886311080) (lf 6346391615862070296604) (lf 12886311080) (lf 12886311080)) (node (lf 100344237589254090412032012) (lf 1071941932995690510) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1657386792662171752) (lf 1107966880112705556) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 118208171532423) (lf 85769423708188) (lf 118208171532423) (lf 118208171532423)) (node (lf 100617327796375) (lf 8264961087021922041886) (lf 100617327796375) (lf 100617327796375)) (node (lf 1540295949585891350) (lf 936838892849070116) (lf 1540295949585891350) (lf 1540295949585891350)) (node (lf 141304224719085) (lf 140753863868448) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 88253503491431971867082756) (lf 1135017070347386952) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 8389107757) (lf 1008900880974118956) (lf 8389107757) (lf 8389107757)) (node (lf 15101305041) (lf 1130538759688732742) (lf 15101305041) (lf 15101305041)) (node (lf 3195173) (lf 1153051259327840312) (lf 3195173) (lf 3195173)))) (node (node (node (lf 4764917767) (lf 3490139) (lf 4764917767) (lf 4764917767)) (node (lf 11068532865973856059428) (lf 11677859886) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 57729259986953) (lf 1130504670667014152) (lf 57729259986953) (lf 57729259986953)) (node (lf 128108407095464) (lf 1153030365385375752) (lf 128108407095464) (lf 128108407095464))) (node (node (lf 95667109314694) (lf 11678277678) (lf 95667109314694) (lf 95667109314694)) (node (lf 64324987412517) (lf 7527055294175667142684) (lf 64324987412517) (lf 64324987412517)) (node (lf 8707854109071898132620) (lf 1130537656821645332) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 64329148440629) (lf 8560226081394077073430) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 253979) (lf 963877533244899358) (lf 253979) (lf 253979)) (node (lf 35737953542185) (lf 8264916056523206393896) (lf 35737953542185) (lf 35737953542185)) (node (lf 761883) (lf 1044926383417786406) (lf 761883) (lf 761883)) (node (lf 17249042624) (lf 1153030367264423972) (lf 17249042624) (lf 17249042624))) (node (node (lf 88859811120682653817520134) (lf 117660831318102) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 532543) (lf 900815590502498350) (lf 532543) (lf 532543)) (node (lf 1990887) (lf 1130537662458789992) (lf 1990887) (lf 1990887)) (node (lf 3457327) (lf 8707908145663846449220) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 1106053) (lf 3522875) (lf 9076861042636729712710) (lf 1106053)) (node (lf 57728185999399) (lf 138548935098396) (lf 57728185999399) (lf 57728185999399)) (node (lf 1441187618913452064) (lf 1135006070466052148) (lf 1441187618913452064) (lf 1441187618913452064)) (node (lf 16443580645) (lf 140753998405750) (lf 16443580645) (lf 16443580645))) (node (node (lf 11342520455) (lf 3244397) (lf 11342520455) (lf 11342520455)) (node (lf 25841409253391) (lf 112163071557696) (lf 25841409253391) (lf 25841409253391)) (node (lf 15638012101) (lf 1130484879725854732) (lf 15638012101) (lf 15638012101)) (node (lf 139104127639725) (lf 1107962482066194444) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 10537312403) (lf 1597524) (lf 10537312403) (lf 10537312403)) (node (lf 134702591025301) (lf 1134992876326748188) (lf 134702591025301) (lf 134702591025301)) (node (lf 53331750395977) (lf 138001057775648) (lf 53331750395977) (lf 53331750395977)) (node (lf 7986896951) (lf 1044936275599491104) (lf 7986896951) (lf 7986896951))) (node (node (lf 18144022421519) (lf 918841537910636588) (lf 18144022421519) (lf 18144022421519)) (node (lf 516139) (lf 9298059825442386935848) (lf 516139) (lf 516139)) (node (lf 6510321741) (lf 1071957876786708536) (lf 6510321741) (lf 6510321741)) (node (lf 3211529) (lf 7674737338654227218470) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1409359877) (lf 3293511) (lf 9003083079038570184784) (lf 1409359877)) (node (lf 12416524453) (lf 98967321215016) (lf 12416524453) (lf 12416524453)) (node (lf 1728707) (lf 918844282663174216) (lf 1728707) (lf 1728707)) (node (lf 7986798663) (lf 1107960283042938888) (lf 7986798663) (lf 7986798663))) (node (node (lf 42333143932939) (lf 3187075) (lf 42333143932939) (lf 42333143932939)) (node (lf 12819226767) (lf 138552156323916) (lf 12819226767) (lf 12819226767)) (node (lf 1679437) (lf 1130537656284774412) (lf 1679437) (lf 1679437)) (node (lf 7449960495) (lf 7674674275065304383502) (lf 7449960495) (lf 7449960495))) (node (node (lf 10671546515) (lf 878288799225069596) (lf 10671546515) (lf 10671546515)) (node (lf 65424767508503) (lf 9297933719155262193694) (lf 65424767508503) (lf 65424767508503)) (node (lf 64327135043605) (lf 135250333057056) (lf 64327135043605) (lf 64327135043605)) (node (lf 1693418338862825528) (lf 1044949469739221024) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 303139) (lf 963877534855512118) (lf 303139) (lf 303139)) (node (lf 1400987) (lf 7084369473998944649260) (lf 1400987) (lf 1400987)) (node (lf 15101321375) (lf 140750642962500) (lf 15101321375) (lf 15101321375)) (node (lf 3391773) (lf 8560226100085774745656) (lf 3391773) (lf 3391773)))) (node (node (node (lf 11074183301) (lf 3424597) (lf 1153055660998295662) (lf 11074183301)) (node (lf 15772000427) (lf 117659287601196) (lf 15772000427) (lf 15772000427)) (node (lf 98531217821732469624815622) (lf 1130480481410842632) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7047274537) (lf 8707691939896383438856) (lf 7047274537) (lf 7047274537))) (node (node (lf 7527046286980775231620) (lf 13086916643) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 7717953587) (lf 6641584557038233780252) (lf 7717953587) (lf 7717953587)) (node (lf 112713566560397) (lf 140754333843470) (lf 112713566560397) (lf 112713566560397)) (node (lf 1990771) (lf 9076861015148939018260) (lf 1990771) (lf 1990771))) (node (node (lf 10134659209) (lf 810737553727979550) (lf 10134659209) (lf 10134659209)) (node (lf 9076653869361651925158) (lf 864777997390446622) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16577716439) (lf 1062939682415673380) (lf 16577716439) (lf 16577716439)) (node (lf 9445872513900345131228) (lf 8560036937906308562980) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 99517145063557) (lf 112163273179212) (lf 99517145063557) (lf 99517145063557)) (node (lf 12953559197) (lf 9298167914032467279916) (lf 12953559197) (lf 12953559197)) (node (lf 1153045214564942032) (lf 1130531063778312272) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3326245) (lf 1153056756886061112) (lf 3326245) (lf 3326245)))) (node (node (node (lf 11208302727) (lf 3408225) (lf 11208302727) (lf 11208302727)) (node (lf 11068532865973856010252) (lf 109963242962996) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 57729796874249) (lf 1130512367248523272) (lf 57729796874249) (lf 57729796874249)) (node (lf 15906726091) (lf 9002947931467330224136) (lf 15906726091) (lf 15906726091))) (node (node (lf 1204243) (lf 12080144436) (lf 1204243) (lf 1204243)) (node (lf 64325255864341) (lf 6715425576528734748700) (lf 64325255864341) (lf 64325255864341)) (node (lf 7449747527) (lf 1130494776001740822) (lf 7449747527) (lf 7449747527)) (node (lf 68727329169461) (lf 1153051257046138902) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1269899) (lf 1134993975838007326) (lf 1269899) (lf 1269899)) (node (lf 11511056563710617616424) (lf 8264925063722461151272) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 1810643) (lf 1071947981182058534) (lf 1810643) (lf 1810643)) (node (lf 141304157438144) (lf 9002947946860493013028) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 100616656707719) (lf 1135030259721961539) (lf 100616656707719) (lf 100616656707719)) (node (lf 4228243487) (lf 1008901980485746734) (lf 4228243487) (lf 4228243487)) (node (lf 1925315) (lf 1071986464089030764) (lf 1925315) (lf 1925315)) (node (lf 3375413) (lf 9003074065242245660740) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 1597573) (lf 3506497) (lf 9076897071433748742214) (lf 1597573)) (node (lf 57727112224777) (lf 98966650126366) (lf 57727112224777) (lf 57727112224777)) (node (lf 12953559225) (lf 864791189650931766) (lf 12953559225) (lf 12953559225)) (node (lf 15906676933) (lf 6124994647185017716744) (lf 15906676933) (lf 15906676933))) (node (node (lf 13490266249) (lf 3408241) (lf 13490266249) (lf 13490266249)) (node (lf 11142112669538808283150) (lf 12885819456) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 14027399305) (lf 828747552983023628) (lf 14027399305) (lf 14027399305)) (node (lf 1135037413930598604) (lf 1153035863212032012) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 12147990677) (lf 15033172003) (lf 12147990677) (lf 12147990677)) (node (lf 6936804533563976614036) (lf 7379454321087469649950) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 123709085556937) (lf 138001997414432) (lf 123709085556937) (lf 123709085556937)) (node (lf 135805928259766) (lf 891820483057057824) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 105014031999119) (lf 95663149309998) (lf 105014031999119) (lf 105014031999119)) (node (lf 1564861) (lf 1008898681950863400) (lf 1564861) (lf 1564861)) (node (lf 8389369941) (lf 140754334187576) (lf 8389369941) (lf 8389369941)) (node (lf 3326217) (lf 9002947947960004640806) (lf 3326217) (lf 3326217)))) (node (node (node (lf 2483134469) (lf 3457353) (lf 1153056758496673872) (lf 2483134469)) (node (lf 128105521160357) (lf 112161460944936) (lf 128105521160357) (lf 128105521160357)) (node (lf 97926681079912863791333380) (lf 1135017065582329928) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16577798375) (lf 8560027915313891016712) (lf 16577798375) (lf 16577798375))) (node (node (lf 9887797112474035109892) (lf 3416479) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 11745468585) (lf 16912449620) (lf 11745468585) (lf 11745468585)) (node (lf 59928551710789) (lf 828747553117241358) (lf 59928551710789) (lf 59928551710789)) (node (lf 131407344877742) (lf 8781587005880947834894) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 12282224791) (lf 900827138327379996) (lf 12282224791) (lf 12282224791)) (node (lf 93696104730989123407855654) (lf 783713202218582046) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 12544308434414017740820) (lf 17181925408) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 2056435) (lf 140751447654432) (lf 2056435) (lf 2056435))) (node (node (lf 1351843) (lf 1008913531800387648) (lf 1351843) (lf 1351843)) (node (lf 4362575925) (lf 864785692092792876) (lf 4362575925) (lf 4362575925)) (node (lf 53332555735073) (lf 1044943975603830854) (lf 53332555735073) (lf 53332555735073)) (node (lf 3359007) (lf 9076734934150581715000) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1006706695) (lf 3408215) (lf 1006706695) (lf 1006706695)) (node (lf 1417261) (lf 98967723868206) (lf 1417261) (lf 1417261)) (node (lf 8486466154191170060422) (lf 698140414741495816) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7047028777) (lf 8560172030501967134728) (lf 7047028777) (lf 7047028777))) (node (node (lf 2080497675) (lf 10940039198) (lf 2080497675) (lf 2080497675)) (node (lf 16308936883) (lf 6715389547731715719196) (lf 16308936883) (lf 16308936883)) (node (lf 114912724033677) (lf 1130511268542185492) (lf 114912724033677) (lf 114912724033677)) (node (lf 16443662547) (lf 1153056754470141972) (lf 16443662547) (lf 16443662547))) (node (node (lf 1515671) (lf 864780749256523806) (lf 1515671) (lf 1515671)) (node (lf 9076653868811560468630) (lf 1008893184392724510) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 135804116066455) (lf 1130538757407031332) (lf 135804116066455) (lf 135804116066455)) (node (lf 9335178535360133824700) (lf 8707691955289546227748) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 8412526040113757855906) (lf 117653516222531) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 16980091061) (lf 8264961095818015064110) (lf 16980091061) (lf 16980091061)) (node (lf 843811) (lf 1130537660848177232) (lf 843811) (lf 843811)) (node (lf 3309863) (lf 9076689904751377694788) (lf 3309863) (lf 3309863)))) (node (node (node (lf 13355835527) (lf 3514795) (lf 13355835527) (lf 13355835527)) (node (lf 95119232770189) (lf 123157382692916) (lf 95119232770189) (lf 95119232770189)) (node (lf 13490512069) (lf 1130531058946473992) (lf 13490512069) (lf 13490512069)) (node (lf 1941613) (lf 9003056017858387312648) (lf 1941613) (lf 1941613))) (node (node (lf 3422740499) (lf 12886237248) (lf 3422740499) (lf 3422740499)) (node (lf 93091568025198314593337380) (lf 819740899725983772) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 5033746447) (lf 1130512368188047382) (lf 5033746447) (lf 5033746447)) (node (lf 138554908754148) (lf 747687700647411744) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 33537319477261) (lf 900812295390167080) (lf 33537319477261) (lf 33537319477261)) (node (lf 106115288719529) (lf 7527082322370501181480) (lf 106115288719529) (lf 106115288719529)) (node (lf 1827027) (lf 140748629696550) (lf 1827027) (lf 1827027)) (node (lf 3219847) (lf 9003056033251550101540) (lf 3219847) (lf 3219847))) (node (node (lf 127005875364007) (lf 92369446043676) (lf 127005875364007) (lf 127005875364007)) (node (lf 12953575599) (lf 1135002771931398190) (lf 12953575599) (lf 12953575599)) (node (lf 8929278100447367282850) (lf 1108015258624950299) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3522869) (lf 1153055658179723332) (lf 3522869) (lf 3522869))))) (node (node (node (node (lf 1597575) (lf 3195205) (lf 8781695128555888640080) (lf 1597575)) (node (lf 92919941079177) (lf 112160789856286) (lf 92919941079177) (lf 92919941079177)) (node (lf 1597507) (lf 9298059833138968330294) (lf 1597507) (lf 1597507)) (node (lf 15369543845) (lf 1153003977105915912) (lf 15369543845) (lf 15369543845))) (node (node (lf 9597722763) (lf 3539315) (lf 9597722763) (lf 9597722763)) (node (lf 11142328850567594819598) (lf 117661166649416) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1663051) (lf 1130512367516958732) (lf 1663051) (lf 1663051)) (node (lf 9298226494919463764140) (lf 1153051256375050252) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 1237015) (lf 1335408) (lf 1237015) (lf 1237015)) (node (lf 9002857884217955877012) (lf 9297915704756752678942) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 15034097864) (lf 138004279394336) (lf 15034097864) (lf 15034097864)) (node (lf 1112522164304265398) (lf 1107993268392067104) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 999903581552459918) (lf 963869287243235380) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 2056381) (lf 6715398563727063498796) (lf 2056381) (lf 2056381)) (node (lf 8389369885) (lf 1130517868833275972) (lf 8389369885) (lf 8389369885)) (node (lf 3162383) (lf 1153052357631524902) (lf 3162383) (lf 3162383)))) (node (node (node (lf 4630814725) (lf 3457357) (lf 9076897090125446414440) (lf 4630814725)) (node (lf 15637749897) (lf 11275206696) (lf 15637749897) (lf 15637749897)) (node (lf 112713432342661) (lf 112157702914124) (lf 112713432342661) (lf 112713432342661)) (node (lf 16040911047) (lf 6789149491433807593480) (lf 16040911047) (lf 16040911047))) (node (node (lf 112710479093899) (lf 3539325) (lf 112710479093899) (lf 112710479093899)) (node (lf 105564794618024) (lf 15033303136) (lf 105564794618024) (lf 105564794618024)) (node (lf 51132727140365) (lf 1044920335231418382) (lf 51132727140365) (lf 51132727140365)) (node (lf 62129856946281) (lf 1153051256509267982) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 14429905047) (lf 963856087936163868) (lf 14429905047) (lf 14429905047)) (node (lf 105015777091751) (lf 6715425577628246376478) (lf 105015777091751) (lf 105015777091751)) (node (lf 47834326425623) (lf 1130504672546062372) (lf 47834326425623) (lf 47834326425623)) (node (lf 1711436585663037500) (lf 140753326932000) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 1351717) (lf 109964249694280) (lf 1351717) (lf 1351717)) (node (lf 4094074925) (lf 900814489111822380) (lf 4094074925) (lf 4094074925)) (node (lf 193520556703776) (lf 1071965573368102982) (lf 193520556703776) (lf 193520556703776)) (node (lf 3490079) (lf 1153049060304551992) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1543626759) (lf 3359067) (lf 1543626759) (lf 1543626759)) (node (lf 33538124849165) (lf 112161863598126) (lf 33538124849165) (lf 33538124849165)) (node (lf 57729259987013) (lf 738675560167014408) (lf 57729259987013) (lf 57729259987013)) (node (lf 128108541542568) (lf 1153029265873731592) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 96217938911371) (lf 13087604776) (lf 96217938911371) (lf 96217938911371)) (node (lf 1482805) (lf 8264916049926136627228) (lf 1482805) (lf 1482805)) (node (lf 130305886822541) (lf 1130531059751780372) (lf 130305886822541) (lf 130305886822541)) (node (lf 2007157) (lf 7305658333195195957270) (lf 2007157) (lf 2007157))) (node (node (lf 1515657) (lf 86867056287774) (lf 1515657) (lf 1515657)) (node (lf 3825655861) (lf 1134993975838375966) (lf 3825655861) (lf 3825655861)) (node (lf 1843401) (lf 1130504672680280102) (lf 1843401) (lf 1843401)) (node (lf 25636487230) (lf 1153022670682914852) (lf 25636487230) (lf 25636487230))) (node (node (lf 1368103) (lf 7516880963) (lf 1368103) (lf 1368103)) (node (lf 1564735) (lf 8265006131814288850990) (lf 1564735) (lf 1564735)) (node (lf 1990885) (lf 1130533264412213352) (lf 1990885) (lf 1990885)) (node (lf 3440941) (lf 8781587035567761784900) (lf 3440941) (lf 3440941)))) (node (node (node (lf 7305658333200028598407) (lf 3309923) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 15906218149) (lf 109963377180726) (lf 15906218149) (lf 15906218149)) (node (lf 128107132035271) (lf 1130534357481406472) (lf 128107132035271) (lf 128107132035271)) (node (lf 59930564993069) (lf 9076861008551869251592) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 7748434236364146507923) (lf 13423108168) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 101716973740197) (lf 7896071240443822080028) (lf 101716973740197) (lf 101716973740197)) (node (lf 1504262754050588686) (lf 1130537656955863062) (lf 1504262754050588686) (lf 1504262754050588686)) (node (lf 138554908639412) (lf 1107975676205760544) (lf 138554908639412) (lf 138554908639412))) (node (node (lf 85837127663781805736280076) (lf 918841537642201128) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 12416622761) (lf 819747496795750440) (lf 12416622761) (lf 12416622761)) (node (lf 1728715) (lf 891813891691561016) (lf 1728715) (lf 1728715)) (node (lf 3350935) (lf 1153055656032239652) (lf 3350935) (lf 3350935))) (node (node (lf 8486285992611741450374) (lf 100066027552796) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 12819226783) (lf 7527136372163099492404) (lf 12819226783) (lf 12819226783)) (node (lf 7047258181) (lf 1130537662861443182) (lf 7047258181) (lf 7047258181)) (node (lf 3506487) (lf 8781587036667273412678) (lf 3506487) (lf 3506487)))))) (node (node (node (node (node (lf 155653) (lf 3440955) (lf 9003056051943247773766) (lf 155653)) (node (lf 22542605918217) (lf 117658213859356) (lf 22542605918217) (lf 22542605918217)) (node (lf 11806208975238779568160) (lf 9298059832039456702516) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 7852564517) (lf 1130538762775740532) (lf 7852564517) (lf 7852564517))) (node (node (lf 9740205152082650513412) (lf 3309929) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 130303739076749) (lf 12214730806) (lf 130303739076749) (lf 130303739076749)) (node (lf 14027399365) (lf 140747891343368) (lf 14027399365) (lf 14027399365)) (node (lf 110016824881924623630630988) (lf 1153056753664835592) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 46732801187861) (lf 13691805772) (lf 46732801187861) (lf 46732801187861)) (node (lf 134702859493557) (lf 9298077833243826683932) (lf 134702859493557) (lf 134702859493557)) (node (lf 6510223433) (lf 91269867290656) (lf 6510223433) (lf 6510223433)) (node (lf 974935) (lf 882806686598234144) (lf 974935) (lf 974935))) (node (node (lf 990895282651873420) (lf 1135014319756378152) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 499755) (lf 900812290088566824) (lf 499755) (lf 499755)) (node (lf 9224371956932425629850) (lf 1130531062167699512) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3547567) (lf 9076626837863919976486) (lf 3547567) (lf 3547567)))) (node (node (node (lf 7158066364012550996100) (lf 3162439) (lf 9003074071839315427408) (lf 7158066364012550996100)) (node (lf 101716168335497) (lf 138549069316126) (lf 101716168335497) (lf 101716168335497)) (node (lf 1614019) (lf 105560633147456) (lf 1614019) (lf 1614019)) (node (lf 7047274535) (lf 891787497707929608) (lf 7047274535) (lf 7047274535))) (node (node (lf 7453250302387237781643) (lf 3449251) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 12819226791) (lf 117661435084876) (lf 12819226791) (lf 12819226791)) (node (lf 614411) (lf 1062934733606715404) (lf 614411) (lf 614411)) (node (lf 7584210991) (lf 1107963581577822222) (lf 7584210991) (lf 7584210991))) (node (node (lf 10256777031044682629126) (lf 16912449603) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 34638441930791) (lf 7895981169550786134046) (lf 34638441930791) (lf 34638441930791)) (node (lf 46734814781461) (lf 134150821412896) (lf 46734814781461) (lf 46734814781461)) (node (lf 206716105818216) (lf 1098987168514752544) (lf 206716105818216) (lf 206716105818216))) (node (node (lf 53330676293661) (lf 100061195821110) (lf 53330676293661) (lf 53330676293661)) (node (lf 1466539) (lf 810742496564248620) (lf 1466539) (lf 1466539)) (node (lf 14832738461) (lf 1130534361507938372) (lf 14832738461) (lf 14832738461)) (node (lf 3211543) (lf 1153029269094957112) (lf 3211543) (lf 3211543)))) (node (node (node (lf 10000375941) (lf 3244369) (lf 1153055660864077932) (lf 10000375941)) (node (lf 3154468875) (lf 109962706092076) (lf 3154468875) (lf 3154468875)) (node (lf 1026932878448541828) (lf 1135030259722092640) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 9076870068535266164902) (lf 1153012773199069192) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 918820095354028164) (lf 3473791) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 1466419) (lf 6420178592157042720796) (lf 1466419) (lf 1466419)) (node (lf 100344827939109294114947084) (lf 1130534357884059662) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1657386792662171728) (lf 7674584206371291693076) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 118209782210711) (lf 1134992876326379548) (lf 118209782210711) (lf 118209782210711)) (node (lf 105015642742935) (lf 9297978755151535980574) (lf 105015642742935) (lf 105015642742935)) (node (lf 14430134471) (lf 1130517866685792292) (lf 14430134471) (lf 14430134471)) (node (lf 141304224719069) (lf 140753998102560) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 88255274378863047984037892) (lf 112155823800355) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8389107741) (lf 94565516869676) (lf 8389107741) (lf 8389107741)) (node (lf 17248821469) (lf 140750777180230) (lf 17248821469) (lf 17248821469)) (node (lf 3227941) (lf 1153052358839484472) (lf 3227941) (lf 3227941)))) (node (node (node (lf 4765048839) (lf 3539291) (lf 4765048839) (lf 4765048839)) (node (lf 11068532857727317475340) (lf 138550143057966) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 57729796874309) (lf 882790748243132424) (lf 57729796874309) (lf 57729796874309)) (node (lf 7449976939) (lf 8560226073697495678984) (lf 7449976939) (lf 7449976939))) (node (node (lf 95668115988618) (lf 11677491246) (lf 95668115988618) (lf 95668115988618)) (node (lf 33538930286629) (lf 783712102706954268) (lf 33538930286629) (lf 33538930286629)) (node (lf 8707854107422429315212) (lf 140747891441684) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 8389566549) (lf 1153035863883120662) (lf 8389566549) (lf 8389566549))) (node (node (lf 1286299) (lf 1008913529518686238) (lf 1286299) (lf 1286299)) (node (lf 4362543157) (lf 9297933724652820332584) (lf 4362543157) (lf 4362543157)) (node (lf 680011) (lf 1130531060959739942) (lf 680011) (lf 680011)) (node (lf 141304157438144) (lf 8560226089090658467876) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 88859811120685952352403462) (lf 1135024764781297750) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 4228309039) (lf 9298059828740921819182) (lf 4228309039) (lf 4228309039)) (node (lf 1892547) (lf 1108013062084804712) (lf 1892547) (lf 1892547)) (node (lf 3506479) (lf 9003056050843736145988) (lf 3506479) (lf 3506479))))) (node (node (node (node (lf 1138821) (lf 3350935) (lf 1153051260267364422) (lf 1138821)) (node (lf 57727112241161) (lf 92369580261406) (lf 57727112241161) (lf 57727112241161)) (node (lf 12953575609) (lf 9298167918430513791028) (lf 12953575609) (lf 12953575609)) (node (lf 15638241477) (lf 140754334695542) (lf 15638241477) (lf 15638241477))) (node (node (lf 13490004103) (lf 3309933) (lf 13490004103) (lf 13490004103)) (node (lf 61026049810447) (lf 12885590080) (lf 61026049810447) (lf 61026049810447)) (node (lf 13490495625) (lf 85221546655756) (lf 13490495625) (lf 13490495625)) (node (lf 139104127590605) (lf 1153030365653811212) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 12147925139) (lf 14362632278) (lf 12147925139) (lf 12147925139)) (node (lf 103915996881045) (lf 6346436652957855711262) (lf 103915996881045) (lf 103915996881045)) (node (lf 62128917192781) (lf 107762541953056) (lf 62128917192781) (lf 62128917192781)) (node (lf 7986798679) (lf 1062950674377408544) (lf 7986798679) (lf 7986798679))) (node (node (lf 10551816850933027127318) (lf 107213927350316) (lf 10551816850933027127318) (lf 10551816850933027127318)) (node (lf 516123) (lf 918826688598081576) (lf 516123) (lf 516123)) (node (lf 8389402717) (lf 1130534360702631992) (lf 8389402717) (lf 8389402717)) (node (lf 3227913) (lf 1153030367398641702) (lf 3227913) (lf 3227913)))) (node (node (node (lf 2483101701) (lf 3342663) (lf 9076870055333542608976) (lf 2483101701)) (node (lf 11342749833) (lf 100066832859176) (lf 11342749833) (lf 11342749833)) (node (lf 1613893) (lf 9298077857433082495048) (lf 1613893) (lf 1613893)) (node (lf 7986798631) (lf 6125057697579801018376) (lf 7986798631) (lf 7986798631))) (node (node (lf 24740957888517) (lf 3219847) (lf 24740957888517) (lf 24740957888517)) (node (lf 16040452239) (lf 14362001492) (lf 16040452239) (lf 16040452239)) (node (lf 44535388921925) (lf 140754333827084) (lf 44535388921925) (lf 44535388921925)) (node (lf 909359) (lf 1153029266276384782) (lf 909359) (lf 909359))) (node (node (lf 12282159251) (lf 878297595318222876) (lf 12282159251) (lf 12282159251)) (node (lf 30239992635415) (lf 6715398556030482104350) (lf 30239992635415) (lf 30239992635415)) (node (lf 12544308438262509879364) (lf 138005219033120) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 206716105719864) (lf 1062963868517138464) (lf 206716105719864) (lf 206716105719864))) (node (node (lf 319523) (lf 107214598438966) (lf 319523) (lf 319523)) (node (lf 2056363) (lf 819749695819005996) (lf 2056363) (lf 2056363)) (node (lf 14967038111) (lf 140754334285892) (lf 14967038111) (lf 14967038111)) (node (lf 3440925) (lf 8707800052675719594040) (lf 3440925) (lf 3440925)))) (node (node (node (lf 13221666949) (lf 3473749) (lf 1153056760509939822) (lf 13221666949)) (node (lf 11745452171) (lf 123156845821996) (lf 11745452171) (lf 11745452171)) (node (lf 1035945575462789314) (lf 698136016694919176) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 7584161893) (lf 9002839845076273135624) (lf 7584161893) (lf 7584161893))) (node (node (lf 918828892453707908) (lf 10940022812) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 92487031301390908245950482) (lf 7527028272577902870556) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 130305886871693) (lf 1130494775867523092) (lf 130305886871693) (lf 130305886871693)) (node (lf 7986913395) (lf 1153051256911921172) (lf 7986913395) (lf 7986913395))) (node (node (lf 1237141) (lf 878300893987373086) (lf 1237141) (lf 1237141)) (node (lf 9076653869361651925142) (lf 9298023791147809767454) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 16577650887) (lf 1130533259848810532) (lf 16577650887) (lf 16577650887)) (node (lf 9445872513900345131196) (lf 8707610890496253411364) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 125906229469349) (lf 1135019264605519939) (lf 125906229469349) (lf 125906229469349)) (node (lf 16980123837) (lf 7084369475098456277038) (lf 16980123837) (lf 16980123837)) (node (lf 843877) (lf 1062963871671484496) (lf 843877) (lf 843877)) (node (lf 3162407) (lf 7674737355146901635140) (lf 3162407) (lf 3162407)))) (node (node (node (lf 13355786375) (lf 3440993) (lf 13355786375) (lf 13355786375)) (node (lf 11611234469) (lf 112162266251316) (lf 11611234469) (lf 11611234469)) (node (lf 12101532530700077023300) (lf 936833943771676680) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 15906726059) (lf 9076734907762302648328) (lf 15906726059) (lf 15906726059))) (node (node (lf 1543675923) (lf 13087703092) (lf 1543675923) (lf 1543675923)) (node (lf 33538661720085) (lf 810733702350274588) (lf 33538661720085) (lf 33538661720085)) (node (lf 5436399631) (lf 828747553654112278) (lf 5436399631) (lf 5436399631)) (node (lf 64328208916533) (lf 1153052356557783062) (lf 64328208916533) (lf 64328208916533))) (node (node (lf 1286173) (lf 1135014319085289502) (lf 1286173) (lf 1286173)) (node (lf 106115288719541) (lf 783718701655769128) (lf 106115288719541) (lf 106115288719541)) (node (lf 1810635) (lf 1130534359494672422) (lf 1810635) (lf 1810635)) (node (lf 3162371) (lf 9076734923155465437220) (lf 3162371) (lf 3162371))) (node (node (lf 127005875314855) (lf 138546787516483) (lf 127005875314855) (lf 127005875314855)) (node (lf 516143) (lf 95665028497454) (lf 516143) (lf 516143)) (node (lf 1925283) (lf 1130534364192292972) (lf 1925283) (lf 1925283)) (node (lf 3391797) (lf 9076861041537218084932) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 1138823) (lf 3522881) (lf 1153055658313941062) (lf 1138823)) (node (lf 57728185999369) (lf 100066161770526) (lf 57728185999369) (lf 57728185999369)) (node (lf 17248559293) (lf 9298023804341949300790) (lf 17248559293) (lf 17248559293)) (node (lf 15906676901) (lf 7305586267904576503816) (lf 15906676901) (lf 15906676901))) (node (node (lf 900812293645844612) (lf 3457393) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 11142328850567594852390) (lf 138551351017536) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 128107132035209) (lf 1130504670935449612) (lf 128107132035209) (lf 128107132035209)) (node (lf 1135037413930598572) (lf 8707908114877520871436) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 12147925125) (lf 15033720928) (lf 12147925125) (lf 12147925125)) (node (lf 9002857885867424759972) (lf 7527028273677414498334) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 123159329734856) (lf 114359611818016) (lf 123159329734856) (lf 123159329734856)) (node (lf 135805928128694) (lf 936856480001851424) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 855771350710796430) (lf 878301994975412276) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1548467) (lf 92366493614120) (lf 1548467) (lf 1548467)) (node (lf 6241820701) (lf 891820488761327684) (lf 6241820701) (lf 6241820701)) (node (lf 3195149) (lf 9076734924254977064998) (lf 3195149) (lf 3195149)))) (node (node (node (lf 4630618117) (lf 3375437) (lf 9076861061328427384936) (lf 4630618117)) (node (lf 128104447385737) (lf 11274977320) (lf 128104447385737) (lf 128104447385737)) (node (lf 97926681115941660810297348) (lf 8265105225299742343240) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15638257863) (lf 8707601867903835865096) (lf 15638257863) (lf 15638257863))) (node (node (lf 9887797121270128132100) (lf 3441021) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 12953444525) (lf 123159664394326) (lf 12953444525) (lf 12953444525)) (node (lf 42336231399437) (lf 1130511268139532302) (lf 42336231399437) (lf 42336231399437)) (node (lf 16040935598) (lf 9002947934765865107470) (lf 16040935598) (lf 16040935598))) (node (node (lf 14429708439) (lf 918820090991370268) (lf 14429708439) (lf 14429708439)) (node (lf 93696104730989123407855638) (lf 8264925058224903012382) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 12544308438262509764628) (lf 747687708499165220) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 2056427) (lf 1062977062656868384) (lf 2056427) (lf 2056427))) (node (node (lf 1368227) (lf 1135012667535679552) (lf 1368227) (lf 1368227)) (node (lf 4362575917) (lf 7896071249239915102252) (lf 4362575917) (lf 4362575917)) (node (lf 193520556802128) (lf 1130531063107223622) (lf 193520556802128) (lf 193520556802128)) (node (lf 3408159) (lf 8707908139066776682552) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1543577607) (lf 3424599) (lf 1543577607) (lf 1543577607)) (node (lf 24741897609229) (lf 100067235512366) (lf 24741897609229) (lf 24741897609229)) (node (lf 1035945575395639430) (lf 1130485978969063432) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 108807456308923179341512744) (lf 8707745983091911983112) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 3154239499) (lf 10603749406) (lf 3154239499) (lf 3154239499)) (node (lf 12282388627) (lf 7084324429206577840156) (lf 12282388627) (lf 12282388627)) (node (lf 121510062301325) (lf 1130512368053829652) (lf 121510062301325) (lf 121510062301325)) (node (lf 16443662515) (lf 1044917583901622294) (lf 16443662515) (lf 16443662515))) (node (node (lf 12416360585) (lf 878307491057238046) (lf 12416360585) (lf 12416360585)) (node (lf 1515577) (lf 86868935475230) (lf 1515577) (lf 1515577)) (node (lf 9076798001593970114710) (lf 140748495478820) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 25636552814) (lf 8781478931584518651940) (lf 25636552814) (lf 25636552814))) (node (node (lf 8412490009117514285188) (lf 117660831105108) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 12684992669) (lf 819750797209681966) (lf 12684992669) (lf 12684992669)) (node (lf 106994141370981130044981282) (lf 1130538760359821392) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3326247) (lf 1153030369411907652) (lf 3326247) (lf 3326247)))) (node (node (node (lf 11208417415) (lf 3539297) (lf 11208417415) (lf 11208417415)) (node (lf 130303739125901) (lf 12080513076) (lf 130303739125901) (lf 130303739125901)) (node (lf 128106595147973) (lf 1062934733338279944) (lf 128106595147973) (lf 128106595147973)) (node (lf 68727060930667) (lf 9076842994153359736840) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 10134659219) (lf 12885450816) (lf 10134659219) (lf 10134659219)) (node (lf 93091568025198314593337364) (lf 9297978754052024352796) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 7449698319) (lf 1044920335768289302) (lf 7449698319) (lf 7449698319)) (node (lf 1135041812513980596) (lf 828752495148040224) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 51129505521677) (lf 900812289283219496) (lf 51129505521677) (lf 51129505521677)) (node (lf 12953526455) (lf 810740297540993064) (lf 12953526455) (lf 12953526455)) (node (lf 1827019) (lf 140754334040102) (lf 1827019) (lf 1827019)) (node (lf 3260675) (lf 9003074047650059616292) (lf 3260675) (lf 3260675))) (node (node (lf 127005875298439) (lf 94568469331996) (lf 127005875298439) (lf 127005875298439)) (node (lf 12953575583) (lf 819754093865517108) (lf 12953575583) (lf 12953575583)) (node (lf 1876069) (lf 1108015261108060268) (lf 1876069) (lf 1876069)) (node (lf 3359031) (lf 1153056757691367492) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1204363) (lf 3227973) (lf 9003056057440805912656) (lf 1204363)) (node (lf 128104447402149) (lf 10603888670) (lf 128104447402149) (lf 128104447402149)) (node (lf 565315) (lf 1135007169977679926) (lf 565315) (lf 565315)) (node (lf 1892455) (lf 738665108095631368) (lf 1892455) (lf 1892455))) (node (node (lf 11476770955) (lf 3252619) (lf 11476770955) (lf 11476770955)) (node (lf 91277957943849737030778894) (lf 123158724870216) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 630859) (lf 936833944040112140) (lf 630859) (lf 630859)) (node (lf 1135037413527748780) (lf 1153052355886694412) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 30238650327059) (lf 917571) (lf 30238650327059) (lf 30238650327059)) (node (lf 9002857885867424645268) (lf 6420241643651337650206) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 123159329734856) (lf 129752774836256) (lf 123159329734856) (lf 123159329734856)) (node (lf 7986913385) (lf 140750642249760) (lf 7986913385) (lf 7986913385))) (node (node (lf 8191210140077751713934) (lf 963877534721294388) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1564851) (lf 8264925065921484406828) (lf 1564851) (lf 1564851)) (node (lf 15101305037) (lf 1044942876092203076) (lf 15101305037) (lf 15101305037)) (node (lf 3195157) (lf 9076897053841562697766) (lf 3195157) (lf 3195157)))) (node (node (node (lf 9463472261) (lf 3359055) (lf 1153055660595642472) (lf 9463472261)) (node (lf 128105521160329) (lf 95669054717996) (lf 128105521160329) (lf 128105521160329)) (node (lf 1026932878649893058) (lf 1135019264605585484) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 16040911015) (lf 7305658325498614562824) (lf 16040911015) (lf 16040911015))) (node (node (lf 95118293049477) (lf 3359103) (lf 95118293049477) (lf 95118293049477)) (node (lf 11678351528) (lf 138553498501216) (lf 11678351528) (lf 11678351528)) (node (lf 59928820162573) (lf 1130531059349127182) (lf 59928820162573) (lf 59928820162573)) (node (lf 62129856946257) (lf 1153052356020912142) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 118208171532435) (lf 963877533110681628) (lf 118208171532435) (lf 118208171532435)) (node (lf 101717107859607) (lf 7084360459103108497438) (lf 101717107859607) (lf 101717107859607)) (node (lf 65426780905495) (lf 882795697320525860) (lf 65426780905495) (lf 65426780905495)) (node (lf 1711436585662906428) (lf 1108016358136594464) (lf 1711436585662906428) (lf 1711436585662906428))) (node (node (lf 29140078370853) (lf 963880284506996808) (lf 29140078370853) (lf 29140078370853)) (node (lf 4094074909) (lf 8265042159511796252716) (lf 4094074909) (lf 4094074909)) (node (lf 15101321425) (lf 1130534361642156102) (lf 15101321425) (lf 15101321425)) (node (lf 3244321) (lf 8781713129760258621496) (lf 3244321) (lf 3244321)))) (node (node (node (lf 2617368583) (lf 3391835) (lf 2617368583) (lf 2617368583)) (node (lf 59927477723173) (lf 11677630510) (lf 59927477723173) (lf 59927477723173)) (node (lf 40136939708425) (lf 747682759421771784) (lf 40136939708425) (lf 40136939708425)) (node (lf 1049465172316979368) (lf 7674737322161552801800) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 96217938911367) (lf 11544059948) (lf 96217938911367) (lf 96217938911367)) (node (lf 31339638579237) (lf 9297933718055750565916) (lf 31339638579237) (lf 31339638579237)) (node (lf 8707854109071898132676) (lf 1062934734143586324) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 8389566579) (lf 7674674279463350894614) (lf 8389566579) (lf 8389566579))) (node (node (lf 101165137297544) (lf 107212987596830) (lf 101165137297544) (lf 101165137297544)) (node (lf 35737953558569) (lf 6420241649148895789096) (lf 35737953558569) (lf 35737953558569)) (node (lf 15034138824) (lf 1130511269750145062) (lf 15034138824) (lf 15034138824)) (node (lf 210014640652350) (lf 7674728330355460833316) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 30239724216359) (lf 13087146068) (lf 30239724216359) (lf 30239724216359)) (node (lf 4362592311) (lf 864786793483468846) (lf 4362592311) (lf 4362592311)) (node (lf 1876163) (lf 1071984265065775208) (lf 1876163) (lf 1876163)) (node (lf 3457325) (lf 9002947964452679057476) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1122313) (lf 3342691) (lf 1122313) (lf 1122313)) (node (lf 12684992653) (lf 112162400469046) (lf 12684992653) (lf 12684992653)) (node (lf 114912455614601) (lf 1098963530357309448) (lf 114912455614601) (lf 114912455614601)) (node (lf 68727060930637) (lf 1153051256106614792) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 1220629) (lf 13422362691) (lf 1220629) (lf 1220629)) (node (lf 99517816152213) (lf 864776897878818844) (lf 99517816152213) (lf 99517816152213)) (node (lf 1504262754050555918) (lf 1130538756467507222) (lf 1504262754050555918) (lf 1504262754050555918)) (node (lf 2023543) (lf 140748494503968) (lf 2023543) (lf 2023543))) (node (node (lf 85837127663780156267462668) (lf 92364614205475) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 12953526441) (lf 7896026211044618059816) (lf 12953526441) (lf 12953526441)) (node (lf 2056403) (lf 1130512370469748792) (lf 2056403) (lf 2056403)) (node (lf 3416479) (lf 1153056755543883812) (lf 3416479) (lf 3416479))) (node (node (lf 8486322021408760414342) (lf 105563585773596) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1581121) (lf 864790090139303988) (lf 1581121) (lf 1581121)) (node (lf 7047258149) (lf 1108016360619688046) (lf 7047258149) (lf 7047258149)) (node (lf 3522871) (lf 9002947965552190685254) (lf 3522871) (lf 3522871)))))) (node (node (node (node (node (lf 286739) (lf 3473723) (lf 9076843028238220197958) (lf 286739)) (node (lf 57727112241189) (lf 123155772080156) (lf 57727112241189) (lf 57727112241189)) (node (lf 1441187619047702560) (lf 918833285667848244) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 6778560549) (lf 140753864188020) (lf 6778560549) (lf 6778560549))) (node (node (lf 1188989886728839174) (lf 3342697) (lf 1188989886728839174) (lf 1188989886728839174)) (node (lf 8707709974640019669132) (lf 138550679928886) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 128107132035269) (lf 140754333794312) (lf 128107132035269) (lf 128107132035269)) (node (lf 110016382146554406048989228) (lf 9076464693983683182604) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 10182836931262867980292) (lf 1335380) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 101716973625493) (lf 963856087936303132) (lf 101716973625493) (lf 101716973625493)) (node (lf 7583965257) (lf 137999849668640) (lf 7583965257) (lf 7583965257)) (node (lf 974903) (lf 891813885987192864) (lf 974903) (lf 974903))) (node (node (lf 8117414155484147122316) (lf 878301994438541356) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 499739) (lf 7896107275837910876200) (lf 499739) (lf 499739)) (node (lf 1810525) (lf 1062950677531951160) (lf 1810525) (lf 1810525)) (node (lf 3383707) (lf 1153022670817132582) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1089541) (lf 3211591) (lf 9076861048134287851600) (lf 1089541)) (node (lf 128105521160359) (lf 94569274638376) (lf 128105521160359) (lf 128105521160359)) (node (lf 1630403) (lf 1135012667535818816) (lf 1630403) (lf 1630403)) (node (lf 7449927751) (lf 936823494652723208) (lf 7449927751) (lf 7449927751))) (node (node (lf 1155085) (lf 3506553) (lf 1155085) (lf 1155085)) (node (lf 11745419407) (lf 123158993305676) (lf 11745419407) (lf 11745419407)) (node (lf 13758980235) (lf 1130533258238197772) (lf 13758980235) (lf 13758980235)) (node (lf 7584210991) (lf 140747018076174) (lf 7584210991) (lf 7584210991))) (node (node (lf 10256777044238822162438) (lf 16913031292) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 31339772698647) (lf 8264916051025648255006) (lf 31339772698647) (lf 31339772698647)) (node (lf 64327135158293) (lf 138005084799008) (lf 64327135158293) (lf 64327135158293)) (node (lf 1693418338862825528) (lf 1107994367903711264) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 1297071879269629980) (lf 107214598209590) (lf 1297071879269629980) (lf 1297071879269629980)) (node (lf 1466523) (lf 810742498443296812) (lf 1466523) (lf 1466523)) (node (lf 16980353181) (lf 1130537660042870852) (lf 16980353181) (lf 16980353181)) (node (lf 3277079) (lf 7674737348549831868472) (lf 3277079) (lf 3277079)))) (node (node (node (lf 11074117765) (lf 3375445) (lf 1153056760375722092) (lf 11074117765)) (node (lf 11745468587) (lf 112161729380396) (lf 11745468587) (lf 11745468587)) (node (lf 1630279) (lf 138005084799003) (lf 1630279) (lf 1630279)) (node (lf 1908841) (lf 7674674271766769500168) (lf 1908841) (lf 1908841))) (node (node (lf 918828891447050372) (lf 3506559) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 3691421747) (lf 7526983236581629083676) (lf 3691421747) (lf 3691421747)) (node (lf 114912724082885) (lf 1130537656418992142) (lf 114912724082885) (lf 114912724082885)) (node (lf 1657386792662138960) (lf 9076680871163843870740) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 118209782145159) (lf 1135014318951071772) (lf 118209782145159) (lf 118209782145159)) (node (lf 135801968320663) (lf 7527136360068471586846) (lf 135801968320663) (lf 135801968320663)) (node (lf 14430134423) (lf 1044925283906158628) (lf 14430134423) (lf 14430134423)) (node (lf 141304224719037) (lf 6789149506826970382372) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 88255274414891845003001860) (lf 112155823800387) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12953559221) (lf 1135001672419541036) (lf 12953559221) (lf 12953559221)) (node (lf 141302345474257) (lf 140754334302278) (lf 141302345474257) (lf 141302345474257)) (node (lf 3260709) (lf 9076897063737167347768) (lf 3260709) (lf 3260709)))) (node (node (node (lf 9597689991) (lf 3318163) (lf 9597689991) (lf 9597689991)) (node (lf 11068532865973856059404) (lf 100067638165556) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 44535120437257) (lf 1130511267736879112) (lf 44535120437257) (lf 44535120437257)) (node (lf 13355938164705535279146) (lf 8707800026287440527368) (lf 13355938164705535279146) (lf 13355938164705535279146))) (node (node (lf 95668115988614) (lf 13087653934) (lf 95668115988614) (lf 95668115988614)) (node (lf 31339638464533) (lf 7895990175650529263644) (lf 31339638464533) (lf 31339638464533)) (node (lf 8707854109071898083468) (lf 140754333892628) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 8389566517) (lf 8781695096670051434518) (lf 8389566517) (lf 8389566517))) (node (node (lf 1302683) (lf 89620801781790) (lf 1302683) (lf 1302683)) (node (lf 3825639465) (lf 6715398561528040243240) (lf 3825639465) (lf 3825639465)) (node (lf 1558296054108602394) (lf 1062940781927301158) (lf 1558296054108602394) (lf 1558296054108602394)) (node (lf 141304157438144) (lf 8707800041680603316260) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 100617059377319) (lf 1135024762163740739) (lf 100617059377319) (lf 100617059377319)) (node (lf 4228309023) (lf 918829987132964910) (lf 4228309023) (lf 4228309023)) (node (lf 1892515) (lf 1130538761970434152) (lf 1892515) (lf 1892515)) (node (lf 3522863) (lf 9076843027138708570180) (lf 3522863) (lf 3522863))))) (node (node (node (node (lf 1204357) (lf 3375425) (lf 9076870049835984470086) (lf 1204357)) (node (lf 31338833158153) (lf 94568603549726) (lf 31338833158153) (lf 31338833158153)) (node (lf 141300197744825) (lf 7379562420672666271798) (lf 141300197744825) (lf 141300197744825)) (node (lf 15638241445) (lf 8707493781512778776584) (lf 15638241445) (lf 15638241445))) (node (node (lf 13490004101) (lf 3285391) (lf 13490004101) (lf 13490004101)) (node (lf 34637770711055) (lf 117660629778496) (lf 34637770711055) (lf 34637770711055)) (node (lf 128106595131529) (lf 137998104789004) (lf 128106595131529) (lf 128106595131529)) (node (lf 139104127590573) (lf 8560226075896518934540) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 99516339626131) (lf 14362001475) (lf 99516339626131) (lf 99516339626131)) (node (lf 134702859460773) (lf 6715371534432717832222) (lf 134702859460773) (lf 134702859460773)) (node (lf 62128917192777) (lf 138001863180320) (lf 62128917192777) (lf 62128917192777)) (node (lf 7986667575) (lf 1107986671322202144) (lf 7986667575) (lf 7986667575))) (node (node (lf 10551816850933027127310) (lf 1135014320024813612) (lf 10551816850933027127310) (lf 10551816850933027127310)) (node (lf 417835) (lf 918826690477129768) (lf 417835) (lf 417835)) (node (lf 6510321693) (lf 1130537659237564472) (lf 6510321693) (lf 6510321693)) (node (lf 3260681) (lf 8560226090190170095654) (lf 3260681) (lf 3260681)))) (node (node (node (lf 4630585349) (lf 3375433) (lf 9076897076931306881104) (lf 4630585349)) (node (lf 15637749925) (lf 105564391079976) (lf 15637749925) (lf 15637749925)) (node (lf 46734412161093) (lf 963880277192114248) (lf 46734412161093) (lf 46734412161093)) (node (lf 6912794663) (lf 6789140484234552836104) (lf 6912794663) (lf 6912794663))) (node (node (lf 42334217805837) (lf 3375485) (lf 42334217805837) (lf 42334217805837)) (node (lf 131403384938639) (lf 15033172052) (lf 131403384938639) (lf 131403384938639)) (node (lf 59928820162635) (lf 137998239006734) (lf 59928820162635) (lf 59928820162635)) (node (lf 16040935654) (lf 1153030365788028942) (lf 16040935654) (lf 16040935654))) (node (node (lf 14429642899) (lf 878301993364799516) (lf 14429642899) (lf 14429642899)) (node (lf 65424633159703) (lf 7084333437505344225310) (lf 65424633159703) (lf 65424633159703)) (node (lf 12544200348022960848916) (lf 17180131355) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 206715971502136) (lf 1071971067906097184) (lf 206715971502136) (lf 206715971502136))) (node (node (lf 352291) (lf 105558753960000) (lf 352291) (lf 352291)) (node (lf 2056347) (lf 819749697698054188) (lf 2056347) (lf 2056347)) (node (lf 123160269340830) (lf 936857584546742342) (lf 123160269340830) (lf 123160269340830)) (node (lf 3490077) (lf 8781587028970692018232) (lf 3490077) (lf 3490077)))) (node (node (node (lf 13221798021) (lf 3539285) (lf 1153056760912593012) (lf 13221798021)) (node (lf 15772016811) (lf 11543642156) (lf 15772016811) (lf 15772016811)) (node (lf 963880284776317062) (lf 1130481580922486792) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 7584161865) (lf 1153022668803866632) (lf 7584161865) (lf 7584161865))) (node (node (lf 1171471) (lf 10469531676) (lf 1171471) (lf 1171471)) (node (lf 12282405043) (lf 756690504942682140) (lf 12282405043) (lf 12282405043)) (node (lf 121510062301381) (lf 828747553519894548) (lf 121510062301381) (lf 121510062301381)) (node (lf 13651122103080490516530) (lf 1153052356423565332) (lf 13651122103080490516530) (lf 13651122103080490516530))) (node (node (lf 12416376969) (lf 819741998096760862) (lf 12416376969) (lf 12416376969)) (node (lf 9076626847213796245654) (lf 918821191039942686) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14430036119) (lf 1071946881670430756) (lf 14430036119) (lf 14430036119)) (node (lf 9445872513900345000124) (lf 7674674287159932289060) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 99517413499013) (lf 1135019269370642508) (lf 99517413499013) (lf 99517413499013)) (node (lf 12685058221) (lf 819750795330633774) (lf 12685058221) (lf 12685058221)) (node (lf 827459) (lf 1130533262801600592) (lf 827459) (lf 827459)) (node (lf 3211559) (lf 8707755023276515573828) (lf 3211559) (lf 3211559)))) (node (node (node (lf 10134610055) (lf 3473761) (lf 10134610055) (lf 10134610055)) (node (lf 11611234445) (lf 12080283700) (lf 11611234445) (lf 11611234445)) (node (lf 12101532526851584983048) (lf 1130517864806744072) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 16040943787) (lf 1153035862943596552) (lf 16040943787) (lf 16040943787))) (node (node (lf 3422724115) (lf 12215148598) (lf 3422724115) (lf 3422724115)) (node (lf 64324987297813) (lf 7084369465202851627036) (lf 64324987297813) (lf 64324987297813)) (node (lf 7449747471) (lf 1130504671606538262) (lf 7449747471) (lf 7449747471)) (node (lf 139104664576181) (lf 9076897045045469675542) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 18143888187405) (lf 819747502097350696) (lf 18143888187405) (lf 18143888187405)) (node (lf 101717107974313) (lf 6715425583125804515368) (lf 101717107974313) (lf 101717107974313)) (node (lf 2056413) (lf 1130537658029604902) (lf 2056413) (lf 2056413)) (node (lf 3187075) (lf 1153035864822644772) (lf 3187075) (lf 3187075))) (node (node (lf 127004935774343) (lf 138551552344176) (lf 127004935774343) (lf 127004935774343)) (node (lf 516127) (lf 1135002771931168814) (lf 516127) (lf 516127)) (node (lf 1990851) (lf 1099008061853302892) (lf 1990851) (lf 1990851)) (node (lf 3424565) (lf 1153051260133146692) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 1204359) (lf 3547567) (lf 1153056757825585222) (lf 1204359)) (node (lf 11342766245) (lf 105563719991326) (lf 11342766245) (lf 11342766245)) (node (lf 17248559289) (lf 7527172402059630149686) (lf 17248559289) (lf 17248559289)) (node (lf 16443547845) (lf 7674521149379438624776) (lf 16443547845) (lf 16443547845))) (node (node (lf 1138699) (lf 3482023) (lf 1138699) (lf 1138699)) (node (lf 11142328842320922066958) (lf 112163608428616) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 15638012041) (lf 882790748511567884) (lf 15638012041) (lf 15638012041)) (node (lf 1067481769849749676) (lf 9003056020057410568204) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 99516339626117) (lf 15033172035) (lf 99516339626117) (lf 99516339626117)) (node (lf 9002857885867424759956) (lf 756691604454309918) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14027423944) (lf 138002668584992) (lf 14027423944) (lf 14027423944)) (node (lf 1112522164304265398) (lf 1044942872669356064) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 999886538786652302) (lf 900827139937992756) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1548459) (lf 1134999473396285480) (lf 1548459) (lf 1548459)) (node (lf 8389369933) (lf 1130512371275055172) (lf 8389369933) (lf 8389369933)) (node (lf 3244301) (lf 8707908129171172032550) (lf 3244301) (lf 3244301)))) (node (node (node (lf 2483200005) (lf 3391821) (lf 1153051262549065832) (lf 2483200005)) (node (lf 12416524425) (lf 117659019165736) (lf 12416524425) (lf 12416524425)) (node (lf 97926681115943859833552900) (lf 9298167929425630068808) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15638257831) (lf 8781388844198808289288) (lf 15638257831) (lf 15638257831))) (node (node (lf 9887797121271134789636) (lf 3473789) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 12953444521) (lf 14362214486) (lf 12953444521) (lf 12953444521)) (node (lf 59928820162629) (lf 1130512367651176462) (lf 59928820162629) (lf 59928820162629)) (node (lf 16040902830) (lf 9003056021156922195982) (lf 16040902830) (lf 16040902830))) (node (node (lf 12282159239) (lf 918841536836894748) (lf 12282159239) (lf 12282159239)) (node (lf 93696104730988573316399126) (lf 783713204097630238) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1761367) (lf 1130494776941264932) (lf 1761367) (lf 1761367)) (node (lf 2072701) (lf 1108013059601661984) (lf 2072701) (lf 2072701))) (node (node (lf 1400995) (lf 918844280247222307) (lf 1400995) (lf 1400995)) (node (lf 4362575901) (lf 8265006130714777223212) (lf 4362575901) (lf 4362575901)) (node (lf 193520556802080) (lf 1062958374113345606) (lf 193520556802080) (lf 193520556802080)) (node (lf 3440927) (lf 8781695115361749106744) (lf 3440927) (lf 3440927)))) (node (node (node (lf 2617319431) (lf 3473751) (lf 2617319431) (lf 2617319431)) (node (lf 59926403964965) (lf 105564793733166) (lf 59926403964965) (lf 59926403964965)) (node (lf 1646665) (lf 85221278220296) (lf 1646665) (lf 1646665)) (node (lf 128108474212521) (lf 9002893888271801679880) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 3154370575) (lf 13087522846) (lf 3154370575) (lf 3154370575)) (node (lf 16308953267) (lf 774704903452196892) (lf 16308953267) (lf 16308953267)) (node (lf 130306155323533) (lf 1130517865612050452) (lf 130306155323533) (lf 130306155323533)) (node (lf 16577880275) (lf 1107967979624333334) (lf 16577880275) (lf 16577880275))) (node (node (lf 1220745) (lf 900827138461597726) (lf 1220745) (lf 1220745)) (node (lf 35737953558581) (lf 1134993975838146590) (lf 35737953558581) (lf 35737953558581)) (node (lf 1843415) (lf 140754334023716) (lf 1843415) (lf 1843415)) (node (lf 210014640652350) (lf 9002839860469435924516) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 8412526037914533249156) (lf 123151745450051) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 16980091053) (lf 864786791604420654) (lf 16980091053) (lf 16980091053)) (node (lf 1892581) (lf 140754334384208) (lf 1892581) (lf 1892581)) (node (lf 3375405) (lf 8560226106682844512324) (lf 3375405) (lf 3375405)))) (node (node (node (lf 13355901063) (lf 3162467) (lf 13355901063) (lf 13355901063)) (node (lf 12684992677) (lf 138550545711156) (lf 12684992677) (lf 12684992677)) (node (lf 110514274869385) (lf 1130533257969762312) (lf 110514274869385) (lf 110514274869385)) (node (lf 62129722712141) (lf 1153049057083326472) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 12013707411) (lf 13087801408) (lf 12013707411) (lf 12013707411)) (node (lf 93091568025196665124454420) (lf 7527136358968959959068) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 7449665551) (lf 1130531059885998102) (lf 7449665551) (lf 7449665551)) (node (lf 138554908754100) (lf 936838887815544864) (lf 138554908754100) (lf 138554908754100))) (node (node (lf 33537050976269) (lf 900827139132686376) (lf 33537050976269) (lf 33537050976269)) (node (lf 12416639145) (lf 7379517376979811090472) (lf 12416639145) (lf 12416639145)) (node (lf 2056415) (lf 882806692436803640) (lf 2056415) (lf 2056415)) (node (lf 3318163) (lf 9076861023945032040484) (lf 3318163) (lf 3318163))) (node (node (lf 6715398561535624495238) (lf 95667980976156) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 12819292335) (lf 819754095744565300) (lf 12819292335) (lf 12819292335)) (node (lf 7315726437) (lf 1130538762238869612) (lf 7315726437) (lf 7315726437)) (node (lf 3408183) (lf 8560226107782356140102) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 1335435) (lf 3260741) (lf 9076843033735778336848) (lf 1335435)) (node (lf 12416524455) (lf 117658348077086) (lf 12416524455) (lf 12416524455)) (node (lf 581699) (lf 963870383332311094) (lf 581699) (lf 581699)) (node (lf 7449944167) (lf 747672307484590088) (lf 7449944167) (lf 7449944167))) (node (node (lf 13624254603) (lf 3375481) (lf 13624254603) (lf 13624254603)) (node (lf 11745452199) (lf 13422690376) (lf 11745452199) (lf 11745452199)) (node (lf 7181279307) (lf 1130517865075179532) (lf 7181279307) (lf 7181279307)) (node (lf 1957999) (lf 675618011578810382) (lf 1957999) (lf 1957999))) (node (node (lf 47832446984211) (lf 1597552) (lf 47832446984211) (lf 47832446984211)) (node (lf 1499191) (lf 6715389548831227346974) (lf 1499191) (lf 1499191)) (node (lf 5839167571) (lf 138004547862560) (lf 5839167571) (lf 5839167571)) (node (lf 7986913337) (lf 936857579513495584) (lf 7986913337) (lf 7986913337))) (node (node (lf 35736342749213) (lf 1008905279020490804) (lf 35736342749213) (lf 35736342749213)) (node (lf 1564843) (lf 7084360466799689891884) (lf 1564843) (lf 1564843)) (node (lf 16980386013) (lf 1130531062973005892) (lf 16980386013) (lf 16980386013)) (node (lf 3277077) (lf 1153055656166457382) (lf 3277077) (lf 3277077)))) (node (node (node (lf 10000343173) (lf 3457359) (lf 1153056760107286632) (lf 10000343173)) (node (lf 8560118005452542083208) (lf 98967589650476) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 918844288368394372) (lf 1008918474234003532) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 16577781959) (lf 7674593206973476683784) (lf 16577781959) (lf 16577781959))) (node (node (lf 112710479093893) (lf 3383707) (lf 112710479093893) (lf 112710479093893)) (node (lf 12886327468) (lf 16912449648) (lf 12886327468) (lf 12886327468)) (node (lf 59928551661581) (lf 1062934733740933134) (lf 59928551661581) (lf 59928551661581)) (node (lf 62129856913489) (lf 1153056754067488782) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 118209782145171) (lf 1008913529384468508) (lf 118209782145171) (lf 118209782145171)) (node (lf 135802102669479) (lf 9297969747952281223198) (lf 135802102669479) (lf 135802102669479)) (node (lf 1540295949585891398) (lf 891802896575283236) (lf 1540295949585891398) (lf 1540295949585891398)) (node (lf 1711436585126035516) (lf 140753461166112) (lf 1711436585126035516) (lf 1711436585126035516))) (node (node (lf 29139809902597) (lf 109958679560227) (lf 29139809902597) (lf 29139809902597)) (node (lf 8389107765) (lf 918828887621337132) (lf 8389107765) (lf 8389107765)) (node (lf 17248821471) (lf 1098987171132375110) (lf 17248821471) (lf 17248821471)) (node (lf 3277089) (lf 9003074058645175894072) (lf 3277089) (lf 3277089)))) (node (node (node (lf 4764852231) (lf 3440987) (lf 4764852231) (lf 4764852231)) (node (lf 59926403915789) (lf 117659421818926) (lf 59926403915789) (lf 59926403915789)) (node (lf 57729796874311) (lf 1130494775062216712) (lf 57729796874311) (lf 57729796874311)) (node (lf 1049465172316979368) (lf 9002902895471056437256) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 783713206178758790) (lf 11543273516) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 64325255864371) (lf 6715398554930970476572) (lf 64325255864371) (lf 64325255864371)) (node (lf 8117504253868195217548) (lf 1130533258775068692) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7852679253) (lf 7674728322658879438870) (lf 7852679253) (lf 7852679253))) (node (node (lf 1269787) (lf 963859941058854942) (lf 1269787) (lf 1269787)) (node (lf 4362543159) (lf 7379472340983537303592) (lf 4362543159) (lf 4362543159)) (node (lf 761939) (lf 1130512369261789222) (lf 761939) (lf 761939)) (node (lf 141304224555201) (lf 1153029267752779812) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 88858040197222780681601030) (lf 138546787287107) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 4362592303) (lf 9298023799943902789678) (lf 4362592303) (lf 4362592303)) (node (lf 1876131) (lf 1130534363923857512) (lf 1876131) (lf 1876131)) (node (lf 3359023) (lf 9076734940747651481668) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1188972292462395396) (lf 3178857) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 15906349229) (lf 12214501430) (lf 15906349229) (lf 15906349229)) (node (lf 15638012103) (lf 1130537656016338952) (lf 15638012103) (lf 15638012103)) (node (lf 68727060930605) (lf 1153052355618258952) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 29139004465171) (lf 13423370312) (lf 29139004465171) (lf 29139004465171)) (node (lf 134702322573477) (lf 9298023790048298139676) (lf 134702322573477) (lf 134702322573477)) (node (lf 1712209) (lf 140754333909014) (lf 1712209) (lf 1712209)) (node (lf 974963) (lf 828753594659684384) (lf 974963) (lf 974963))) (node (node (lf 846763051944411276) (lf 107213658685480) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 864792845495992488) (lf 819747498674798632) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 1728667) (lf 936849887965347896) (lf 1728667) (lf 1728667)) (node (lf 3449251) (lf 7674674288259443916838) (lf 3449251) (lf 3449251))) (node (node (lf 8486322024707295297670) (lf 109961632350236) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 35738356228129) (lf 9298023803242437673012) (lf 35738356228129) (lf 35738356228129)) (node (lf 7315693637) (lf 1130538762373087342) (lf 7315693637) (lf 7315693637)) (node (lf 3277113) (lf 9076734941847163109446) (lf 3277113) (lf 3277113)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3506491) (lf 1153049061244076102) (lf 77978150488493595035746308)) (node (lf 31338833174537) (lf 10469900316) (lf 31338833174537) (lf 31338833174537)) (node (lf 1441187619047669792) (lf 1008905279020630068) (lf 1441187619047669792) (lf 1441187619047669792)) (node (lf 15906709733) (lf 140754334679156) (lf 15906709733) (lf 15906709733))) (node (node (lf 1188989886728839172) (lf 3359083) (lf 1188989886728839172) (lf 1188989886728839172)) (node (lf 1433647) (lf 109964048269376) (lf 1433647) (lf 1433647)) (node (lf 114912455598217) (lf 1130481581190922252) (lf 114912455598217) (lf 114912455598217)) (node (lf 139104127639757) (lf 1044912086343483404) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 10182981059645083369476) (lf 688195) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 134702591025317) (lf 1134992876326518812) (lf 134702591025317) (lf 134702591025317)) (node (lf 7584096337) (lf 101165472088096) (lf 7584096337) (lf 7584096337)) (node (lf 7986667575) (lf 936849882931986464) (lf 7986667575) (lf 7986667575))) (node (node (lf 1302559) (lf 900827139401121836) (lf 1302559) (lf 1302559)) (node (lf 516147) (lf 900812291967615016) (lf 516147) (lf 516147)) (node (lf 6510321749) (lf 1130533261190987832) (lf 6510321749) (lf 6510321749)) (node (lf 3178761) (lf 7674728331454972461094) (lf 3178761) (lf 3178761)))) (node (node (node (lf 872488965) (lf 3260743) (lf 1153051260938453072) (lf 872488965)) (node (lf 128104447402121) (lf 95668786282536) (lf 128104447402121) (lf 128104447402121)) (node (lf 1663171) (lf 1135012667536048192) (lf 1663171) (lf 1663171)) (node (lf 7449927719) (lf 1044909887320227848) (lf 7449927719) (lf 7449927719))) (node (node (lf 24740957888523) (lf 3539321) (lf 24740957888523) (lf 24740957888523)) (node (lf 16040452263) (lf 13691125836) (lf 16040452263) (lf 16040452263)) (node (lf 1053954476615417994) (lf 1130534357749841932) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 909419) (lf 7674584203072756809742) (lf 909419) (lf 909419))) (node (node (lf 10256777044239291965446) (lf 711654507528044572) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 65424767508519) (lf 774706004842872862) (lf 65424767508519) (lf 65424767508519)) (node (lf 64327672045589) (lf 135247849324571) (lf 64327672045589) (lf 64327672045589)) (node (lf 206716105818168) (lf 140750776483872) (lf 206716105818168) (lf 206716105818168))) (node (node (lf 1297089473536073756) (lf 963870386754863158) (lf 1297089473536073756) (lf 1297089473536073756)) (node (lf 2056371) (lf 9297969755648862617644) (lf 2056371) (lf 2056371)) (node (lf 15101321431) (lf 1130538759554515012) (lf 15101321431) (lf 15101321431)) (node (lf 3375389) (lf 1153030368606601272) (lf 3375389) (lf 3375389)))) (node (node (node (lf 13221601413) (lf 3391829) (lf 9076897093423981297774) (lf 13221601413)) (node (lf 11611234443) (lf 11543412780) (lf 11611234443) (lf 11611234443)) (node (lf 5839069255) (lf 698134917183275016) (lf 5839069255) (lf 5839069255)) (node (lf 7584161895) (lf 8560117987306438590472) (lf 7584161895) (lf 7584161895))) (node (node (lf 918828892453707914) (lf 3539327) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 3557187603) (lf 711654508668895260) (lf 3557187603) (lf 3557187603)) (node (lf 130306155323595) (lf 1130538755930636302) (lf 130306155323595) (lf 130306155323595)) (node (lf 1657386792527921232) (lf 9003056024455457079316) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 7896026205551422750854) (lf 878297595452440606) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 7010591510958326464662) (lf 864777995511398430) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14967038151) (lf 1130531060825522212) (lf 14967038151) (lf 14967038151)) (node (lf 141304224653501) (lf 7674593222366639472676) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 99517413531813) (lf 112163272949836) (lf 99517413531813) (lf 99517413531813)) (node (lf 12953559213) (lf 1008900882047959084) (lf 12953559213) (lf 12953559213)) (node (lf 17248821457) (lf 1044949473161969744) (lf 17248821457) (lf 17248821457)) (node (lf 3309861) (lf 1153055657374416952) (lf 3309861) (lf 3309861)))) (node (node (node (lf 10134560903) (lf 3375457) (lf 10134560903) (lf 10134560903)) (node (lf 90673421238057828838834188) (lf 105565196386356) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 57729259970569) (lf 891797947497889800) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040960235) (lf 8781587002582412951560) (lf 16040960235) (lf 16040960235))) (node (node (lf 783713206178758790) (lf 12080930868) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 64325255864357) (lf 783712104586002460) (lf 64325255864357) (lf 64325255864357)) (node (lf 5436432455) (lf 137998775877654) (lf 5436432455) (lf 5436432455)) (node (lf 7852433461) (lf 9076861016248450646038) (lf 7852433461) (lf 7852433461))) (node (node (lf 1269907) (lf 1134996726899245086) (lf 1269907) (lf 1269907)) (node (lf 4362543145) (lf 7379481348182792060968) (lf 4362543145) (lf 4362543145)) (node (lf 1827037) (lf 1130533259983028262) (lf 1827037) (lf 1827037)) (node (lf 17248813248) (lf 8781587017975575740452) (lf 17248813248) (lf 17248813248))) (node (node (lf 127005338443943) (lf 1135024766928781398) (lf 127005338443943) (lf 127005338443943)) (node (lf 516151) (lf 8265060175009817395246) (lf 516151) (lf 516151)) (node (lf 1990891) (lf 140754334580840) (lf 1990891) (lf 1990891)) (node (lf 3195187) (lf 1153049061109858372) (lf 3195187) (lf 3195187))))) (node (node (node (node (lf 1335429) (lf 3408193) (lf 1153052359779008582) (lf 1335429)) (node (lf 57728185999397) (lf 95668115193886) (lf 57728185999397) (lf 57728185999397)) (node (lf 17248559295) (lf 7527136373262611120182) (lf 17248559295) (lf 17248559295)) (node (lf 16443613413) (lf 1152999579059339272) (lf 16443613413) (lf 16443613413))) (node (node (lf 110512261111941) (lf 3375473) (lf 110512261111941) (lf 110512261111941)) (node (lf 61026049777679) (lf 123158187999296) (lf 61026049777679) (lf 61026049777679)) (node (lf 15638077641) (lf 738675560435449868) (lf 15638077641) (lf 15638077641)) (node (lf 139104127393965) (lf 8781587004781436207116) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 10537312389) (lf 14362894422) (lf 10537312389) (lf 10537312389)) (node (lf 134702322458773) (lf 7084306415907579953182) (lf 134702322458773) (lf 134702322458773)) (node (lf 12396716473473078755400) (lf 108862053597216) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 135805928259798) (lf 140749836845088) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 10551816850382935736334) (lf 819750793317302307) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 11584834534455200006170) (lf 9298077839840896450600) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 6241820749) (lf 1130538758749208632) (lf 6241820749) (lf 6241820749)) (node (lf 3293449) (lf 8707800042780114944038) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1409392645) (lf 3408201) (lf 1153055658985029712) (lf 1409392645)) (node (lf 101716168319113) (lf 109962437656616) (lf 101716168319113) (lf 101716168319113)) (node (lf 46734143692805) (lf 109958679658568) (lf 46734143692805) (lf 46734143692805)) (node (lf 16040927463) (lf 7674584199774221926408) (lf 16040927463) (lf 16040927463))) (node (node (lf 9887652997285959254020) (lf 3391869) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 8781505959233624260750) (lf 917588) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 44535388921869) (lf 738675560569667598) (lf 44535388921869) (lf 44535388921869)) (node (lf 131407344877742) (lf 8707800029585975410702) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 10671546503) (lf 878307490923020316) (lf 10671546503) (lf 10671546503)) (node (lf 93694038668630720082395158) (lf 7527055295275178770462) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 12544308438262509879316) (lf 17181138976) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 2072827) (lf 1107999865461932064) (lf 2072827) (lf 2072827))) (node (node (lf 417827) (lf 107215269298240) (lf 417827) (lf 417827)) (node (lf 9224227824150015983770) (lf 9297978762848117375020) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1843297) (lf 1130517868967493702) (lf 1843297) (lf 1843297)) (node (lf 3522845) (lf 9002947957855609290808) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1105927) (lf 3359063) (lf 1105927) (lf 1105927)) (node (lf 8633859947400709554314) (lf 138550008840236) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1035937878814244998) (lf 698139315229851656) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7584161833) (lf 7674728314962298044424) (lf 7584161833) (lf 7584161833))) (node (node (lf 25840603750411) (lf 13087506460) (lf 25840603750411) (lf 25840603750411)) (node (lf 12148170899) (lf 6420241642551826022428) (lf 12148170899) (lf 12148170899)) (node (lf 130306155323589) (lf 1130504671472320532) (lf 130306155323589) (lf 130306155323589)) (node (lf 16577896691) (lf 1153055654958497812) (lf 16577896691) (lf 16577896691))) (node (node (lf 1237129) (lf 878301993499017246) (lf 1237129) (lf 1237129)) (node (lf 9076653869361651826838) (lf 9298077834343338311710) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 16577650839) (lf 1130534359360454692) (lf 16577650839) (lf 16577650839)) (node (lf 9445872513899808129212) (lf 8560118002699601379364) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 6641602578041397330052) (lf 117658683621460) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 12685058205) (lf 7896026214343152943150) (lf 12685058205) (lf 12685058205)) (node (lf 843843) (lf 1130534362313244752) (lf 843843) (lf 843843)) (node (lf 3260711) (lf 9002902928456405270596) (lf 3260711) (lf 3260711)))) (node (node (node (lf 11208351879) (lf 3490145) (lf 11208351879) (lf 11208351879)) (node (lf 15906218155) (lf 117659824472116) (lf 15906218155) (lf 15906218155)) (node (lf 114912455614661) (lf 1044920334828765192) (lf 114912455614661) (lf 114912455614661)) (node (lf 9224444023324234301610) (lf 8707908112678497615880) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 5570207763) (lf 13087719478) (lf 5570207763) (lf 5570207763)) (node (lf 93089501971846011145191444) (lf 7527091322972686172188) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 7449698375) (lf 1130511268676403222) (lf 7449698375) (lf 7449698375)) (node (lf 139104664461493) (lf 1153055655092715542) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 51129505521685) (lf 878301994170105896) (lf 51129505521685) (lf 51129505521685)) (node (lf 12416639157) (lf 7379508369780556333096) (lf 12416639157) (lf 12416639157)) (node (lf 1810587) (lf 1130538757541249062) (lf 1810587) (lf 1810587)) (node (lf 3195139) (lf 8707908128071660404772) (lf 3195139) (lf 3195139))) (node (node (lf 100617059360903) (lf 86871887822876) (lf 100617059360903) (lf 100617059360903)) (node (lf 12953575607) (lf 1008901981559586862) (lf 12953575607) (lf 12953575607)) (node (lf 1990819) (lf 1130537662727225452) (lf 1990819) (lf 1990819)) (node (lf 3473717) (lf 9076897070334237114436) (lf 3473717) (lf 3473717))))) (node (node (node (node (lf 1335431) (lf 3178821) (lf 8707908152260916215888) (lf 1335431)) (node (lf 101716168335525) (lf 109961766567966) (lf 101716168335525) (lf 101716168335525)) (node (lf 1153027620231151800) (lf 7896107283534492270646) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16443547813) (lf 8707538817509052563464) (lf 16443547813) (lf 16443547813))) (node (node (lf 1006739467) (lf 3359091) (lf 1006739467) (lf 1006739467)) (node (lf 11142328850567594852366) (lf 13422461000) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 8560226109437932765320) (lf 1130511268005314572) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1135037413930401964) (lf 9076861010750892507148) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 810733704834072708) (lf 15033983072) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 9002839869819446395028) (lf 8264898036627138740254) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 15034097868) (lf 127553751547936) (lf 15034097868) (lf 15034097868)) (node (lf 135805122822326) (lf 1098986069003108384) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 999903581552459926) (lf 107214463991860) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1548443) (lf 9298167911833444024360) (lf 1548443) (lf 1548443)) (node (lf 6241755165) (lf 936856485035114564) (lf 6241755165) (lf 6241755165)) (node (lf 3260685) (lf 9076861025044543668262) (lf 3260685) (lf 3260685)))) (node (node (node (lf 4630683653) (lf 3440973) (lf 1153052362060709992) (lf 4630683653)) (node (lf 15637881001) (lf 123156577386536) (lf 15637881001) (lf 15637881001)) (node (lf 125907840344261) (lf 1135017065582559304) (lf 125907840344261) (lf 125907840344261)) (node (lf 16577847527) (lf 1153011673687425032) (lf 16577847527) (lf 16577847527))) (node (node (lf 95118293049483) (lf 3506557) (lf 95118293049483) (lf 95118293049483)) (node (lf 12953428137) (lf 138552827412566) (lf 12953428137) (lf 12953428137)) (node (lf 44535388872717) (lf 1130517865209397262) (lf 44535388872717) (lf 44535388872717)) (node (lf 131407344877742) (lf 9076861011850404134926) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 14429642887) (lf 107212853379100) (lf 14429642887) (lf 14429642887)) (node (lf 101717107957927) (lf 9297942726354516951070) (lf 101717107957927) (lf 101717107957927)) (node (lf 65426781003847) (lf 828752501791981604) (lf 65426781003847) (lf 65426781003847)) (node (lf 1711436585663037532) (lf 1108015258624950304) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 1466531) (lf 918844288233209928) (lf 1466531) (lf 1466531)) (node (lf 8389140541) (lf 7527172396562072010796) (lf 8389140541) (lf 8389140541)) (node (lf 1585320401323032608) (lf 1130533262130511942) (lf 1585320401323032608) (lf 1585320401323032608)) (node (lf 3473695) (lf 9003056044246666379320) (lf 3473695) (lf 3473695)))) (node (node (node (lf 4764803079) (lf 3490135) (lf 4764803079) (lf 4764803079)) (node (lf 59926403964941) (lf 109962840309806) (lf 59926403964941) (lf 59926403964941)) (node (lf 44535120453701) (lf 137997836353544) (lf 44535120453701) (lf 44535120453701)) (node (lf 128108541542600) (lf 9076680864566774104072) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 9961448981879698046982) (lf 11275624488) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 8929043885775664726162) (lf 7895981168451274506268) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 121509793800333) (lf 1044920335634071572) (lf 121509793800333) (lf 121509793800333)) (node (lf 16577880243) (lf 7674584207470803320854) (lf 16577880243) (lf 16577880243))) (node (node (lf 1515669) (lf 918821190502998046) (lf 1515669) (lf 1515669)) (node (lf 31339772813353) (lf 1008893185466564638) (lf 31339772813353) (lf 31339772813353)) (node (lf 1761481) (lf 828753601303609382) (lf 1761481) (lf 1761481)) (node (lf 25636552766) (lf 9076626836764408348708) (lf 25636552766) (lf 25636552766))) (node (node (lf 8412526040113556504708) (lf 123158389325908) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 16980091037) (lf 7896071250339426730030) (lf 16980091037) (lf 16980091037)) (node (lf 1925349) (lf 1062977065811017832) (lf 1925349) (lf 1925349)) (node (lf 3391789) (lf 8707800059272789360708) (lf 3391789) (lf 3391789)))) (node (node (node (lf 13356032135) (lf 3195235) (lf 13356032135) (lf 13356032135)) (node (lf 11611185293) (lf 105565330604086) (lf 11611185293) (lf 11611185293)) (node (lf 14027399367) (lf 1071941932593037320) (lf 14027399367) (lf 14027399367)) (node (lf 68726792478765) (lf 9003074032256896827400) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 14161207443) (lf 13422362659) (lf 14161207443) (lf 14161207443)) (node (lf 93091568025198314593222676) (lf 864776895999770652) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1504262754050588742) (lf 1062934734277804054) (lf 1504262754050588742) (lf 1504262754050588742)) (node (lf 134706416615604) (lf 1044925280483049504) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 85837127663781805736280084) (lf 918826688060915747) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 12953526453) (lf 7527091329569755938856) (lf 12953526453) (lf 12953526453)) (node (lf 1826971) (lf 1130511270958104632) (lf 1826971) (lf 1826971)) (node (lf 3326211) (lf 9076897052742051069988) (lf 3326211) (lf 3326211))) (node (node (lf 8486322024707362447522) (lf 98966515908636) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 12819292319) (lf 9297978767246163886132) (lf 12819292319) (lf 12819292319)) (node (lf 7852597349) (lf 140754334613612) (lf 7852597349) (lf 7852597349)) (node (lf 3424567) (lf 8707800060372300988486) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1597579) (lf 3293509) (lf 1153049061915164752) (lf 1597579)) (node (lf 11342766217) (lf 123155906297886) (lf 11342766217) (lf 11342766217)) (node (lf 614467) (lf 918839882737614912) (lf 614467) (lf 614467)) (node (lf 7986815079) (lf 828737101985218568) (lf 7986815079) (lf 7986815079))) (node (node (lf 11476787339) (lf 3408249) (lf 11476787339) (lf 11476787339)) (node (lf 11745452175) (lf 138551887888456) (lf 11745452175) (lf 11745452175)) (node (lf 5167996939) (lf 1044920335097200652) (lf 5167996939) (lf 5167996939)) (node (lf 7584211047) (lf 7674521152677973508110) (lf 7584211047) (lf 7584211047))) (node (node (lf 47832447049751) (lf 16912449571) (lf 47832447049751) (lf 47832447049751)) (node (lf 31339772796967) (lf 7084324430306089467934) (lf 31339772796967) (lf 31339772796967)) (node (lf 14430134419) (lf 130852286480416) (lf 14430134419) (lf 14430134419)) (node (lf 7986815033) (lf 1044943972181000224) (lf 7986815033) (lf 7986815033))) (node (node (lf 53328528793629) (lf 1135014320561684532) (lf 53328528793629) (lf 53328528793629)) (node (lf 1564827) (lf 7379508371979579588652) (lf 1564827) (lf 1564827)) (node (lf 15101304989) (lf 1062957274601717828) (lf 15101304989) (lf 15101304989)) (node (lf 3293461) (lf 1153056755678101542) (lf 3293461) (lf 3293461)))) (node (node (node (lf 11074084997) (lf 3490127) (lf 9076870070726705397868) (lf 11074084997)) (node (lf 1400875) (lf 100067101294636) (lf 1400875) (lf 1400875)) (node (lf 8412634141899923931268) (lf 9298167931624653324364) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16577781927) (lf 8560036922513145774088) (lf 16577781927) (lf 16577781927))) (node (node (lf 112711552966797) (lf 3408255) (lf 112711552966797) (lf 112711552966797)) (node (lf 12886327464) (lf 6198817663272125448220) (lf 12886327464) (lf 12886327464)) (node (lf 100344827939109294114947140) (lf 1130533258372415502) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 62129722695761) (lf 1044916484389994516) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 100615985488007) (lf 89620667564060) (lf 100615985488007) (lf 100615985488007)) (node (lf 135802102669463) (lf 7084369466302363254814) (lf 135802102669463) (lf 135802102669463)) (node (lf 1540278906820018198) (lf 1130512369127571492) (lf 1540278906820018198) (lf 1540278906820018198)) (node (lf 14020088509751603462204) (lf 1108019656671526944) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 55528894308389) (lf 109964249923656) (lf 55528894308389) (lf 55528894308389)) (node (lf 4094009373) (lf 8265060173910305767468) (lf 4094009373) (lf 4094009373)) (node (lf 141302345490641) (lf 1130537660177088582) (lf 141302345490641) (lf 141302345490641)) (node (lf 3178789) (lf 9076861034940148318264) (lf 3178789) (lf 3178789)))) (node (node (node (lf 2617434119) (lf 3473755) (lf 2617434119) (lf 2617434119)) (node (lf 11068316684945203691532) (lf 123156980039726) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 44535120453641) (lf 828747552714588168) (lf 44535120453641) (lf 44535120453641)) (node (lf 128108541313192) (lf 9076689871766028861448) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 86871016292486) (lf 13087637548) (lf 86871016292486) (lf 86871016292486)) (node (lf 29140480991253) (lf 7084333436405832597532) (lf 29140480991253) (lf 29140480991253)) (node (lf 8707800064226900869260) (lf 1130534358286712852) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 68727329415221) (lf 7674737329858134196246) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 237595) (lf 963857187447791646) (lf 237595) (lf 237595)) (node (lf 3825655849) (lf 774711500521963560) (lf 3825655849) (lf 3825655849)) (node (lf 761931) (lf 1130517866820010022) (lf 761931) (lf 761931)) (node (lf 17249042656) (lf 7674737337554715590692) (lf 17249042656) (lf 17249042656))) (node (node (lf 88859811084653856798556166) (lf 138551552344148) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 4362592287) (lf 8265042160611307880494) (lf 4362592287) (lf 4362592287)) (node (lf 1925351) (lf 1099005862830047336) (lf 1925351) (lf 1925351)) (node (lf 3408175) (lf 1153035866970128452) (lf 3408175) (lf 3408175)))) (node (node (node (lf 1188989884648439812) (lf 3211625) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 15906218125) (lf 117659958689846) (lf 15906218125) (lf 15906218125)) (node (lf 13490512009) (lf 1107970729612066824) (lf 13490512009) (lf 13490512009)) (node (lf 62129722466349) (lf 9076897037348888281096) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 46731190509587) (lf 13691543628) (lf 46731190509587) (lf 46731190509587)) (node (lf 134702322573461) (lf 900805694897848348) (lf 134702322573461) (lf 134702322573461)) (node (lf 6510223437) (lf 90170355646496) (lf 6510223437) (lf 6510223437)) (node (lf 7986896983) (lf 1044926379994693664) (lf 7986896983) (lf 7986896983))) (node (node (lf 990878240020267148) (lf 92369916395560) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 516157) (lf 9297978760649094119464) (lf 516157) (lf 516157)) (node (lf 2056395) (lf 1130517868027969592) (lf 2056395) (lf 2056395)) (node (lf 3482023) (lf 8560118003799113007142) (lf 3482023) (lf 3482023))) (node (node (lf 1384489) (lf 112160655638556) (lf 1384489) (lf 1384489)) (node (lf 11806208975238779568160) (lf 900818887158333492) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 7315693605) (lf 140754334629998) (lf 7315693605) (lf 7315693605)) (node (lf 3359035) (lf 1153035867104346182) (lf 3359035) (lf 3359035)))))))
set_option maxRecDepth 524288 in
private def p36298 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x83c70d46f9836201140e746f587be455234dc6f90bb21bd234bc69b0bae1a5a8efc4910b91477645a87db912a1f6a8edc6e50dce30928ecc241052d475e30c81d6a3ab199c35751d3813203028e8c6cf0de5473e30a86f283fb0fdc1fc81fca39b0fd41a351cb8baa47262eb86aea3833ea47d686b91f551f5e8e087d6838706a4018825d0385471e04c80e0a38b026406e471781320312389c7130bc21c5a8e1c68f0ebd470645888bea37f18fc0fe51bd81c2091c04c8284a377231c404c38f102a20228dcc8c10fef228c3fb418382c6060a8dbc3f10d5d46d60b48163018546ce04c80dea36306d41238022881b10343b351af8c5e1ab28d6c32703c146ae14386b0a353005c2f851a7854e469631d86b0a347108c21f800b094d468631c86aca33f10740318448a33b0aac359519b859a0eba8ccc1b30c7617c28cbc1ab065a01f48cac1e10a8b1ad43c340f781ee15142905193a32629d43718a6ca3271b943738ab0a32302043e0c7c1231f22ac3c4518d8d6a21f23b6c76d22f9462e040882311521e1a45dc8bb117a21128c4c9f1033e282a8c3c46908ba31a28c2c6e319c1460e29588b31093228c42451818846122c0208440a2ff2a44503819d14411b562f887310daa160a8bec41d03561f2c41181e10e0e11228bdc4890cad45e63178658915f0f74200477b915e1dec43485b4914322cc393877d8efa22828bbc58b0e6d45d620d8430a2e71efc8b8c8a9104545be2b7858109b945b61938b74a2d706a40e1516982da27c28b3c3bd0e7145963178656a2bf1cc48af51618c1e1d048b08692a2c7106c2fc8463086145863b082b30d65457e3688582a2bb0b942fd80350389032e24d85890981031e063800b0195422e1fb908aa2ab45542da515b82c20fa406a818ca26f0f7489b51598e061d4a8abc3c10d021cf28aac40522a721bc4388810832f05940cb51518b0e16ca8a7c54121f61ed23a7c5a10e9d4536397874d0e9e1b3c30785f0845f06c401f8617060e08bc0ea514b809610f23b8c0070ee21dba8a4c5b7228f1d648a2d05f10cd450e305843aa24b06cc19d822503f51e7e2fd81c288a7109489240e5a222190421280e50286114a3bac7c7020a1dd43cf514188f2197a89fc54b08a144f60d98635044207e289dc2d5075d44e61668348a26f0edc202513584a20af23fec88d0ff944ae212912aa267108c0d8804d0045330e26785148f3722ac3cd4cc1998633042c151318c32013421f481f90ca207a897c8ab0f8144b63678714a257153423b844ca25311e4893c633223544962a6847708a11f262a587148ef31de43e440a382d2028a891c2a3053a0eba88fc4250899446e212844ea0ef109488f47b1a2361ec23dbc77f0f6d20f683b883ca243199c356511f8c82113a88ec1b303f91eb62cf87aca23722f443351198bce1bca88bc42508a5445687f85b6a22710943208452a1f3058c87c5111836619040fe479591361e5287bc16321ed20ee45e883aa21f041c40e879d911a1e72444c89b11111fc636786f08f071e0c3f8510d8e5e1d3a885c8ab1031442632081faa20f222444d881aa20b219c427c8bd109d440e3d488688eff1dfc41e510191621f5a87fd06910d143f642788bd1159215e4388856a1f71df442947f990ae21c43fc50ef82c643ba87cc5a321ef0f240c150f5903e21943e350558b4641523d5c7ed11461eaa877c5a521dd43ce40c88ab10fd43c60b2816901bd43be1eb8182a1db1b941de873aa1d7199c34950e9a0be1d5a873d0d10d85439631b86aca1c722ec45e87e8a1c318c432b50df8e0a3cea330c5d50e21197e32f85d50cc143761b281bb1de5436e2f085e70d5943662ea85d70d59435e3c088b6a1ab18dc38850d38d42432436290d1917622f444748938efe224a84ec3bf2139433e3ab90cda0be22b2865c8bf20d242b2864c6a10ea542b61dd90aca18f1a848408758a18b0ecc82d50c3836a06dc1d750bfa17e100a860c3b520b542fe82b8758a0b71a8482d50bd8f961db63b690bb8f0e020285cc4a50b0542de39783d50d1e1d4285ac64f0d8942ce1028ef8a1630194049800b01bd42be03680dea15b1664372873aa157425420147a991621ea2854d09508011fae45887eaa14f109c2148582a14b23f447c8022a147147429750a18a3a150284fc67d04c942762cc867d0e79426e1668245079a0eba84cc15f0b3205da84bc3630dca100439c9095a0d2203a849c3cf02220602848c0d5142d1e163c2884f0a81423e1628332a11b166439d508b82ca04c40cb5089846e0afa843c6090cad421630a8440a1071efc35ac8a90f951ace35985df0d69038e071801301c94206463907f8802204e3c188128fcb1e0c3f2507d8f0a22ec83c507b8d461c143aa50798d421c143a948758eda21d42e95077912a230a83ac759052e41ce46187e1912a1f82838c6a10eb141be3528758a0db0fc43b047dd917a1f72835c0f3004506660b2819891231b0c39e889120d322c4457506780ca037a832c80d20c722f43d85061918a1ee643887b8a0bf22f445d505d8abe13e282dc3e10eb241662029057917622f4406505582c602fc3d6c3d303051e063c087aca0a7141c2db44098bce175c1eb85a503021d4408886f68303058c0c0440788120dfc203505182be16341da81a302ed413e0b083df0315) (ReplayFast.packedGroup 6 0x21943e89240a25b18cc89f5125840e46523d0c6291ec644940ac8f630f4218a240cc5df0cb11e8689281511ebe488c7a38e2f224a013c03c922900fe055c76192291dae18b420e87890f221e3c3c388ab10162194454881910561f443d091ff08923dac29a863124da49ec18e912d0e2a3da42ec865d091249fc7ad527b81d618b40d581e302420a1c0c380e2a4db3b5c20e8791101620ac8ff8f6b0c5a112429a83750e25488e892804f00e601bc7538ed71c5e488c7af40d1805203ac068807ea44748a40ab8ec301d601fc06885350a763dac909c33d0e25449693791248edf08e432f45d18c0e021a068c78711521e843c8880b10561e24455876f083a112409185d101a2001a892cf5f009e484c039806d1e8e3d347178ea70c5a081c0d5922923de020c143828f0f221e3c7b3880b10ca4494317882b0fa23dac90b9222a40314ec1949200a4273d7c0278f4d1c5e3b5c93e8f4700de3a9c31a927b002e484c0378ea70c6a07bc27a926ca42707dc1539212a4ff18042948432a4fb081c3169194a4f707fc76b8e2f1e9a013c91480830f1e21943e8927904423d1a93cc32522f949de3678710a4eb10943198481089d49ce0d991088c533d8c314926f1c5d49c62118440a4df08e424a865ea4db3d9c8e48658a4bb182492e526ba48a3d92934c8a90f41499e19281e089af108c02384d686130c2437b51ad835646b2932c6630d09498e0758124a4c311f492fc2370cbd495e319842508fa47c2928c2a5227949262f185e50045490e14380e0a437107419691ff22fa45ee90d882889af136421f44c989ae13242c1513f8c1649423b6c4250c6211f489f46299ec618a43b681ff22f649842f081ff22f6197c2f984891eb618047b492431ed948fe14f826f013e093a8bdcf650bfa3d6c244865ea24b0154193924903c11db691d876ca1b71b4c1d7476d8b963d7c02b876d1ebe436c7b580570be648a4040878f10ca1f448bd8f4722fa0c9c892517b8be6487a892cf4d046e196286dd0db0be644947b4860122f63d6a892c5f3248a3db286dcf650bfa3d6c21190db0c6648fa86dc5cb1ebe015c86d876d8c6a18c47a38f6b24521db286dcf650bfa3d6c2f9917a8c533d8c86d91250c0e07fc31488778c661962314d12524be3d7c93086350c5e3d1c1038f4d1ed618a419692588d5322ac43b85d28c5348a40d58f671ed618a402b925700fe1e3c43287d10d52078a930c60703fe196292fc60703fe49763188658a4b706cc0fd52258c664886239860b0cb9449691d8f5f1eca07fc9108f4d224a3d1c912862f0c623d9c33192579ed618b40d58057083a48a403f87890f2222ac40588771056495a912c1ff244a3d9292bc5d30dfe1122912d229224a3d1c3168057083a01fc3c487910f1e1e1c455880b10ca22a443b876f10561f443d084490a6a489492b87151ed647fc92cc1511dad495e2ec8658a44b06ac18e81e3050e489476b833f1ed619642eb86090d623da47b386cb0cc6174a912d22501d649560ab8ec2a24b015c20e81b30c6a44940fd8ed7067a3dac8ff882311521e1c02b922900fd48867af81ff040e3d1c0d986352441494e0d58055235b18ac8d640878cce1a52042c0850002021a928c4730cad493e19e81faa49b106c0168432a49718bc35852278846489a924c7cb11521e1c9148080a48f483434852458d9e490e3a086f0a1b73d8c91d90daa48306ac0f081dd0c4e0a1c3598f66a47f11cc227518fa31e206291ec1ab0c560cb40f0523b8c6648d6212847d089d436e7af80571ec648a4040878f10ca1f4486d831d22fa3d1c7b18635036648d4910c1f9244248e615292379ece13d4753523584423d8a919cf6924631b3c38752278096489a917c635243f088432c517d835618b40f050db80ae48a40408791101620ac20e917d1dae47fc7b590db1e8e18b490f517d8f0e22a48be522b8c6a44928bed22b1ed618a48be8f47036618d411081faa44b04840038187012a03440738ea6a1b718d4912922d0c4a436c7b3522d883a487e90f8448a457153c3895229804a00b47ad84230c16489e2448440a32b06ac19291950109489620e871521aa14d47b386250891488e20e81ab0c5a0784224831d0a6a1c52910c2a72279487e29a8712a10b002400c908484db09ec13683aea43b442c412521b90ca1f4233ac57309b510c60d584590836194c35c8f6724361f343e988ab101621dc40c882b086211248ff86750a6a3dac2e986370d921c3a90dc1ab03c2480c0ef831d1ed60a1c90cc63721aa485e2f386aea42b09fc26c80c4a42713d47b352118e82483e349920d8bce1bc2905c2d90ded41de03b9076a413106c03084590a7648068ff92010249481e30a9180a40b108c842400380a604940018082a4070cb48f65201a3ca209a8ffc6290a7611228fec08323f721943c7434f8c7a01ac228434d869a0e6c1a751f980761c5a8fbc0590312048a8fac6090cb945760d4915ca3e71bc4168869aa3db06ac8f651f18a9a11428f7c1ab040e42f40ef51ed8c46017c0f051eb884a112a8f4c1ab01d60c940f091e7824a1f3c8f2c88d0f490c6e038844e862f0c6c1c98316a21301dc88451e38a96112a5d3c4850c16195a5cecba717fa0f045ce4ba7876e0ec41d98ba6a3c347848f18ef7041a3c228f1c21104263bca8f0ce271c3e)) (q (ReplayFast.packedGroup 6 0x113601185e303f109f615280e081a311347af827d00c63d1c31480d1029a3a9c7a64f658252008a7adc21f01251136068862900ce109423f854d08993b5e03481b3043e0a940fc46299eca034431480691dae01847ad8f5e9ecb0344314806904fa3d6e32087a588fe446a314c7a50c510c0e2b2838f0606218277ac4250a6a1132314ced71e8e3d34314805f04fa03441a792809d8718e488d434f88fe10942a5834e9d4f3a9c31444d78c22135a403c3f521350c0e4388806844701a4111830284fb09f40aa80d08fa7202c3e94ea78e3e3dac31f854f253138be10492129a8312942704885866e0eba429c6370e1d1e960ac80d08f1b4634329427d81a205647a686291ebe034413e84591eb6481c947427d81a209f40a78ed68883159442985408863002c070427d9e9a3b0c7af80d101d61e347b5827d1e8e01a4218844084fb18a4104827c88833d7c31f84408f1b1074900444183664a5c0fc44319d863d347af80d103fe09f410f8f4684fb18a431080d12436484c3908f6b0fa63da44059207110a3d6c2fc803708623d949228f6c81a318a4717827d03fe084c7a680d100ae4a2c7af40d18c5238bc13e82131e9a055c3148e2f04fa082c7a380d100ee1904761927d1c5e18a413e82131e9a07fc1058f4701a24a2476b81b300ee19040fc82a51d4e442418e8ef501d600a40c481210f1a01fa068c6291c5e3d7c13e820b1e8e06cc1098f4d03fe034419d80730881112e0d9833d0c7e07da068c0d11dad07ee0d981fb03f20cdc89140d19c5e18a413e82131e9a49547af844b01a21e947b540d18c5238bc13e820b1e8e01bc75384610a7603423d2c6291c5e09f41058f470366084c7a681ff246d112e71780eb0c523d7c230841d04fa082c7a381b304263d340ff83031ed647fc29d8827111a1e94092831d088307ec0fa863b24710c0e0d9924e84fb38bc314827d08aa119c2308f5b1ebe108c181804f00aa014c7a38ed70c8247c2181ce2f0c5209f42338f5b084611847af84550606012c22085d50c2a3da4225854b250d0c0e717862904fa119c7ad84611ebe1154181854d08464a42181ce2f1d8600a46a0862904fa11847af84551dae03ac8ca85350a963dac18181250f4a22343e791ed20ee3d1a8cac6291c5e09f42308f5f08ce3d6c22a91951ed6478c03b8f47227e480a8f1c6291c5e09f42308f5f08aa119c7ad8423089946562118f678c7a478a6a0cf4d1c5e09f422a862908ce3d6c2308d411ebd350e43488479162211a6a0c4230c521c8438f8f691ed642142a5863d08a1208e10e92888f970a948e34745a42e1c3a181c31d065a3d1c10e927284fb18a4717827d0a6a208c2a58f6b0a9a3b5c38f8f4d1a86350438d8f6d1ed20c0c7a39203065a1f2c3e788a9111a1e1c3d28002860706cc03b8641043a44240fc833722460c0c3a2869a8f1f06ac14781de84fb09f476b81512329187e2948433883610ca13ed2950c521e3c43287d104fa3d1c901928523d909f63c8880b110a465441184250c52350c6a081b300ee190410e8451221207e4238833d066e0a9c8918f5b1ed63d9c2fc861f0ca61ae438d8f651eda3da4307827d242146568ca8f4c83c306ac0f05195a32a208a909c1ab0c46499a8cac6290e3e3dac31e9232904738bc7af8057232a18a4310841d242614d44118448a47f19ac91f5237867a18fc0fd81f700de48da909cf5f232a49649098f6b1ebe46547178057083a47fc411c82311521e1c041802924a9484e7af919524260cfc38952139ebe46549098f471dae4a54314878f10ca1f4494191eca32b18a47a692931e8e465476b926b0a9e4a02935d2931e8e3d347178057252a1e3c93588651ed61f448d65295810a38ba935c1ab0c5218843c8878f1016219444287d103c2077c18e92950c6e3d9c352926aa32b38bc02b86290c424652949c6290c4210747178057252614d4224882311521e1c04252939e9a18a494092931e994a661a29294a37f01cc0d98345237d4a5e1529237854e48da94ac6290e421c543678f68a52718fc919c6290e4248ca922c60f24894a260d99288a52301d4226528f8e423da2945c055251606cc7a3528d8aca214e42988a310b94a2e02a80531e8e3b5c944c33b22114a1e38d8f6aa50b3dac941c31d0e25493e31f924ea5031c7c7b5526b8c52194c39085f30bea3da49358f6ca4ff18fc3874f638052020a3ffd18f010518a67b1862908aa1ffc32f527d88aa446a3ffc7ff046e3d8a92bc07524ad49ee21280750aa211428f4c05f23d149b611c865aa45318cc227c425089d1ffe9148f630c6618a422a84250ffe113e035844e8fff1ffc7a38f4d1c5e081c02a92291ec649b403a8ed724f6182c7ad802d24fa3dac3159196a4fb18a47b192290c66109422a91e2a4f748a47b18633244618a2936d2290c5211548938f62a45349b4914479991521e62936cf630c52490622a925ea3cf015c075832d0a76479c8be52298c5211547b192290ede38ba913c60b244d48a67af87ff1e8e3d8c7a682072452018c92086311ed6498689f91aca4833d7c7b1862908b63d6c305922388aa195a89fc7cb11521e1c03e47ff9ec618a422a82210cbd1e8645e87ff071d1e363d2888d0f1918a67b186290f42498403a806b00ee38bc0278f471e9a081c76b8325225a3d6c01680830f1e) (q (ReplayFast.packedGroup 6 0x40cc1048f971dae0a942ea81f503a60754166827504d60ebc1fb80e2a50f12549435291841e08048198f691f2d4a1e032809503fe024c01f8f75250e40cc7b48f9704024a0a943c20f250705647df409580ca4a1c11c821f046a40cc7cb8fbf254a4a447f592a3253a0252269d1e91dcd025695192911fd64a1c1158f75047240cc2698e97006217ec95282351f7e0254941803d252a4092951d2911fd64a1c22a808f01294a4694382351f7e08e494f9032a50f01949438feb0082122c0495287a50e009401f803d00763dd47648e970c0a1dd60ac814f1f7e3cdc77382e502da03ac3ba81c48f8b1e743e2528780ca024c22a8094a3ff01042468092812b019404a90330472125404940958836134c74b803302aa05640a78ec91f7e3b9c07592871f2e0d340d5805f1c5e1f343b88095254647fa943c4d3043e21c49439290a54b186c3118ed71f2d4a8e032849108fe409480488b12486205a94acec922561f1c40f91750952146c947c5c720894a2e773834d23fd134e269902525164a54947821f046a08ac7cb8f750c464a8c7f5846323f14a8e7df929fa40e4a6e3909040a51f00ec0328093251e122c7f5528fa5363dd4032803b0126115494a84d3204a4a2c94791f91f2e186c76b529b80ca00ec0498455252a134c812809904ee03140e985d5086e3b5c7f5928f1f2d4a5604c803b03fe4a547ba82770df20314060929382220f3c2d1818089a7026401d929303fe4a547ba82770df203140608111079e134c0c0529580ca081494d52938132019494a903f0c3a00ec248887101263e5c11a822b25263efc7ba929f1fd64a86268843ca53f01948fc929d88b240240a78155223e3b9c764853523d147e601c85fb0ca621fc885912f22ea45ac254825123f14a6e3e58f96a5274a4c82292998b8e146294bc4d10a354a5615580e0a5274a2c948c49120494a2e032928aa51f188c94192870132024c947928b1d4d4a3e43e924308fe4022945c6bd207e4a2615591c6a50f13f42158e97250b137c25b8a30a50700fc01e803b1eea3b2474b88b122f6208435e8779207e411489582ab1f7e08d491c47f588aa11c423b8feb204a1af475344e58c46082c0ef42df8f121e1c89786b5038a45ac0ef81e107720b7c12083e30ee61fd419944df89be15ac27252438c5a018c35a924303bd226e156889aa2f745ec458466b87ee0d2a090c0eb024109ce1d782730cd64962940c5b5100221a293dc2cd062149e631f81f8a4db09342f8526b81f2008a933c66d24b3026c127525589562012928c62f247d493e2d19216a48b12d48b1523f8c0e196291cc415057d48de20a82c0a467017c71748b1806622c2915c6010865487e318865ca43b3a9c28091629eb701a47ad521b833e06844fe8a87242f0f240c0521387e6064a113c22700d2024a908c6312461483e90e8448a403087c03488a2a3ff0c9453c51f18b5206528f7c0970ee1478e035911ea3af182c9385197894a028a69fcd3d1a7e160a8cad1e5000d46361af8365167145f625b9174a2f743cc75351619d4e17e401b887f213f442c2194ea78bf2194a45ed17b228522c625b916291570fd41a447bda1b245923cbc5a90331069e04b816d005e02c40d387bd0f2d22a62cf817e91470a9c44dc63b03f122663208450912f18cc22840cf819e1dc244ac053232d07ee10e81fa911b01548f746f583421bd23a2c6370e89221e333916088131ccc204487b8782427a43cc4231d4d21c60378f5a90df18bc93648658c0e487a431c0632435218620e91fe902b018c93c479f83521e7a065c4ff019505de0af8176831b05840c641c1835207020e2c1a9038905e60af817882f7057c0bd4435883610d20c7c161031d062e0b0818a83c706ac0f141dd83560772224c41d0891077e0d581de8ff720543fd47af902a1eba401c871100520fe438886e901721c441f477790161dda3c8c80b0f2120a643288289073225441c4831912a20c23f6c8a30fd9200645888008ee722c43b94835916220d242fc8bd10bd199645e8664900b22f440247f3917a1fca3dec88d0f79210e44d88428f77226c3dd42cb91560b2a3c9c8ab0f251dae454876a8d9b2264366485f912e1b32332c8870cc9174e43d85d290bb21e42e9456590c6159242dc85d0ac9216642f8564900b21642b2480390c21592400c85b0ac90e3e401838e8fcf20141c7477390020e3a165c7e70595001e3b980068ed71dac00347778eee001a8aec7410c1e483a8a5c5e70d25450e031917c8637109418d41fd836607f2898c1b123ad070e2ff81c281ef10a407b474f8e5e1d3a895c20f22b94446211914aa21301d489550b78846450a229c07508a51eb60b187ac81f3059c07c424f836a093a0fcc1b303f107de0d981f6894f109c253504f8342413a0bec16302f905fe0b1817e830b058c0c241d78362075a0eac1b103a907460d881d083a706c40e941f5836607d221ec4230879110e21184428cdf1ccc337474d8e5e1d323a5c72f0e951d26397874888a3109422842d7836e0b5a290c4290a41073e0d881ce832b05940ca419b82ca066a0c9c16503251d463978750a11b0f0c846443f884610fa21dc4230875426e31e927a9edb01cc9154f6b836a48fa7b4c06f24a13d7e03b91109e9b108c8984f478b4242da753c4d1087d18a61d1839d0691) (ReplayFast.packedGroup 6 0x4bce94282211f2e025473c827b1d2e009c97392f2a5eb18148ba52f3a07e189c13e80951cf202043c386b525e31aac0ef461f8c66187a977c60303894a1632f92851eea4bc422a80951cf209ec74b802725ce09f481f80810f12442c97592ef1fd54bae302917ca50b4b6c942863325d54a16306865b250a4bc681292db08f24bae804903f0c4a025473c827b1d2e009c973827d01021e1c27a86b51d6e3da47cb8a390d4a077a942d2eb1fd609ec74b827d09fa4a12975d2db0c1a09f481f92eb25da409451792ef88e613a480452ed890a196a975d2db04fa40fc319900909d240942428a2ea5d318cc32d4775859a0d2a13dc27b0eea44f2973c0951cf201540288f971ed23ada3e2c7c5020d4b8e31381de8eeb40fc1108f970c4e025473c8055045a3dd411b8fbf04fa1dd40ef92c3050e0a3c77392e31d6d4b9604192430f0d1dd604a8e79005644fa13dc0951cf2409413d845508ca3fac02391d684f740fc13d82211f2e189c04a8e7900aa08b47ba802b046e3efc13e92d91d6e1dd404187870d6a4b0c77392e380da471a96ed13503811dd604a8e79050e223213dd025207e09ec3ba92dca5ab182c8a0c4890cb91dd681f8775207e189c13e9140a5a30d3494ec32516e9450604a8e79253a117c8a09008a53b026404a8e7900aa3efc8928a2f010a3b9c3c3806d248611f4804427ba53a40fc6fa8df3058209ec96a8f970c6a3da496852d5812a39e496d82c104ee3dd4015825104fa40fc02a86270102025473c805500561e243c3912f0d6a07040f082d925a94b8603b81faa5bf182c7f552dd9f2e3da43ba52d98c4e01541478081247715140ef42a389d240fa13ed03f054609f4819800903fe48ec804913d09d2409296ac31d06f944f6247865e8c3f11e418d427d804a002400580951cf2082c1088f971eea01340248feb1d92187c80484f504fa3ada30fc5f9012a39e423382111eea084c7df820b1f2e07fc6fa8df3227a190475b81fb00a209d4180807f03a21e2430b910b0553187c82042a383fe40fc04a8e791bea37cc1518e9705524b647ba92dd2066082c10984611f2e3efc96a9008a5bb07fc96dc4550cbd4b6604a8e7908aa084410190331f2e18d496b900900ee449a8a0c0951cf248948a08feb08ca409296bc0951cf2117c22d9025255f2e9c7f552a3a5a607ec2ea81d503a60be41359123075e0ce40fa42a9812a39e401381ff1bea37cc154900925463adc028807f0f121e4c95790330416084c1088f971f7e3dd496ac0770c8207ec969c2750602073a957c0951cf2025c9698f7504063e5c03b84ed255d4b4e31980951cf2009c0ff860d03a6094405984a925963fac25b902508f2196a965c473087d4a8e04a8e7903fe44f48198f691f2e080c7ba860d10ed44f603881ff012a39e41058f97054a0cde32081f8855307fc04a8e791bea37cc27a8eb7055240cc105821304223e5c7df8f7500de0a940fa81f9066e0ce42ea81d503a60c04844c26b075d0aa60ff80951cf237d46f98f691f2e080c1038f751f7e18340ea81d304ea09ac17c83af0552102c84442a3a07e025473c8df51be64b2c7ba8211040608348198f971f7e3da431a8eb7054609ec95181fa8547025473c92cb1eea080c7cb821120663da475b820d1f7e3db4773903f1e6e062489e82a30326025473c820d1f7e07fc50681bb14224b361bb82c0a27b3da4966913ca5a34b340fd52cf89ea3ada966ceb7254701dc95152cb83fe025473c92cf1f7e4b2c7cb820b25994b3e0ff80951cf2084c966d03304ee4ad2965c1ff1bea37cc140c28104ee074c37c85d50bae0be40fd9123002607dc1278339075d0a061808280a59345d48798652a58f019404c9242a58b00dc17281c4a587017c19281e0a583212442d52bf8c2e075295ec2cd07ea0d2a95dc5d522354ae62ea81d2a56f04b407c52b58c1a074a959d12f10fe194a958c8210ef20712957d12920494ab62fc8fea85030a040e751f7a3ee3cda955c4d120494aa692d81f903aa201c0e952a78c3207523aad1bb0ea946560c48a188eeb13b475b40958eea3e5c900903f012a3adc8ca92a2a54b01042438092a50718640e951958eea3e5c900903f043e01a404a8eb7232a3a5c01d809308f613b481251958eea3e5c10f9273063a01a40aa8ec9012a3adc04b802f250611ec44c80930a6a010401f81391fd63dd4773841b03520164075919502494a0e04a8eb7204a1dd4941529f84ee074a8b4ce971d923cdc0be9168a53b10548224775812a3adc3ba847f09224a469489008a51700fc0e747758eea07640ac8fbf029e4a2a3bad29d1eea1dd47f5860502b23efc10081551d9200dc17281c50f7e49a404a8eb700b6053c79b8ee703120c94090529d82aa3b243ba8feb006e106c22a81591f7e025475b805b035600fc1158093029e01ac7738f37201203ac192818908b2048481987a30c1a1dc40e9809704ee3a5a3bac7751eea18648c0477582aa3b2422a929d204a05647df92072082010401a860304024a7c819860b0eea21e474b52a389ea402294ec455253a4a8c32f9032a547118c7f59207208205643908fbea53b08e411a90331f7e118c94f8feaa52b44bc1ac81c4a52313ac812527580d649d2943c4eb20114a0e7cb920109da40fa04ad283012a07fc0328df51be64a447ba803f250e)))) (q (q (ReplayFast.packedGroup 6 0xa402880e508aa11a42309025201218e422991eb1dce14d4075807d0f0e49a48fb42df84fa3e5c04a8e79262e3dd410180291d6e014416f924101050b7e11b80e50f0e1ad43c4827d1f2e025473c93171eea080c3178353005206ac75b80511be24c64804841d0c5a13ac0ef9025050e034c35887710bae03ac97682df0c0a3faa98cc47d0cbd4c5e072860d046245e298ac04925dd4c4e3069178a6130ebc982c6d305ad4a1e32b8473250d0aa615492c51ee94aa630c804d25510aa62f986190c2e0aa47f552df8092185c18781d4a54311c4938528f8c320134221503f8a9a445a3fac62108c200ac2fd93068cdb09ac336824e8f97025473c845508b64b7c32d42a3805a020a13ec0e5054e1acc072427b81ca048e35880e98bce175c37b40e581ca09ec819903f04fa0a8c3fa8f750bf6187407486530d7a4094947930481cb4a8477381231f2e01cc04a8e7900a2015c75b9009054a0392074d2a11dce0a8c0748e97207e09ec819861d04fa025473c888323f64b3c75b806d2612025473c827d01d23a5c15187caa62347ec8d14123812a39e413e805501d23a5c13d90330fea3dd42fd8027208a4c143c48787225e1ad43cf81c504a2048a986c2a505754b3e013805101011fd604a8e7901d23a5c01382a3261a1e24885827b20664b3c7f585f922ea12a481f87f50d7a4094822930f8b8e145a967d03f04f640cc3fa86bd204a4ab630c92ac8feb4c348fd8883054640fc13d90330c3a09f47538653259e3fac2f99025009a13a43fa9008a61b4a8477382a301d23a5c81f827b2066187413e80951cf24c14027930980aa015c7cb90092612409435e917b1fd64c2e2a6847111314c263208452a60b0a8c04a8e7901d23a5c013827d01014a8615180951cf203a474b802704fa014c04192a11eea025473c8053054603a474b903f04f640cc30e827d0f1247ec8858883251e409427484cd116240242f98feb009a1fd63fa9270a5fb013497dc229060e0752967c2a3207e09ec819861d04fa194c75385f31fd64ab62418546a51f1e24885928f04f640cc28c92cf09064ab2967c2a3012a39e40748e97004e4b3a950c0951cf2014c15180e91d2e009c81f827b206609f42fd84cd204a411495087892216171c967c5170a3212a424191751fd54a8613e82a3012a39e40748e9700a6468e01380828f97009c8fe44cd804e187435e9306854709ec81984cd1dce1f2c7ba85fb05451f2e04a8e7908aa09ec81984671fd61f1630c8547809a49c2266c27b2066025473c8469204a11848849008854703a474b80951cf2009c13e805300fa025473c827b2066119c7f58461201211a4812845501d23a5c013827d1bea37cc3c48787225e1ad40e285470f8a133415184c5223617542ef91a2899b133421d91110c2a3b2417690408a8f09ec819903f012a39e403b80710a8d1f1604a8e7904f640cc230900908aa447a2a3cf9725fa3ada151c5470a86160a074c27b2066025473c80e908aa11a423390251fd60a0602392a084e31f140e240e9812a39e407480511d6e01547cb804f0f9503a613d903301d23dd42fd82710546402481f861d04fa025473c80830f121e1c8fd910b225e1ad4441879f038a194c12886bd204a41140918f9705023efc172913f1d924104021930b0fea171c7f5851b095245d2140c41525f5048e81f827b2066187413e80951cf213940f0828706b20af420a8fbe81d309c413e80951cf203a475b8051010203a41408eb681d301140d8827105464024212827b206609f404a8e79013201c401180e92366061c98280830f0e1ad493492cf0a6a04ec0918ee6a60b025473c805300aa3b9c7cb813b22254b3e03880951cf2038488b82870c824b3a140c0951cf20144022827b206640fc3c386b505023e5c97ec28f09c909c61519009012a39e40168feb00563dd430c92fd204a000413d9033207e13b475b809900e20384143827110fa1ad4272930884e3025473c80291d9200b47f5802b1eea0a8c804861925fa409481f84ed1d6e0264038913301ea03848d983f904f640cc35e80250c3a09f46fa8df30ca617dc820830f0d36075c1ea8271075d4bf623792fc85470a8c0128047008a010c7f58f75260a3b22983c65323fb47f4441530584fa025473c805723fa09ec81990450bf209f404a8e790fa21f1c962879f1f7e094420a82c1057a087414392cf89ca3e5a151d03f05464b3a97dc21d05810a0613d90331bea37cc13b821503a60a0430b929b1f7d0a8e04a8e7905464094982903f012a39e402b827b2066187498384ef08920a8c81280a504fa37c40418789221644bc97d8feb09a21c5c128879f1eea1864221530b8906481297dc5f925f54c261528f96a60f0a8c81280951cf2015c13e882b0f22020404a8e79260b00ac0168f751fd64c0e30c848325f94c06305848525f94bfe0259204a5fb011c43c52fb886645d42c7851d09864be641c8858a5e74bac7f552ef84621834942c30503a944fe17392ee89a7025403e8e7884f709f481f80951cf24b9c13d8e97004e4a1411b82211f7e3e5c31392f309a63adc147913f03bd449e03a912689a7115404a8e7925f2402403888970c3e14d481284651fd6489c92b84d31d914be622a80951cf2009c973845b1fd6182c03e87870d6a077c96182871dce01b497bc43124e1) (ReplayFast.packedGroup 6 0x39434e8df105b20c141838ec9208200a404187890f0e1e6c3b886b5020e077c293824309ce0a5c3f285648947025473c80af00e2402413e903308c203940938f970c5a10740368ee700aa03f4066869d1be213f426987d1228602143c4878722e2112429c811d09463fac2418a2e8947442c02a81ab005a17e43b8843322ea128c2c784f90efe2162269c0fd012a39e48fd8083005a009c7f593031d2d0df607280af024e3e5c3168ee7012a39e402a91251f7d09f6306917901c903f605780e5012a39e40ff81271f2e080c07e8f74824f01bc44d40fd83fe039404a8e79041603be9899032815f025473c827d1f2e02bc077820301fa01247ba40ef815e055c7df837d012a39e475b805101de3fac01680810f0e49a435a827d1f2e134c7738815064a449471790090c3640cc79b8189024e11f429a91ea89a7052c05744b98bce1bda1bec0e5012a39e40778feb08ce40cc317845b20121154232902523d614d492b8ee704fa3e5c75b805106fa1e1c9348f370312049c1928fbf095f08dc89e437d81de3fac04a8e79005a3adc0bac05100f903be057827d1f2e025473c8eb700a237c402580ef1d2e03f4913903302ea3dd401582eb0102115423492ab22210bae2fd802b0c4601443c48787225e1ad43cf81c509ca078416283b905120a3416fc7a10faa09920bac0af009603bc74b8eb70c324a3c95084d1252103f6057827d1f2e025473c8203040e082c7ba8fbf25de40ca077c0ef206602bc02580fd240a410413e8f970c46025473c820b1d6e014407292710baa175c30c8f7502ea1f34154d1ab03bd05d604a8e79004e44bc89f81571f7d03f675b848308e24a42077d227015d034e02281d2815f3b2404a8e7901a63efc13e8f97040e00a475b8051015e03bc0ba902500fa1e243c3910b0d6a0b7c0ef828705760bac819823d05523fac45880fd1d2d0bae04a8e790052014403e8789225e0394317822d1eea0b940e285f30c0a4a1c7f542df9d6e025473c805104fa3e5c764802901a63efc103807d019e3b9c31686232012495c81940cf8f0e49a435a878903564b0c19280eb0b9e077406781208553025473c8ec9005209f47cb80d31f7e081c75b805102ea409403e8789225e44ac2758f752012186402692a082eb3b2404a8e7901a63efc13e8f97040e00a475b805100fa1e2488581751eea4ab47f580e5055240cc11693128553025473c802908ce17e48ba904509524c3a0bac789225e025473c802901ca0b9489581c52066181431792ae81fb1e24897910b012a39e401480fd0be618341548467206503f6022878901ca37d46f981d703a60f1415a822d24ce40cc07e9045081e0eba07ed12f2216025473c802908ce17e4154843303ae14a417e904081df02bc76480951cf2034c7df827d1f2e081c0148eb700a209441e382b700fa1e24897837d1eea09dc8b440af9d92025473c80d31f7e09f47cb820700523adc02882df0b96173407e902500fa1e243c3912f0d6a077c0f0828705120a3418f82bd04a202bc1be8f74815f025473c8ec9005209f47cb80d31f7e081c75b805100fa1e243c981ab1be2094413b8e97012e02cc0578771095e12e40ba80ef060503f616f85cd0b963b2404a8e7901a63efc13e8f97040e00a40d58eb700a20bac041888d0f121e1c1438793225e1ad415f82bd03c209441be8f7504ee071c74b8097015e1dc407e835d14cd0df617281c085d73b2416f85f3012a39e40698fbf04fa3e5c10380291d6e039422a82eb206618bc269865b0f121e1c116912f0d6a3dd41be82e5050e4b72175c4550be617e42fd8feb0a8e3dd216fcec9012a39e40698fbf04fa3e5c10380291d6e014403e827d1f2e0bac819862305be409476480951cf2034c7df820700523adc02880e50d3a37c43c4878723f61e4c89786b5110644ac2728e2f03c23dd41438289051a3b9c18f82bd04a209dc74b8097015e05d43f388930cca402423086c30ca51996072863908a50bae16f90251d92025473c80d31f7e09f47cb820700523adc26987890f0e44bc35a82eb050e0df2269c0951cf20144269437d84fa3e5c04a8e79040e3adc02881df03ba18b419290091dce11e489342df81a63efc13e8f97012a39e41038ec900523adc028807d0f0e1ad43c4912f05be40cc175828703ba0c9477384eb24ae4022175c2bf057a08b4128916b1ee90b7e04a8e791d9200a413e8f9701a63efc1038eb700a201f43c386b50f1244bc311912b09ca07847ba8287057e0af41ac835d038e299a069c0d31d9103b6241929681a70b7c819827d1f2e188c04a8e7904160d4c01481ab1d6e0144072869d248202043c48787221644bc35a926909ca0784144828d063a034c80491f7204a03b419586651fd611c417585f30bf617dc7ba92fd20810bae1a99045082a0bac3fc82d905da0df41148f748ff3025473c8029038a1f147ba42eb812a39e40148df120821c9c30a889d24e21e840268f7505d60712332c41b0bf210cc8ba85290a4612ac393889d0cca217c43a40ed9d6e0b7c81980951cf200a4028827d1f2e082c92080810f0e1ad427281ab06a6188c0f0828d01a6402407286391dce01d481f40d380520144040878722e21e2420e844901a61dc407580ef01da0ccc3fc8540a3ef039431c847708a647ac773853501d647da920c0951cf2)) (q (ReplayFast.packedGroup 6 0x490636c83148663076c198522b81f606025f0cbe11539482e162870503b60cc43fb88c11be147de3818705182d2f861e391f7034a2f844fe83ed078e482c45f88c120d21df4920835306ee48ac2ce874d0db229e43828726a4830adc32f8a79145e193c1af8fb8a4572a7c8568a68a4171d5c3828a78a3ef2f8454e83ed20e21d7454f88bf20d227f484686e3152d46ae3278724a2d31a8c83546658bb219928b2c6e30dca2ffa8afc8b721ef20fc2d950e78e0a3adc6f850cf9be21b8c45f906922ed427e2c890ec97c341545f0506ba1ce1d623dbc7b709f12f8654a82b3153a1acc28a8be101c6295c28090911d6141162d4908aa0831f8414950338e1a0b143aa4be18d422f82812c3ed0eae4026830818c9fd718f48f54fe9893620f27dfd15f0ded3e5e35587589eeb1c0c867483d8eb220f427c4f378b221b8c39d4ee78dc6423276cc70520953b26866873a9d6f1c9c74bc77d118139e68668df09007200c4624e3b909214aa717c6ab0eb52f863558be09c27167c90b4e118e1a1d5a6fad05f1be30f9c44dc7050ead217e97c84be90b30ee42c780ad10af040c0bd484187ce1c1486790ec8fcb1f9442047f98efa22ca3efc85711891f2e30b81d08f7722cc3be872c8ccb179c34845cd8092073a2a3c1190df60d2a29cc60d03a114962cf90f684fb167c0c1425980ea447a0d2c3ef06e6105a091c123034a018c0308e10834b048c71d805f1c25048e029805500ae3b62077c60d007e074a072c6090c163fa2057c4d32589025607280af01de048c13e84a32012025431682211f2d025604a8ee701fb0394057827d0946402409180ef01fa3da411b82591f2e3efc3c386b5102902562e68539012a0394057827d094640240d2812301de03f4066869d1be201b412c87890f0e44bc35a916b038a0ee47b4823725123e5c7df8e972286077c16d82530646149212cc547012a09622e6c27d01ca048c31785f30cad151e07280af04fa128c80481230c5e4b5a29ccf7501ca09f4091860d22c9149e036906a84fb048c244827c812b048c07780951cf200ac1168f7485af18b40ef427d824603bc32a845501ca18bc07e80af012a39e47f5802d055608dc1168fbf1eea181435885e704b21e24897913f038a482c820425984b20696973812381ca025473c8123009e014c02a80571dce3e5c804863b207d064607a82d68247048c80480e5015e01c431c827d0945048e04a8e79032200940168029004e3fac7648e9702ae048c7ba861920663efc3909041061e09dc0eb419182463dd40778191042a3e5a0c8d033012a39e423081231eea09643c381910d6a03bc07e881504523efa0c8d0330c42025473c846102463dd412c878722e2112429a8ee70a4e1e2c3dd81911f7e08a4077419181fa1ad47cb9143063a02bc036903302463dd40728df51be61c8482092890c2e3a5c29c8147030e064479b81a51d92012418781d704d609d498441a582da0d740d24539815e01b407e801b2485149e0918f75042a03ba12cc0fd012a020c73c4123a06603f405780cd01ca1a7404a8e791be200ac091900900ae118412c806f1f2e0ab6041827b8bf600ac3c48787225e1ad43cf81c509ca0ee4120824284b3025473c90330246402423080fd0a4e3a5c13d8f9709a6096213dc0951cf203f423080ef015e039431d82ad043a3efc04280951cf217ec01580fd0f1244bc0e2913f05b209ec8204527815e4a240724123815e0394038852701ca18e4057807124fa025473c80fd0246134e3e38479a3f60212091c0e5015e0aac819863900e249f42fd80951cf200ac07780fd038a0b6412c8f97043a3efc89f81232081096681980951cf200ac07e879f04a609642fd81c501ca02bc066869d1be2015485e82438c460154272854703c103be07e80af019a039434e80951cf237c40938f9700aa03bc7ba802b0486134c03880810f121e1c89786b50a72471c74b84792066188c2fd879f09ca07840e2825904a6151e16283e30a4911e607280af09a614e403891c71d2e090c04a8e79024e3e5c02a80fd01de3dd401580810f12442c251847908e64bcc812453981ca0aac0574527a5123a5a269d00909a6039405781271f2e18b412180951cf203bc7ba802b00aa03f4066869d1be202043c48787225e1ad48b581c52286077c1dc82c507c60904292c7730fbe0a5a269c0ef1eea17ec81980e50be645e2121c0af01ca025473c84550946402423082432065128e0388ec28487039431787ca81df039404a8e79048603bc22a8ec320121184819862f0c1a196a13ec557222d03be12180ef2012039431c91170aae3b0a077c0e504fa03ba1bec529245509f613e837d02ae3b221bec0e5015e049c7cb862d012a39e402a80fd0052020c3c386b506fa077a13ec0e5015e049c7cb862d1f7e025473c827d1d9200a4446837d850e1aca13ed2df2535090e057806d00e2402404a8e7904fa40cc230837d01ca049c7cb862d1dce015407e84a3204a134c1828ec90052020c3c386b503be03ac8a183e3012a39e423080fd00aa0c14764802901061e243cd830720820b6408385250485134e25180951cf202bc038900904fa40cc230800901ca049c7cb805501fa07542f986190c2e3fac24b9041005a2dbc04187890dce427a121c0951cf21184316841d00aa06ac07e80af019a) (q (ReplayFast.packedGroup 6 0x21a9ddc05708914ee61878116a76718449d953b7867a1c429dac61109064ece267843ea493059c0b49248897312a416c84b8a763181c2478656a75f059c1cf83a502ca051c0a88348a75b1f0403e44d389a6070a9d5c165275306f468d53a788ee3b0a9d2c37906214e8e25e846722e9144e2e38512a74318bc5d34d3b9a7601340208c589a77318c01f8d3aa73f34ec22d8d3ca4c714d418e805324c54e7631a81f8a737152c1a5539987be100a64dcc9b097612d464a4c9b993612f46cb52a98c8201dc9545397860e07429cac0ad02f10506877804326e504ee09d814100454e4e0af858d10014e4618793548ddf108c21384da8ddb1bb437785f0a71f37c48a285b482870fdc2d58143032d4e362f085d50ded4e2e1fb813103254e262d5813303294e1e2d58133032d04fe1fb813f0325440e88185b6a70b185497f9271017a06123d8c18d04d31ec42da426384d20e0c131538393f6067c50a53819faa398c22d8ff4a6ff11942318e74a6ef3f7c72c84691fcd4c4e0f4834c95330f5c3a641bd837a285c54c9313150d4c8e2d29322a6e716949b951f3a3e60c427b7c3b326493d2e7198f6f04163d2a9aac61703ad4d462d293768957158c255852ca51316249aa5157879e4d4283fc58922be455a54cc1bd150e285c0de8a99251130b61d8836320fd2a666168a1707be4dfc93387030aaa2a62933c7571d2e499a616ca1707be4dfc1d883630aaa4204616537fa6f229a2933c36324cd4df638190a0a6f721448348ee6a6f3167c849537782224dca9bac6e70b1e23da401c7030a3a126c2c788030ead4dce1eb8180a6e30f5c87784d50e9d4cce37283c10cfa1ce445988b50fda1f6c99953478802415c3ab4c2da53630b298ec59910814a264fe819d150d1fa63f987e8a43716749a341bd837a2a723eac0a502f91ca62c590ec837b285c0de87290fa91f661f882ba8fab4dc494483c902c62a6c5218a9f0e5e1694877921b022229a43ea86710cfe4c7454a80b908121f6415a8a2f0df2197c0dd83650c9e10547a747d987da290c1dc816114ae093c12086a326824d7c53c88bf07de1dcc16183ae8fab4a2454d85a52436044453480fb21de029454b93730faa417c3ec8a2f056a4d4c52b47d9a6e61f643f686e705ed4dce1dc932514ae0ad451781bb04d14dc654d8a43152e162c1e08f37116e4db641f93458a0e16ca394c1bd142e290c9a2936d0cfa0f049b883c90b3e060408891650e521ce29b8d34526da06f450b8a4313fa4dbe394909ca6db2a7c9b5c3cb0eba06929a2ca790d4206f450b936b14864d7c45f91010fd641a452b936d13fa0f242cf8525030202949a280fb022229a43f382b5145d4db61f883bf213a2a7c1e5859d0eba44343a6841726d219c436c82b506a629a49998a2ea6d7285c2aa909115324ce61f6870d26714da61e2936786ee105a9b2c06f03e94d6612086a326b14d8e32786a10d814d8684d889906914c0e98188b2a6bf0fb43ac535d8cfe30aa9adc36526654d6606a8296a6af1e0c39653558a1616ca9a9c3e920dd0bde1dc81bb06ca0bda261c835108e130c2b1852ea6a304440be534f8cf64d36285906a8fcb184c0e944f981aa0a5c3f284f8a48303ec920534b8eba1d3488693498c1e12e625c8694a68f1d7488653458b3e0f24521867d263a1d7454f53438b2a1cf216fc24105bd4d0638282c523761d5a99fc3c5082d3ba60c48ee8a67b1c9c74b8756a67746e43ad5339823e1d6c830818ea66f1e843ea8260a66b4cd414b531d8ce219f48868a9e8fcf0ee4162835703760bbc98e8268871f184c0e8432f83b60f940b0838f0fce1fdc3f0832ea66b1ee43f15333837609841c682f0a6630f2420b532f9186224c996c5070d894cae0e893298c2e184c3a85327a63a0bda992c24104c94c8e1eb910ca64319f497c531f8b2a455a98ec7ed0fb14be61f092f8a63710044069317a0be4a6a3c1c783114d4c0e424852ea5cf203482f9070a55f07bc8e64e4b8e062f861f0875691f30d1c1a481390e8906f650b8be1037a2a1a47bc51d0e0614bc45d8756909b417c3bbc3ed25351ca64568649a0be127e1f69070837b06740de89fc893b071c18842c98ae61382163c805109212ac29541bf8c2249c20dec3d320aa4c4c2cf8a9503024c0c07d8a970b1e06f453c82c5262d06f6957931326060f4c2cf8181152e1b9c82a8a950b1e23e447e92e7009e0ec407d88fb11ee058409a931705920b1c2aa8155153214741b1852f108a213442388050f06227c24f849d05ee06e40de8a2f03d20d3411e86fb0c8a1ca20dec1ff037a06fc3b887770f12174c03f861b0c92392c8fa8e46a633203c20053178762155454c851d0dce0d8c29782f30f062132989c1a115354c2637d8119069942a61db90a90e751fe62c887270ff21cea981c3d30b3e06040888a68a5fb425439e52f98d4241aa979c70d066646e43ab52ef8b3e4b9e3d68181008602dc08480228f6b1fdc3da52dd8c7607da96bc7050eae3a5c39252af97c22a1c0ce81a113fa2a6c1e9859f02ae0602955d0a9213d4a6e3818756865f0cbc0c48290a52f22cc39d52918c9e1b1a944ca9b033e27f2943d0ef0b4a09fc886527d82220c525f0c2b3153a2f841f682b7153628bc52b819f0c9e1a8c4fe875920aa230c54a88930a161b12933c6e70e4d) (ReplayFast.packedGroup 6 0x12a48788cbd012e014468d816d00fa02c43ca878a95971f04895497f8096336c1d482eb072e05a40b39133050a35246518163074a25fc30a8ded06320bb44fb8a3d015a29aa4bfc08f279e372a3ccc615279d0bae08e8dd7011e372c0b282ad1b3e0bac01d8c7308ce4ea2175c11d1bae023c6e582eb1b6a3b0c6f4861d084a0ab46cf85f902ce058c0b4924901822afc011831b04a235940d88cbd1a92016c1478039040a1e62175c11d1bae059417593a8855b011c15642eb811e372c230845918e6367c01d82ad89a246d208ec08f1b960594894811d1b6a31cc15682eb03fe023c6e5811d18e644a46da805702ca328c1108d650c5a43c465e897f212248ea4bfc97f0ede31ca4bfc063011e372c0b38169191e116c6cf9227095e44cc30585cf9a92080c1cb83a51b0a0c4403e87890f0e44bc35a913f235a37b46f986cf0ded0bae047913d1b950ab69808d9f08b64ea208ec5810ade08e405a91ff0237138c28a40b58076024a047c2ad197a173c08e808f1946011c05a847500d64fca05ac08f194604740238423055a32f408d8d4902ba31cc0158051016a25fc55f8d6515960204175912d1bad2b2e08e808f1946011c05a8c7308d2375c30592a0816b0ab405a4abf82ce05a40d98077004504761568cbd023a173a4bfc11b157e352208ec4fd0ade160426d8d9f055a32f408d8d49011e328c08e91b504a200ec639846500a225fc55fc203042235948f68dd692ff181401c84cda32245aa156c11b1a92023c65184fd0b0215bc0b48165023a09442668071055a03746cf84db050e0aac15280390c0a46d46f48d650076189c639820300aa1e669e3916a899b059426687938556038a266cdb509d237a2156c08f1946011c21184fd023a046c6a4816702d2059403880dd0046492415582a5056237a46b292211bae081435e897e823b16040b1856f02d2031c060804709b5046e0478ca301fb0114072c16302d209dc06040b58b9e32f2054c1891a35023e0478cbd016a02a481f8d64816b0ab40728c7309fa16042b780a509c211542328f4d1b3d02a60728c7300aa0764156808f197a02a40ff820727de361430680b500e236d4274811a816b0ab498a8cdb0c1a0394639802702ce05a48998d9f096e346c0b6807f0f12442c3c9837d016a37b4128939681530ab40d880e518e6023c65e84fd0b0215bc05284e102ce058c0b484cd1bae02a4899822d1b3e12dc4bc8acb0046012407e8d1a8153009c02a80810f0e45c435a878903b206ac2c0856f014a13840b1816500e201b46da8cf727be10743169143089208c408f811d16262afc0548770899b0394639802700aa02043c4910b055a13f42c0856f014a1384458928f1b3d0ab60728c73004e023c0ae8d490f32375c23482110bf648d46b28055099a0ab291ac08f243332f481fc2a527c11e666a487991b3e40fc27e85810ade02942708455216d40fe0b2848927511e660728c73004e023c65e846525d620847b487911aca01542a2c2030101039604793eb1979023e27e85810ade0294270816702d2025c0728c730a8a359427684eb1bd236d4212863900d61e6488d8d9f090200cc25b8dd71162206c3ca80b304a2023c47f8022811f058c01f93f1011d1e660358041192a11d42ee843e8a8b039463992010a8903f60b68cda81cb151481f8d8501ca009c0b3816301fa1e640ff821504424b3c6a48dd70f1217ec885912f038a4bac89582d91b3e336c0258116a3db18d403b9234a07f039481f8544a2fb0cec0fa503f843a1e6615383370b9f13ac6da40e59aca1e64072454589da37a2072c0fd259e151407240fd88be11a42328db51bae44b46cf40e5812e01446b284ed1bd240fc67b81ab004e13f42c0856f014a13841cf83a5259e1e243c3910b225e035c2758db50c7203f40f091ed0b9e375c3b880eb22fa336c6c2834701ca3524116922116ee12dc6cf40e589fa16042b780a509c24bac89f8d9f01ca012c96540fd850e0c74196921901f945f631c8237244219646cf85f322f940fe2768de909d636d403a8639207d48ee91d92ce8f3307fc9f782031a921834276811ba2f237a206bc1ab0f321ad40ef81dd01ae173c08d876aa7eb15642aa91eaa7e7492488d53f1840a35229f7cd650416375a5a2c19f16894fb62fa820b0ca54f860b4816500de039a9eac16302ca4f840b1816527a94fae03290f0a7d3163437a53e78b320f0c39e5065a0ca100a19bc077066d4f9623485fb042213326dcc4ed09d636e29f1cd4d0422376a9f0d3e113de068450253e18346067450f53df9aca33dc6da8d851b9618b422f9124a7bb319c22e93c3276a31aa5b2c32516c94f6e9e18c6ea7b3062462a53d78c0e196a9ead383151d335e0b68cd6a56717ec95953d388ba118c6c9524b8cce492a64ac16702d2108c0208022944b115c6cd408f811e27c451880ad1449323e0b38169191e44cc64a53d18c6a19629e7c48308754f366bc845b1ae93256013802d19292ed65da8ad3033e2c7a9e5c6330cad446688c8692a793414c324c64910cd2e9e30384cf0d2a177c5d3421b8c6a086a9e3d08303bd323e0158027191d4f1622a845b1d8636c29c8c0492721086e10d8658a787319c22c8c62a7834f0423384691b2d4f06635846318c54ef630893bca77f120c267843a8feb015c3fa53bd899e))))) (q (q (q (ReplayFast.packedGroup 6 0x35841018d45015209e400482bb278a43c415744b382ca06f40828865112a24bc66184b3279a084425789539b62116c6cd493d8c2210ea497c165037a21940828c5f095e24a63288c6e912b04140ff8613015209e402681d1058222549ed84af18bd22561bb93cc90cb07fc1cb839f06a6219413c82c12532105a43cc213040e3582432c10503fe120432f827089674e7c62c4481841e084c62c427198de08346a2410583fe0e5c1cf83a502ca05641388105090221940de84b300d2173c0aa831110f218fc447814f069646343288cb9031233ca43cc1ff02b212cc034886504e205940de85cf24023b5c92d88790ca221820aec15d1b8d21e6034839f074a21e22e7c63527ad12ce432848103fe04140ac84b30cbe173a432c48103fe04140ac8865096612542e7486588fe07fc0828481240201a444782ad10c9223e0b48165054a0372432c79b041e218665c8db109ea376a3cdc5810aee15bc2be8d3f195e13d46a6448184e205640ff886102ca12043cd886503791e6e03481b3192a0e7c1d2879b24e621e6889854d2735219623f92011b1235e443c82a510c921e603492011b1205a40b280dd10cb13d46584481a402181c31a8f690cb632c424984811b7235f2430c15902d205944309067196121860ac81ff020a12cc6c08d5704e20ea40b38163073e05a4066886500ce218413f8c9110f20abc6c4828f11ca27d4470816d004600f466648798c0e1254437486187520e7c43082ba90cb09c40ac8ceb03120e941cf8347019a05640ff8105096636046ab83a9073e059450981db141e218692882ae8f3736046bc84591ae91e2e309828303a51b0e361819d034224f2361c92f033e26c2225c9531252068c4b14271889609c41568d0284e3056468381ff040209c22e7cd4504023582259c4b3041e082469944b39a6e08146ab444b82b207fc6838d17041e09c2175c4d523690ab631a886484e3041467f415d944a36c2082c03f015103f6303869481cb181c97440b182ce05a42f485eb004502a613c87e4811f02a40478dcb04e203f46da80570162367c0728d49007202a422a808f1b96123c6eb8211010203946a480a9011e372c2478dd7042202c46cf8605007211541cb856f0f12442c897843322ea071425482d90dce37b428b869b0b8e443207ec0a9011e11dc6e540e58152023c6e580fd01ca012466d803f18e6011465180250162367c0548455011e372c0ae83970ade015c2478dd70bf20ab41be843322ea37b42c785230966185c17587890f0e1e6c8b8880510ce112c07588611be61b3c37b86f105b20734183910d020a36142e380ad042616cc0e48b6088970574072804919b602c46cf80a9011e372c2478dd70bf2009422a82ad0866148c8ba858f008a328c259803f18e61884175878722e24eec400885119ee15040a8871f1b090bae05480e5007e31cc02b802508aa01fa156c0a901ca00fc6398057004a1154410879100fd03960478dcb015203942478dd681cb023c6e580a901ca09c62488c7281cb02a40478dcb01ca03f623b8db481cb191407281ff27de084c6c2815719b603f46f484f5243105c630b92fa81fb02c46cf88a30c760a9c03981f7089633dc18e809501d64822072c6210162367c01685f9015211540ae80e501fa4b3c3c4878723f613c427a910b22e2220c21991752776194c2c7851d100a223c04786c281fb188465e80570162367c01680a908aa42ec02b81650d6a43c4071806f050e077c6b240e581ca328a058c08f1b96120c054c0b1001203f46cf93ab015232f403880651b6a31cc23091d71bad035e30182ed04e102a61758d65275603f46cf80b1009e00240478dcb015233dc033807518e636d42308dd72602182c91390851946009c06b84af0b9d035e913860b072e0e9411681d5095e0c52054c0fd1b3e02c4004808f1b9602a43c58c730056009c6a48ca30c3221e2054c0a903fe0bac6b281ab01fa367c058804f011e372c0ae839702c615bc0b282ad1946025c68d818911a627bc0b8816d02e6336c97f87511446022463988950f121e1c3b880d701e20a34144880911721cf244ac0b1009e01f2054c0a918e61e2e08c82eb1aca03f46cf808f1b96058c1cf83a502ca0ab46518d1b031227bc0b68cdb02a636141a38325142502a617581190162033403d807901fa367c054922527dd02a60b280a914150bae9d580fd1b3e02c403b80691b6a31cc2308dd70c1618d4110914081fb05949d480b1001200640478dcb073e0e9407e8c7308ce116c6eb8db50c662afc03a84af210e36141a38ded0e3a195c6f985d90f910476315889482371834116865a81fb10ac058808f1b9616042b7806500d201ac0338cbd1b6a11646eb811d01fa046a08eccf71a3606246b2839f074a05946a481591b0a0d1c100832504722c32058c39702c60e9408e8dd705d6328c0588d9f0f164eac2338c73007a00fc0ac8cdb1a92346c6c2831102da0b944fb478ba1e202c46cf811d1bae059c0b493ab08b236d42128ec3004632f40d98d6507520e7c3c540b192fe31cc0588093046a361408e8dd7240e1c846f6497f92fe43c465e497f82d2059c21180b1004606cc6b2811d1bae0ea41cf80cd214a11846da8ec30f1737a4157828f11c102c61758ca302d2059c8998d49006204746eb8041009631cc66d821112fe) (ReplayFast.packedGroup 6 0x31bc9e0845318a211546398c770c3a0bac1cf83a52722313c25c84510a6a152c4218c5f069647a462d821524e5210e11493968a1f0ab4637850f011d12e605882ad04364f6c63793c108a6314422a831b189631cc63b83a9073e0e94004807702e2316c1578c5f068e0a3c192864d17a5086e0588455055a31bc10d8c7b097231ac22e8c67210a446a287c71f1906223c62f44b9811e0a0e30893be843702c422a808f09ae311c21582ad18de0e5c1d286d9050634ec025804d189e0c64176864d02c6086c5754283816211540df808e81630ab46378c7318ee1874175808f02ce058c0b48165197a31ac35e8cdb097231ec2fb865310fe220489788430506318c211861115fe316455f8ceb004602c44b2893f0d2a143c0cf8c54957f1af430e865310fa1ad4004804f09d2319c55f807118b61e3c6254aff855a31bc17586bd0c3a194c43e86b5011e059c0b484b3226608a410a8c5f18b613a49618c6700ea3142141c2ad18de0bac35e861d0bee194c43f910b011e32548bd8c59188e32c414144b9855a31bc63b861d18d61af466d82eb15fe318c8bd8ea7188e21fc885912f19ae12e462c4cd782c605a49c88045189e032401b84a922c512e61568c6f0bf2023c30782eb0072458c25c81c495ff0ab46378c7718d61af41758cd715fd336e1568c6f05d6023c13c857d2566316257fc167072e058c1d2816925fe421457f8b87185e313c8998103274a300266bcc6b18ee11c42748c668a1f12a42874cbd811e336c6418cd718f632f43a0920c99af0ab466b8c6e996300940248cb099d7009402581c505da313a3cdc4cf0f35336e1568c6f011e183c63d8cd78e42317c64184150b8e4f5462a4c9580723254627912f227e055c62f4cbd85d6023c30787410d261a4412882790952133c62c8a2518c532e62a693ae99630df46274ba78e36221c63d478d8f1a077a3cdcc63095213544b18033188d15f61568c6f05d6023c128827f04f2311c62c80310f3d0ab6047857d197231643178cbd18ce0ab462d80630c0e0bac8ea828705560b5c62587cd09d644bc635879b04a20ac464792ed18c51e6e65e8c670afa023c31791d50556312c2758c6b05d60ab462d8063050e0b5c3e68cb918b2199c3038ba718c6488c658457d98ee15f465e8c670f36023c31893b08afb335c63b82ad18b632f46338577073e0e942be816902ca31fc06f806d18a20d442a9832d0a761a8460e4cd798ee32f463384f518950ab6156808e999b0c94595d3d9165532f6047860708fa4f2a65cc22d24a132c601c910b225e4bd464784a904a203f2512c605144932be30280391929328e9e98dad08b2365a64fd09114ad0a0e0b1816905060302512c039144932561be82ed25610aa631680630d6a0aa2240c4810d25324601c92f50952491a647c0390c0a45aa639d121011d2c4e00c91a8944b45d487a916a936346444d840af8c0a02ba4d8c605258925fe3df92690249258e2fc9174925311bc9d94895a22a1cf23c5c0450f15223e3a08861882a1d8240cc04901511e6e2748c6a8967013405444818e82320a175c105011d09c681f8c4a843705b462a4105820a07fc2c0856f05d612cc1388613015209e4022804d09ba2064240903f043512064308c6f18b6082462f421b85d609c40ff80a9001212cc08288a3043624a43cd84811afa084c6e3479b9b12084c6ed448189da32e41098cb08437184c10d4271896604140ff879b04e2317c240888f18dd09c60ff810509661e6c138888f136109c60ff810509661e6c138888f8c0e4f423cdc79b18b2316c1008c5e89670bac08281ff02ca223c25986070cbe19649288635112a25fc07182b30ab21d9c4b1497f83fe0ea41cf82af057e10544978928912b181c92886590c6a197c24483a902c60e7c0b4816510320aec8b782af018200248d9488f83fe16041cb856f0c2602a413c8045272e013426e92370e9a1a5a259c1ff112a40fc25988a312524f8c44784ed12fd12ce44a8077096631ac63384eb189512ce44784b309d625fe06882111b8d258e641892f9aa6080c6b84819903203f2494cc6b189613b463b489592fe24a4637488f9972084465748798c760a9c8ea44b39b62084469e42eb820a0bac62a82eb03fe12cc13c82c110f21054697487983fe44f468382131a2d218643c896289670bac0ff84b3095e123c2e7879b8f3608341038d328f37355c1018d36896733fc1088d1685d704140ff83970966123c23b8895144a2184004806f00e60bac05482711362223c108879b054e4b7491c81a5057d223e0b18165197233cc64f818913de055c66b4861944a22542598477091e07fc44788a3125e1e6c1088860936336041088d3684e3084c138492f872e0e7c1d28613015209e4024892f03a226c41604a25912a12cc24781ff12fe02a413c8049058224bc247897f0c2607fc0e88397073e0e944d8c31522ba105a4bfc97f1ac2080c6a2497f8416084469949639b02082c6ab48958966123c08281ff18de225462d8209040a317c62c892f8c2609e496681d0912b12cc247810518de07fc0b2889500de01cc6258c510312193c510489588ee319c44788a310cb312c27a8c76896712cc43288949253316c1028c58912b05940de81ff01ca041449448658966330c0b281bd0ca205940de81ff01ca0ea41cf8d9b20ee)) (q (ReplayFast.packedGroup 6 0x178c2f486aca46b0fcc20b52298c76092435752238736105a844c6fb02324222910c573016e028a90dc7051f9148663819024a42b0f0c84c49658a3a2592904c4591cb547b616683469ecf0f0c2cc8f66a3ab065c0368198a38b0f3408a80bb02f946a6456905f18e50c7e378831285130c7c14451918d563cea8c6c8890d0945ee6c88de7041e35528b7c63f00de07e28a7c6310e2145062908582a0df0fb4639811f20dd44ce8998209040e389a899ceff04263872898c3eb25351d563af841685f70bec1d7428987c60c9c14487549c5f1ee44628e2e9d3b01bc0398e9c9a6734cc45c51258df604641a85121901a417c7cb5115876e1cea44dc35d080e203482f83e1113519be2c0866e9beb0f841ae8df4a22719c413250f583920c42878c11902b542960f28880a12f044c1884df5880637d4406509182a2065a844cb6520df41840c5454796ca151c0c5506786ce101a81fcd2f1a62201a7b3c73d21ae1daa164c56705913d962c2909284931ccc12483ae9daf04bc7b24ec380ca024a6bac0bf1ae91fce3f987dd03b60d6c1484ded8b320f0c6f681769b2f036c6cb4e11839a044c18b47f98dc61fe26f9c1b9062137b686b908c9bd3372c8ab429186620e341484dd7a38a002438b4dcb833202646ab4dc780e607e26dcc6f1062936d68838684821b043408a80229b63203c2034dad8a524582252c4a51aad367e1d18395075235c26cdc3a3072a0c4a6cbc0d90045364e18983151b0b01240e94bbf8cfa2efa6bec2cf004535e68ad83e9266935d62d181849ac306046b081829ae3430c93683ae96830f7c1ed8b409acb011495a4d618086031238ac5d90baa1c526abc1970332354e03680e09a930f3417c90889a8b011c2214d3f8b463cc426a81829a7b0e341494d3b85f20eba69bc813080534ce40984049a370fdc1d74d17808a4a7a67bc11f031533ce33d934299d70a1412282be8cd70b343354cdb879e0602067c05f019d335e1f59168999b0f9c96b4217842e4a8a2afc62327d912ae2af84aa997b19049704cb988c645ea651c05522492bae30a8aea8c070fac83740b18c0602c20aecca302b932c61b293328437086c9e14c95879e49f263fc3d5250d1fd610887f498f700c49754c77808e4852165c1af0595311e1df8c4698e70f9c708476b87861daa421c617108531be01c92f48b9f08842e742d780c60b5a635c617272d0df601b837c98cf012c9504c6384524b4a62fc0752615316e2128f6698b30fcc3cb42ff876e425a07ac2ff01e9143e30a850e98ab01349414a998796486a119c5a5153103be11980ee913301dc44c4c51809a44c2627c3f3270d312e2c4850b0b6d311e2cb9394974f060c0a080c496cb0fb43ab4b2b878616643d4906902ee49048464aff83ca4732575c43b0b464e12566d06320be062c1948756957f0f4c977497b8b1a16d24b2d14f031524fe2da91450ead223e1f091688acb126c2c78564910304c41fb834690cb06640de479b876e3cda3b5c59902f1192e347874e8afb00fc11580a883fb07f40cb40f581ea4c12272c05509c9143e02584428903123491444538072181421942ad8c1e491a138c5c70ebd086e23084671b2502c617681c480bb0b6434d402581620ab4637808f00ba00249ee80250bbe175430d821b0bee192c63d8cdb0901086e05882ad18de023c02e800927ba319c01285e305d6086c1388c6b157e31dc31b8c7f174e320a10dc04f0c361f34412887f0892194c2298c7709ea1a9462581df00de316a02ec0b1004a17541568c6f011e086c02e93bf27850176012821b0162319c02e861b05d609c43e688250892114c878886488a718ec31b8c5b18fe1c1c8a14271804a177c2ea82ad18de023c885912f0f3615f434a421b98d602c410d8c6680bb018c02e827118b5086e0b4816509d213ac63b8c4b0556039a058c025016218e463b839f0c7a31fc3208c5b07520e94038807518960abc6288351051e0cb43508bd28163009431e86411972009431c839f0c7a31fc32083a518a20d4405890f1189502c662d832d18ee0ea41cf8165019a0a3c1578b2a804b0ab46378c7318ee02c422a821b18c64f049ed841b0636312c2298c51004a31640d480390ed6220444784510a96143c63f488f80b20ab4637861d05d6023c0b18169001201dc0ab8c5b189e0a3c07581df0f9a44bc3b8857d012e311c26a80c89103009405882ad04364f6c63793c108a6314422a831b189631cc63b82eb07520e7c1d28c5f110201dc62d823d055e0d1c1478b649103317c10d80b1055a4f6c637845508a2152c38f8c7e8ed70ab46378c7b0ed61c8462f476b98f6086c631802518b200e40588455055a31bc9e093db0636312c2298c5100b217e46398c770c3a0bac3b5821d18b60a3c0ef87cd225e07141768157189d1dae10d802505d6055c63d8c5918c60e5c1d28c4f063212e629482ed16e500960588455055a31bc10d93c127b60c6c6258c6308a6314402c85f908360bac047816304f212e463d88810452055c054878b189e0094623852901d6025c5af8acd12f61dac05688170869220625c80b1055a086c9ed8c6f2782114c62884550636312c6398c7707520e7c1d2816518be220410a8c5b055e0d1c1478ccc9103023c13c8613072e0e9440c831503a112e604782790c2602c4156821b27b6) (q (ReplayFast.packedGroup 6 0x2902228c07508a1514632085f0a89f2ea48378bb2861f16949b9830f289d351626c8d44a89f0f443a85433a8662312a26d153080d006e00d800d0189512e2d28750a8930f848a45447a71e284a68dc1651a355116481850911f904360868180a88710a42f685e30e22154a93ec3b502f12f962c4858717c9391e1db927c8a3f147c72354418b12161c550543f827247b2783cf071e52084c712542da85a28325d3c5a521de02645d3520d8c1e483434c543d8c12183418952b78b16161c6124d3387c234ca8dfc3ef07e23d7a580c58d0b12161c58051418b12161c4e34f7f87a21bb43a84f498b42136a167c2cf074e0b448a04f459e8a28320fec63f237e07f27a2c9ef188e2862723c2cf256d326e54381a313f928b651681a313e12d162c5858d0b0e2c1a57acc9b011d2b165628b4515e92b160d081a3158935163088d44967f2cfc1b3835d16192b6e1da83b3076e2b6a718c06b007e024a134c269031538b601f8ec29a770c0469d4e2b9c62391c7168205042238aa723ce31042608247154e2d9c5a082c7a24e319c62391c100820d1c55391e7bf82031c8d38c67a78f49040e38c2a1dc6150de150e6036806f23d94e0e9c181a3034227ba5a7c58b0b122d3a67bccf714ed30862c58589184150de1e781631afb430c6be83aea86b15342ad5433907e16daa18c5e10baa1bc218fc1b1036e0c7a699c3b71a66445218fc5ef0bba0c7a132c2410dc61a0413250ab8f360edc855542f945a06845054b3f961e0d7c59f542da63e288aa15c35d163950a631391e8a84f0f7489b92c516510cc61f18330a84b162c2c485871875508e1ef87b0a8430c543678db9a53e36e2a0fc3b3076e293a3fcc3b70ff14c6e1f0931aa83b17b42ed86f68faf4c943eb8602a8371fa417952eba5d6230aa0cc6e71999505e33f80ad04c547268bc862f23911eae37387aaa82b180c8668cf2a827433439e5411858a4fc2a07c13503de0d32620c6f90b9a05f2605c6170de5301e6038c411815301e3728c06936300b44d840dda7d603742f8540d8176043c0be52cd80164b329fdc14d032d4b4e005800901bd0376589801f01b946e61f3870d25a646e419848578776215a9e6d37302124fec9c548578b26215a69ec1db06be34f4198512181c2064a84ac0cd271541ce890840082ff168c087817e825704ac9e64e97876e0d5484f9095115d1cae74b872a852b41cc14a540ba3524272a04c11f25e51ed6162835707d61c3408f83310f6a063a905c35707d6482a6bac3d31ae9501e1f392d2980f1b8c60347d983763bea39cc7d9082d094e1dc825305ce0b6c39c54058f960e3c3a55403814a43baa00c2a527154ffe1d882f2a7fb19f417f417f817a05fa9fdc1411b2d4fe613f82bca7ef0ec420253f3876e1cf236ac63d0da912962b984a4a7e309041dc8772a11316b42c14c3f87ea07941f68aff21120d221b8c3ef06e2105a61ecbbf187e2f2433f8c42977f30f433d8bbe987b30f45e3464b87aa192a9e1c3d5075d42669e19098a7df185437b53ed8c261a423d5c3bb0f564f029f5c01d002e0372323c6470d894f8e3838726802b006c00a80e098831b9c620533b85aa0d22178c2c505e142fe1f090be866b0f9c99d8334a7c3146479853dfa70e1c4a9eec3b1279d4f6e1da8404a1d343a44064d37a78a34da3d5c1030f554f3e1f093cea7b3418c82f818d26be03349ec521b86ba486a9ecc69d055d4f5e08186e705e54f5631985f0a7a7147429653cf86c6100a9e2c3c327894f361698afea797076414953c7871a0b6c12f52f387ce4bca39cc80911721ce288cc60f223138e69c581311c7222021c4c60d03a90a6614e8628852b0a641c48294a78b1ea4834909905d242329e1c2ed21194f061dd8593020605da67bc3e519ed4efe3d48176a54f013495353b380ca03823d5c7ab05e54ec602292bea75f007400780c2a5074a0c40653ab87c241c29d4c5fb038938761bc8e1ca74b012c188539f87a200443769397862a01241895395802600240625097803e004406041c98392425a9c2c3ed03152b361f68acca687193c666533580763d6a0c6c3ed03194cce327835f19994c2e38290d2a1d30f8487452fba7160a9444052ef879e4bba97ad2e1007e0c42977c11101a6455a976c64f1e6e1b8c3dd4c3d8d0230f28cbc24b0172465a1ffc3db07fd229e30786928ff71fec45352eb91261b02974d1dd0e7140269af83ed20114b86188929f03a54b5e3098692a5a71c343ad50a58bbe1a4a70ec2cd2149386e7138e1d040a386a966c00901c14b2e36d88748cc31b3c33086f0a1eb1f7c29e4115879e045487a52c587661012959c6fb0e454ac63518deaa547433489840d3a53e034c18852a1a0d23cda2a3c3ed20c6417c2a3529f8622185c18a473f906a211c26085630a5509961e0826523ba1cfa68dc2cd1a3535e61208d789b270c4c3098d92a50f0f0479b5283a0be2d92875c61321d549f61f08404a4db417c7cbc3eb1f2d44ce35183eb226545be25a8c6e852f0fac3518296a2670a5c3f088c30c05437e31e87109dfb1a8c86f4d798d4a35e22a0c7070a3a047c2a04e3f8c7e1c4271cd16f069538ae71c8e2b041e38fa70fd1331c3e3bf41058f0892cb1c1c4b252498c8a08f2923c767221949062d290ef04fe1d4291dc135255d48e61f1907aa46f) (ReplayFast.packedGroup 6 0x22f645e919ea7733bd4115822d18e14ed62a7870ea7471ccc398842527a94d5602282770e2d3bd60e380030e621cbc38f872129623bd296bc7330afe0eb42ba856d1b4e365421286d4a3d321946864ef58e621cbc7018e070a9e214c3878df90c7a36fc27482711ba1363e2748df899db1cc43fec72f0de111e602693b8838f000c0e38d7708f235ec03a854d08e2447a321c72f0e3650c46c6447988f208b46c14479845631846ac81ff0ffa1184399872f08f2157c3218d8688f3118423c47fda95e361c35f8d911afe072e3978270838f35641158c6103fe071c6bd862d08b608b46c187fd0bf208ac630845b0c5a00b402a81ff260e1cbca578d870d7e36446bf85c70eca0ad435941c78e661cc40d88425038e360c30693d4838f3564001822b18c2071c6c7862b084a07fc23381cb0c721ff66c592d71d4e1ae4a578d8683971ccc39881b10be2072c8f441c78e62154431e870e800708ac0ff83a1074e0d1c116800318c235646c186230ffa363c67681c71aee4b5c3988ea7295e435477a8d86a5af0154901c88323f61f220e3c22b18c208b46c18ced03fe071c23cc4791105071ea5386371b1615d40d884230ada1ccc2bf83ad0c321b546bd804d045631841168d8319da07fc398872f25ae363490181c718154b5e31185f709d2194c6bf86b9276a361a901cc5107321cbc1d39391284133b623384611aee35ec31e94a68ffb08ac0018c611ab20154676822d1b0607fc90187d123f61ff496b845508ce1f146bb52d78e3636349c88f63199d47a6398872f0e36302c6c647fd845a000c6c18d5903fe33b490187cd221608ac630827904ee361c64987fd1aee33e42fa8d5919da480c35a887d0df6188ca60865323423bd635c8d8a8ffb009c2fa93a286d312f48ba4003845a08ac0ff800325ae52fc6b18cf500aa18ac92987d123f6532c6ce802d01061154a4e836905b21ff4a62935529451ff6004804919b23bd48f44369a4a61f3c3fe83270e5e0da41fd87611bcd532e11687310e5e1864a64c71d0de23782a62c22d1ac601540ff82771942009c03e54bf8e3e000aa57c7330e5e190a8d0c73323414b5e116822b0e3e31c267dc7330e5e1ae463a864384f24b5a001c22d074e0e841a3822b03fe1cc4001864321be3202321c7310c86437c6b7464380aa190c31e8de519f648cc3e891fb0f92369c0428cf988aa1f123e4c4670545190e21287330e6206c42f886170c861f24a5f46438e621f246f24003845a0e9c1d08347045607fc32194a70006527467c922d88c2119c6ca4cf984565314634400382461cc400187111901000e916800319f148b6398871119f5000e1928003102a48cc6d940038e621f3c3e891e523f6000c0418535005a1c646d34cf98e6252ba321c22b024608b41d383a1068e07fc30d86431ac631746ae8d6f08c233e43c39171245933e623080848c8708ac11681ff0c8618dc6f28c8119f63704230923308f21f42321c22b024608b41d383a1068e190ca64832519ea1754398872f0e421bc467c54c98c3608b411581ff03c21f3c3e891e523f620a43898535299236cc6788c690006115423387c51b295326115844908aa531423094c78f8a5272a62c455045631c422c87c518c92f3e3818bcea98736ac22d8c8493531c0c4d454c19ab233b46bd88631b1d453e398914ea93f527c6c794bf8e42380aa4fc71f293d52f66e994bb8e3e35faa5cc71f1aed52de9c18a1f151e067450254b59b221c7c70542598a9a0962a59d4b308ba118c6ca54b39b5e11646cc54b18c2e1bc2a57c7111add52b64328d04a95718e435b54a98baa1c3aa53c7330e6206c421186190be1529630b94a38e3a3782a50c7211bdd527e38d8d8ca93b36cc6ce845b18e151fe1e5947e843301a401f82190125526e9b48116912b142c33d8894a933526455e8681154d526633f867d1551525e1e4817c8f1b188c3c64ef19c3608441058ef09c5f0fac717915aa8f70f842c5947aa92b161c2da54938d4645226bcc0d51af152460cb81bc87ff0d741ff548f8b520fcc0cb548d805a17f4219542fa85e28da9d8c30727613b3e17282e71d9d522e8418814a91308b46b2454580561512a43c27718a9359613b8d64a67f0fc499f519f8c5a467aa19d43317c130e62db914516c92e8625e825d17412f0e5e186811871521654e8509154d520e2868a94844f00f4113548187961d2aa3fc75d0e9951f62cc85b321fe4232a3dc3b70b6a24fc434887320d2204c88a871d08050e1637185950a3a45444338869108e41a4295873b0e6e0e142588804a8f3224c4365477888e14f2a3ac3e1218d51ce2d78766a8e318cc8f553cf8b72454c9e7546f8b1a161c500546d8a0e281a874c703076243a49e7546b876251a61b1931aa8cf16bca32c7670c9546ee12091bb0c054c0e84f86e926054e76037939c831f0fb40c7546387d624faa30c1cf03a200242ea925aa8bf204c203524187aa4902095c375025551761e49234816300d4058545b80560342121c20b048509ee105827aa69716749a54c918c1e3242819c3e720654d061f39340a6b70ee49ad48958b1622529b0c07526c1499e1f09266a28f451c2da44518a9a1142a2cc3c10e7505e61df8178889b06cc2265457a71e2ea228fc10b0a3d251649b86e31289435e86b931ea8ab03ec0ad5453a63e)))) (q (q (ReplayFast.packedGroup 6 0xe9c0d88ce1062a2e0c0ea8011007e17c424b84e90c5e337a5b8c00307321cbc1d386130c2e4a7c66e8ce1096a2e2c5c786e916e1209e318810c83c7209c90781e303962dca277c4ef10092dce3908d90904f521c6788de51b3a483c0f181210e6215d41d083a716e61754309870f0e22376429a854f063a33d41a3882718e212446d64827904e52ac6ee4827805a0184300841d024218943318449104a209c414910b23ca10cc09280050dba21725b9d48719e237940f18d9d241e000c399857f0e6215b40d88b730092074c85d863f0be252bc68b8dd909c6328492984bd139142ee6c181211ac642ec0aa8c70a177018c016820721761ad440a814b19e92dce6c18d9d0db2000c399873107320e9c0d8831519b207541748529002200fc5b985f118e218fc1038d62888345d428e849b0b1e11027b1c0571ec5483e398872f2962483a9dbd4911a614a9e30b8cec83c7009c0f1920f8396381a0f1d48703c633a60e58e0a99971cc431f93b6867b0564a5341e399e20484399873102ae535431092a70e1e1c4429a854f063a0cf4665806303c6467c357882b050e532a665cd5b199633a41be8061241d4a9e0e5863f1ae618dc013812119e2072c0ab94d503c60c743898535254e467a0f1c0270396535c0f152a7a54e2092a6bd2a70f99078e03186210396535c0f152a7a2164a9aa6bc6ab1bfd53566ce8cd906fa205c35a917129ae186c31f86371ac63774031919f0a6a535438954d78e621c3c3888535067a467c6b154a7a94e194aa6ac31d0d56078a5c1cb8917061ba45b754d3a5763672a43c1cb290d53066b186fb07420e9c6c18349040e0c9c5be54ab8e66469aa43ccf1290e379aa53cc85041635caa43c6fb232a009ca5a52a79c0e36aca558ce4a50b012494252538ce215fc2b6872f04ee138c7a6522d839637da8cacde70e36381a4f0c6a113c133c62478cf0a30f081c9294f4d924a19ec4814cf199e21452656cd2109ea32b267dc1cb1b8904867a681208cb718bc32d4cf1800615fc2b694af1aca138a677c72f0ebd190e001857f0ada13743c584da824333bc0908643298133be090864308aa1f143e7d22d18d211646324389a30e31b42308dae8243190c001803f19f604841c487cf1b6601a40338cf1290e35723e7c00302424a9c01f838903aa184c0e783a119f601942ba8067033601a42bf856d04ee138c3e784591bb232ec67a8ca1097a465468c47cf87420e9c6ce8d5b19de05643e78d768243190c09094a71e9a36caa53ccfb00ce190c67880691aba000ca43c3a1074e1f3c0ac8d7a8f9f0d4c1048325068e28aa090ccfb0742019c0348003074e048422c948706a60d1ca6994a707320e9c3e78ceea9a70e641d38d5b0f9f05543e754a7864a0824515548787320e9c0ac81551aee1f3e9038314824333ec032806700d2013c32180031e9a32ec6b18cf5290e0a1c09081591b050486316832503c61f3c8f28d19031204840aa8cd8a90f33d46b183a10aea1ccc1d3857b290e1abc15f863706ee0d446f285531b0614ec1938a7ea90f32ec27a8ddc9e9b1154001865e99f700fc22a800301251a9e6d98d9d08ae3722321c4550006190c7188cfa8c871a9c9d184550c8636747a694a70967000c2bf856d0966521c27054a78c864e8c138c72f04e2379a321c6a708d21cbc9dc94a729a61c7c38d8643004e37441388e06a9a715d421281b10ada1ccc2bf83ad0c321b543978dd304e2382a9dcc73125764ee46d352bb8e3e1c6c6bb80271b491a1633186b90d0933ee3538cf918c9314e38f8c608d4f1a9c23381b12576514422a846329a631743988733084a17c431c8c790aea15b42bf83ad0daa3204636800307420e9c8848c5306a20cb467d865116f9534e0018e30a5771a9c2338455257553463908d7ea577185c30985d50bf2106c18d92bb009e01d403b806b18a6317463a8c7d189a188c8d08c790cc60a3c2e994cfa97e32022e9c1ab0d960cb42e994cb8fa6078a353c00327461a9c63884551c614e8e0d8860d27451a9e232841b08aa000c6e494cb004e52fc6f08de50c021b2c8848cf500a6533c9398d63065a18ac8d086a700e2447c2aa85188d4f32ec6b181ab1bba0a3c0f187cd0d4e1aa2a67d4bf07420e9ca66d07706a1532e22a91091b06000c39883a10e5e0e9c9cd834721be379438e94b11bc14e6e939939b1131532602987c89a4b34943908d089b5b524468c4ccf9b0635dc6c68ccf0d7e36b2a63c02d248951463998731084a5142001c215000553162a7927f8e6249fa001c229000535be0138d6d297e1c6c6b754bf8e624ee286fc73121bd52ae22c837ca94b009c63e53b98c7a152c387524d8bf2119c9264ef58e3637f22a8c7332955009e398872f004d071e398872f1b821c6c6df8027860e302a001c22d1dea071c00187330e6206c401393b9084a17c430b8de1294a154438754a58e3a37929dcc22d1dea009ca538d63038e08ac0ff8db3293a04346f294a5297d0436398870f0e2214d418e88bc804f4ee477a822d1ac6015400181ff0c36178c2ea94bf0c7a18dc2a78713063a07843e891fb021a3284013822b03fe0204a60c455298d04366ee8db3008a09dc0eb810d09ea32ea086c277008a0e642b681b100da026408691d2a97f3bd411681c71bca1cc439794c8a9471c0c70553d58e06) (ReplayFast.packedGroup 6 0x38c2111cda10c26078e95d92d680ff00046d793a31b9201fc0008daf2746372421287330afe0eb42ba856d0362185c36a8027297901fe6e8871b297e374a000c00303c6190c03f8b730dfe000464e804503a64d5465b84f521b2373a000c1e30c860004111807f067a37241178dd116e61bfc6e68621083a048400189770b9a0c14a6849778bf20da440f84bd1ba21cbc66a8529177a270c61d86770db6217237fc2510446078c03f833d1b9217e40908dcd0dfe373c33186b904ee327425e88bd9b6a0da237fc07f03c60cf46e480010e66469c6af820b041231b40ac8d7e845f17e409080030e66185c5b98d171b9a327425e83691036222437f82510d0a373c8d38d5f0416082411746ff8c2e000c0e98c6b007e35fc1098c6c845f31b41178d7e867b078c321860d16e2183403f822303c6048400187330e6206c46e6833d1b9e189433188bd0be218c431a8dd31abe1bfc6b28c9c8dff06ac2fe841d06d2205c8b888750dfe467a45ec07f03c6373419e8dcf0cc6088c2fe860d0242000c00892b504a2345c64e84bd06d2206c350918c867b1ccc8d7407f8e6601fc8d78223067a12d425b81e30c862dcc652935509d632fa19ec07f067a4674429c4eb19750cf603f81e30c86111409080030e661cc41cc872f074e214c6148497007e0cf415581590d5e17540aa8db903a90cf60f184450242190c4298c29092e00fc03f80030e5e1acc86c8d1703a613ac1598c870ec20cf2429c07f2956078c3218b7300021cbc35f8d671bee08244308d86867b1ccc03f91a7044622c440b910b22e221fc09087311ae6467c29a833d10a652d219ec2230bf21884090833c8f27190c5b9407f89d2078c11186430f2637743068b731bd612d42fe81210006345c653803306d2206c41087950f2222f463c805700fd22f6001860d1a2e329c2bf85750ada15ec0778251117a330404b80b2917b000c24a8e2c8f27088c27481e30c862dcc6f584b50d7e2a9a384c277039e424c063422383c6190c399872f044636743068977044636740f18d990e661c2435d91af1b451c260f18d990e12088c6ce860d03c6366432187330e6206c431785f10f26325c25d89c88f27000c1118d651b39088e0f18d990002000c2ba83a109d213ac6d18cb3024e356c104820b1aee31949fd87928003000400188bd192e088c668804903c6190c67048bd800222f46ce80030446334402481e31b32190c0548da1097633c245ec00103c6190c399872f0c1a22f44bbc6911b41088e0f180010c861ccc397822327da3682111c1e300023664321812100061cbc1118b8917021a0425d8b5d04ee325a111c001117a3674310812103c63664222849712ee175430b89791b4e088c0868d5a844736946ce80fb04461c846674979800222f4a694977917a00046ce89772576369a4bbc00103c636643998731036225dc2f886370e1125de0f180011b32190c00189790976345c64b48bd8002078c32180030e661cc439781b10c1a22f46d386310be2260c4bc867b130122f60018121000218349e887050e0622f46ad470989d2368a000c1e30c86107409080030e661cc439781b1000200dc62285fd0e1218345c184b5171e25e44bb91750be2205c30d862f0c622e3435d86731bfa1bf443a4b838e121834622800103c6190c0018ced0e5e37442948b83172a19ec5c94709988a000401b81e30c860484001872f0e12185c654862119be37442948b95171619ec8b04cdfa48a43cc66f4ca99b92378425a852917151c2662285fd000200dc0f18643083a048400187330e621cbc0d88ca91b9212d45c7897912ee45d45c686730be2205c35d861b0d6a377443a91990c6e358c6f28709228532a662281e30c86000c65484b519e31afc5c64ca98c4231142fe8001006e078c321841d0242000c39987310e5e06c468b8ca9193a1ae425e83691b9e2e3c4bc8977102e19cc2f888750c6e1bf46e94ca98bfa1884329887f221649141b48c9c988b078c32187330e5e31149f68dcc988b00040f18643254e32a46788b73188a3762678c003096e2e2c2948def1b1e49446f04ca983c6190c9538001000632a425b8b8b0a5252bc6f74ca98002078c32192a70c4204840018ca90a522e2c280916099bf188435f8ea69953000c6f7878b19512dc6399872f0d2100060008b710092078c321800319be3274670c277039e04440634cdf8002078c3218b7116e6373400192df1ba21cbc25e8b83971e1b8c5c5436980660da25b9c7330e5e4fb2000cb71000212d425b8b8316e5311630680031a2e32925c1c0490006183468b8003015232925b9c4b7096a000c96f8b731706000c96f878b1b0e52846ec4b83992632a43908ca096e7000c96f81e3088a04843979285060a184c6f78b73170500065b881e30c861114090800317022e2c000931516e7054c24b400183c6190c001872f171e1b8c5b8800303c6190c3978b8f0b22048496f8733188a2dcc6f0800127da37ba000c5f90c421afc329887f10fa442c8b892450002139c224851d2582428a5b9cd8d000625e4399873107420e9c0d8860d0be218d431883491ada380c1938b7696e3078c321800319aa2dcc5b88b8b00061cbc5c7802723092dce00184b5096e33743c58c8896e3078c3218cd516e21cc439786f103c63354222812100061ccc39883990e5e)) (q (ReplayFast.packedGroup 6 0x1664881876a889711ec22589171212190e371947c8897190c22584230b7e17146868d0b214d190e2118f12899b178c2f6870e88f711ec26684230c86275c361cd0d1e36342c35bc5c30b7a429a321c7350bb617b437884230dc63c5a266c4ff0d6d11ee266864308f6275c35bc5990b6a21a427e84230f521dac052906927ce19c426f890288f713f423d89c68c8723f425988690ab216642da89168c2f0f84201447b8b3611ea2a8c4ff1205133625b84b51ecd12ce3d49069242a14a484644938b8e34bc2e385bb0b8234c4853447b884e108c37784dd0ce202947b3444b88463c6a219cb1301c10eb623485f9005a45d48c7830686d3124c32f433986722212196c5d50bbe1a52183c05108d202020e3c053038d0aae02b802b0999088e2fd8652838f00ac106808282430f0433e858b0e7903be82293de816717f41b4407f8d86112a013c0390865000e2ce947e80030004956800109664a3a000c003036201fc00093a3004e0cdc320807728a2185c45182a5222e152c15580b31bf213b466240b3816613b477a40b38e36331a013c0ef00024e8c059807f024206c40e38d9d1ac600b42fe84b5035601548ba881710421e4404082071b06009c6f083071bba0aac3138222860f109439987310c7243642f842ab997613b46ee42239b3a17f420d81e31bba198c43a86cb297e37920f1c2ab0aa1071e0e393b90001071e03f80ef0d7e00040598121298e442c43f855f038e084c6b78d58838f03bc03f86bf096a13f43218003171903be00093a3084a02cc03f812100061ccc39881b101de0cb46d08dd9005a12dc6528045038e37ac31c85f10c2e37bc0f18d670416015413b81cf01021e24885837d0e4233741828d8683c70cb400081c71bd6000c03b88a2838f0cb400093a31bb206c40f181c71acd078e196807f01de368425b8ca500024e8c6ec80b3005a13f4321812104164b649aa8cbe81df01fc27e864301de2dcc6d040ef80024e8c03f84fd0c86078c059802d00fe458c40b86b5065a03bc00080b30446359c311805503c20c7438290df0129088e00081b1038f514430b83ac81df0004059807f09fa190c1098b731b0e009c1d6400180fe13f4321800101de2dcc6db40ef800236540778db30bf201fc27e80b300f6125c20d86430242000c399872f096a531c61589b51702205c109820b1af6357401391a71b7e36ec331861d259503be05980011b2a00b403f8121000618341968db70bfa12d48ba881b111203bc12881c722f236ea0e3c6bb24c903be0008d9500fe0cb46db84b5016600b409085fd22ea205c35a860d0836000c3998731036214e495a80110be218c431a86ff1b8235746df9187060e35ea059c0b300024e8c63480ef04a23654306807f09fa190c09080030e6606c45b98d171b6e32642fe84b506d2206c44481c70d7611ea0e3c7330e6249946dd862f139217c2059c07f0002000c39981c71b2a31a46d985f9007e0cb46db84b50d7e088c64c80331162206c44487950daa07540e785d504a202cc93280971b7632d415586b68dab1cc41cc872f074e05640aa8db8844700fc03f84fd0c86000c2b68708838f01fc27e8643038e1b541118b7318e90cb603f84fd0f25088e00081b1044601fc27e86430242000c2ba83a1074e11fc1a7878d0f4a053ca489273096e339c60a8d05065a34aa3d2c121000615d41d0847f029e524468e878b19191b560e3807f09fa190c0f1cb731bb1071e09081c703c61b546ee8575074211fc25188651a311b56090857507421b546d1847f094647a236ac00307420e9c36a92730f1b0d3c0a7815906951b5603f84b509fa190c09080030daa35ac23f8b81041205646c546d580fe12d4090857507421b5423f84a329591b5603f84fd0c86048400186d5041211fc5c046d5824215d41d0847f094621940ac8d0883c7071c21287330e6206c46388c790c7217c430b8c7d0e36533a0e3c07f0006198c35d81c718e231942fa861d096a078c6248cb91162205c40d88890d0613b462686d518ba0a9419b46d598ca106c0d5820910ea318436d94a483c701fc27e864326aa13b462641c7838e1b5401f800303a609dc00081b103c600fc00181d304a217d403f84b50d0a222c40f88b1248a00dc0aa8c888dab00fc03f86bb0cc604840018d9d0bfa12d40e381d31a2e094445e8ca0838f01ac2ea87a480ff01fc0e386d48dff186c31786310c6a36ec6e08d5d0cc61b2c0d5887484e31cbc43041c7838e4e8c138807e838f01fc0e386d5800233ea0e3c1c700fe46840e58dfe867b082c02a878c838f01fc3e481c70dfe0cf435c8121000625dc36a910b08ee25e41098b8692f30cf42fa81210aea0e846bb802d06d2258c64984a926aa219468446d58c3a1ae42fa812110fe194c2af82130daa35624bbcc610e424a9c63e47c9838e1f24a5f8ce88f93009c32281cb2329071e37f833d0d7217d400081211b2a31a43e48977221621fc2af8d5d1996071a4bbc12100060da464c827727621be46df830506fa334a3e4c02d0c3a1ae42fa81211af6084c753887f1106442c8fd836912c632642549355196a01443e446ff80021bfc248803f0d3a048400183ab074208647618d5d196a0abc1478a568dff000c11746d58c8201dc23b911a88f746bc6dd43ad9bde1c6ca5f8094867b52bc916422f88f6) (q (ReplayFast.packedGroup 6 0x170c2e389810d2210541e383ab00020a14061818102aa000421284231c561f3c24b8974804b48dc01285c10b3616742f485db0d22112c48e402581ce009403f8a99061224c2073c5e30bb619642ac821b0b4e254c4d485e30bda1c3c073802500fe218400c8011037a024c2118c5d189a117c22b845d1ca1254e03f800307960fbc4c1841681cf086c2d3807f0006039c4a9898386d650724a9c5e30bda1c3c4d48f4281cf086c2d3807f079621842f185ed082e0fc41f787191352006400f80e7246e10947928f3b128b13d475149318bd2176c15b8c870d29086e2e4802580fe2a6433883cb10c21cbc27e85bb214e0e7c20b84930ab212bc0de8159084a108c012821b12a501fe91b85e30bb617b42aa85590e1e1bc432b807f0b7616a44a28c8d03790c262f485db079206044c1830912621a42184ccb513b6169c43085db0bda000c184933107de178c38c8cb2996b17a42ed85ed07e20acc99886930612000a4c1c3c9030214942ed80110bda007c4c1891d0032007c0708c590d4232dc65a88e4996f48dc75d4cb581aa23524c1c3f105664cc4062830913061712659c9a90032007c0739237084a412c80a84f51d7932a60ab9330994f433498f4ca58e06499a4c1c5bb00ff01fc4c14c8d884632346448159138522164428861124a411448488ef0dc60d748734ca192d61d6264cc5670aa5273672c89cd1cc1325ea09935e93db0f7c96249c3938627b481e871d1f7127b638d87211f91270e7e3904d0e3e40ea377c9c30ddd273622c8e74931b409c464c8c913da263433f89cc9927068c47a49a98e0a26a2646c42508463f7c7ff8459203d32269bf93768f9f1f3ca4e4c49989223d2643c5e90bb6109c211909709ba137c2d086929327233c0cf88d48f231e4421284231e263c7422c8f28930b264c4b781bb130931f6283891c926f16342c38936883310644924c79923a143447e4c65a90a142ca414c4d884a108c626938108b231862308e4e98bb10942118fd11cbe119c8024c4d884a108c7e5869f1fe931260d088d48807454c2014c4589fe16da61dd15f21d930a60b185a3214d30561b58416972710942d581330286510a5c7c593171b1b9c8514b8b82ee1ea4407861697070f5c0c249c9878a27225b9c3d106292dc637190a896bb1c141af81db1f05279e38190cb16c9277e1de92aa93b71cbc0b185a5214d270e37189c293af3f7c25e8e9093930b341b58314935f0b341b5899b87de0d1a356c4ff20fd0e5e1f5914680ff108c35690a71b5210946e1839702c60e7c0b2899b135e05540ab8c83082e34bc22d807f138f15640de49af884636a41cb8163074a059418a8ce306ee14a449b8d2f135e06744ad499b8d5a429c1cb874d084636a44cd8ce30a52277c4e1c6e5132d266e0b180210022045a356c3a7073200044e1899b000235542118dab0d5a33924cdc0011aaa10946e283a1084605540a581572986364469882e72922155c4cd49c38632055c18949b58bc617b44e9899f8e1e528a4cdc5e30bda1c3ca51899a9307109c2148e051c0e160a4c0c5e90bb6109c21184db09ba09fc3494979a0d2427a4bbc75712d745142d945658f5e15924a2c4b312d6279c3818f2f1e7613b481249358d5e4ac2430c59d0e5e109c214886092634154349444b92063d34280844a90c3059443048c991922724340898a919319ec33e8988917b0b14a04488b8e5e1d82442c8cf033a2352430c5a90b051f261fc93868f1b09743c647a58ace06023cac62725851e3625e89888e13350c29646ef93be1b9c4cf46ad8a520bb44cb45bf923a249433e88de8a931cd43af44b388321cd425985490ab210d42f485e3126226fc2cf86ef0b7e1ab437fc6a11e591bbe4df85e90bc6109435686a11e4116fe21a89bf084e10a437785bf0b051bbe2d486cb92aa13ac27490088d873cbc300c4e91e4917162cd86ee8a9310d42a488fc8b7f17a42f185c48a931cd420c84b30bd2178c2888549126a27242cf85bf0b8b1ab43508d208a931cd420c84b30a2217a42ed86910a9219ec48e45bf8bd2178c35684250032109c214801f0b7e160c7938f3d0b5213d406f8ea48a933ce468e85be8967058c2ed85ed128a1bc46914435884a12ca20cc425083210d4259c4b30b8a15246878457092517162128d1108b21bfc68c45498d6e15222dfc427085216fc2e285828a931c2424944b388461b0a21ac419084a108c3c686ff086a3c4478a84611c42245c2dc886920d242340ac87211e0510d63c68435014a1b2a21ac4190a9211643c686ff08b6389c0ac8f090e6a3a1c019879502aa053c75f8ed301d610d443485b9122d10d625993c5221e41a4259908d0c0210d23cac5e90bb612a425e86911e65152620c86ff084a3c7c2338e230a92056478245498e6a176c2f686f10f2913362a484cc8f2b106421286ff1e3e1c847914793a10644fa3c6c4190f1a1e4621284230f223c4422e8f148f23115c2318f1e8f1b1bfc20c4709884a108c78d84571e4d1bfe22a86d58bc6176c32b469f88ce4822339c3632731191e86b8c4688f70dbca1f41af835a06bc3b944198832245c23d84938926344c68a86b71e61112e3509020883311ec2cc85b7089611ec434886d0f5241a425988930ed642349f380b30c02205c4ed867313b6232420c86db10ea1a7c32346cb922e) (ReplayFast.packedGroup 6 0x21b441888690f52219c82f914702c20044382821b0bda24b44d0801920a2133428184f309ea1c7c402852308d5086e3a18617086a245c49b83e10b6a219c82f85db04351b2e7cb906122b5178e01080110c2e0f8421a89170e86178c4dc89950b0e0ec48a3942309da4f3a2f1c8eb086a245c30b874307621f3a010c5ad0022185c1f08435122e00843a1895512b6161ca4a893f10ce1bec2f1905f0272140c7cb89470bda252c1d893ce8bdb0dbc95e45ad802210d42ad4493886a245c30b8be1118a20fc008874318f216e2008c4930bda10d448b858700221d9c0108557126e26d42d68c288bdb10d48a089168bc70084382894e8927185c1f08435122e1d0c2ab85b5228e219c82f86171c96278221ac5e30bda1554387855900421d0c91b8425086a124c4aa89bb0e06409436584ed20191f3e28193ce8f2316d4433878da0be392a3bac8130ddf0ed41ff44b387ee04c41b78774804300842598917126e1d0c5c985b510ce417c30b86ef1c9624ea377c917126e185c1f087430bb716d4439881327b500862ed93510966507401082328bb712cc5c980110e86178c2ed85ed0e1e1d8c3788f431e8226a437782cd06de3252259c7430ab212cc430843513811d0e2f185ed0e86058c3c685550b3e4de4a0e870f0f2241142d488611352429c3778e028f23185c3c6874326f215543c889d328d6265a3c8c78d0aaa243c3c8861707be1e342ac81bd0a3a1c0c94d88c121f651da3c8c78d0e864de42aa861712b62584652894a8f1b245c30b874307c200446248b93121e2424381929b24ce22fc475906926a21e6c492474380221d0c48b8c93119d1d0e44286168dab212441b46b78e0613be28e85870b66219c82f884f0eae1d4c29e838b09dd1a46371859111ed197605282628c2f004447a45e98df642822e2c58d0b6a454c26645bf87d61aac8a345518a1a1132266c3b50c2d123e7928f3b086713a47974423841a26c2010c7670023008448b891d0022240c2c484330846123a008c433123a0044010891720aa51bc159848f91ca11364b586028867008463e8916803f0fbc00f442786d644e2211c2b3002110661f5949286133c0479d828f1d4503164b58df080ff16cc8a29158804b0dfc838401f86d61dd200ccdf11349004603f85e300320314008830903f100460628c4f0bc617b4008870f083100460628c4f0022176c03f81d3004a008400f891709fa156c248848f1c5625bc4be8df1024745148a8401f86ee009400885db00fe074c2f185ed018a313c38c89a908665074010891707e613f4212815902ae0544848855b0246159c22a801f0dde0f2c9b98751126e19c42d9886710da417c44984270d8e193c46c401f884a0064211801f1cfe3fbc8088f771f3600b410192e488670544909441986e604c41a643098bc60064a00925a818b01fc0128021122e03144c9830911b2245c4c985e30bb6196400881d3003247840498917132612448f0430980fe0dcc1bb84150bc617b438880110bb6074c77d8f430e0a261203fc07f018b03141e48021122e1d7c0d285bf061103161e480250022007c87785a526a2031426a941d0ea101fe20c83cb003e17a415a824f004a13f403f8021122e10cc0b283f3075e0b0c46f88cf11ca24740af83bf08970fac8dd4433886623541f488e48833008448b802506f61064627844a8833264c20c444b8ebe178c2ed85ed0e1e156c24786f1138510ce4c9946f11ca524c48e44198832233a213cdf11355039e8af8120804b039c012807f004217a42f185db084a17b4211801f190e168c1e48c290302155c0a58155092e196415a8433242616b2184c9251212433c477421b9f2e24aa073c8fd04361b540738c4c843700946438155249d039e0108503122d032687f9150804b008448b8025288a00942f185db01ce197407382390846032410d8fd7084a3fdc0128e6508b623f210dc5e901fa039e2f485db0d2a0324012842508463fdc7eb901708b223f2064c0250042245c00c8011003e039c46480c9189a086c15a80c5029e43bc3c8899307e6448210dc0e7004a032400c801101263132073c0250da903264c389b70cfe26fa012c5db084a004421180e70436125c01280d10456074a012c5e90bb61a540738309004a086c07392370192109c80c844b0d42262a225c011003e09740628e8c884f032407392370022007c213844d04ba112a226d23708463f64008801f131212f4225c0c51d1d109e06486b9123903262f485db0d2a039c10d9017011e0c2403f80c920461d0c85384151f561c7c26680948613039c010875f0611032639084151f5500960088423003e4c8c81380c913ae009474843098bd2176c34a898c8437176c2f1865901ce0ad448188df123a23940aec67f19ad039e0108551122d030e6568d1080ff030c03f872f0bd2176c349922c81871cbc2df407f8e5e17a42ed856d0846109c03f869309b501fe91b84250e5e008448b85e90bb61a6403f8011003e031400084230aa203446cc878d1939009612e8988804348dc2f485db084a00943ae85c30b7a171c01086930b8a232404790a700ff36dc6f584e91b99008621280250b8e170c3ae85e90bc6176c008842313020adc348865900421adc8da8af502ba15644db4021856600640108011003e0adc22680250bc6176c32c875d0bd2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x19c0278dc5007a15d42bd8e0b038e3214230806d19fa154c29d8863170a08746b9406d809e37140e38c8508c2382c033806d1ae6039418e93d481cb013c6e284610002355401586210bf603949ea870703c64eec8b9916a83c70944322919508c200046aa802b0c4217ec20e81a90e5e1c1c38093bb104a44bc35481c50cee0b6488c8df681cb1cbc3828c1880db013c6e2803d06760874230870516e9019e01e80011aaa08440cd404f80023554033806d1bce0814027406d80ce089c67281ff297e382c0008d5507320e841d3863323ea381c18c82ed25aa36ac29492570e0a53345f9406780221ccc398806d00ce379c319860b0be2003c938406780da52fc705864501ca019c6ea8469190a481c8ca406780da00046aa85fb00ce33940f187c3111252fc70591a11bfe07cc26881ed195507ce3228799232907b60008d550bf612a42678df704ba1a12033c0011aaa17ec0368c670c2244446fb84a900ce32ac12e81c30f86222434291a11bfd019e036911118ce175407284d11baa11a403341e38002355401a87310e5e071405882d9239e381a072c03d0aea0e840a893b680db01b407281e3221233f20f1c575074204649db40e59baa01b46d594bf1c161ccc39781ed1956078c0f98b81096a37dc13f869901ca0d120f9cdd500da07b465581e3297e382c399857f0ada1cbc26d827f01ca379c38d88a71c0d078e0e38c8500da00046aa8dab0c0a00e4a5f8e0b007a087411b8d731bce18ac0f984a9075a4b2466486bd03c637fa0f9d4bf1c1600f410e8d730c5608dc6f3806d1b561ccc39781f3096a37dc13f8699068b183c8ca41f38002355430280390e5e289461592c904a219f434b8df683db37546d5857f0ada029425b84dd1529071e0ac803c80db36ac01e806d1bce119c0cdc159190901b66d5803d00da32142328075895e3752036c6331b5600f40008d5507320e9c11d815523ea339418c84b91c0d019e2278c84809f41dc6b9403d807a3644027914f1c161c740c28e06809f36443978de70e4252d43308e06807b01b401e8dc51132013c6f3854b2969013e036803d1b8a190402783a1074e1db4228834a807b004403681b30e661cc401e8de70c6a17c411081ec807b36440008d55007a3214106802b08c217ec03a8cfd038e1e248978067038901d60368345296901b618e8d910002355401e8c85041a00ac1d083a71ae60d241a3909b1b8a450c3e6912f227e381c033854f038a48442fd8de6809f36440008d55007a3214106802b07420e9c027831d00da066c6b98347028a01d46e291430f9a44bc89f8e072422019c9d48de68337013c6c880011aaa00f4642820d0e661cc42ba83a100de07a403b807303e607bc0cd8dc5162607b46f3846110ca2d9c3658b1083db36440008d55007a32141068399074e1824305943d1c0e530c1738b6e80db0e841d3834900e60d2a027cd910002355401e8c85041a1ccc39885750af6013c03b80731b8a33f40368e0b0aa60ca429d8b7b182e07b4a6184611626182c6f3406d8e6238fa027c04f1c1601b486f8dc480db35cc316804f1c1636440008d55007a3214106802b0e621274703913f0f7e1ad416b92c319fa01b42a78cc90e320a3c31b8dfe893b1cbc330404f9b2200046aa803d190a08340158d73009e4982235c73107420e9c1a483470c624ed20c2c7310e5e182437840678002355439782d905ce1a6c703403d807a08e46f381851ae636440008d5502aa339489587bf0d6a48cc0a78cfc807b06146b9846b1b2215d41d083a7007a01940338cc919fa0d1c0cd8325161a0624698403d88d636440008d55073215b41d380b5007a024a0c2c46b1b2200046aa83990ada0e9c99a821f1eb600f6655803d19ca0c440c282e5159205b4698446b88d636440008d55075615fc1cc856d074e07fc113917b040233941888d7305ca4cd403485cf19564a946fb828509c62e846d5446b8002127425d917b1bce52d40088dd50e661cc42798d7303664cd4900863f0be232ac2358dff0c22187435e8cb91b5513ce1a78dc509d237fc31b810c897712746c880011aaa08e42798d73040235cc6c884bb1b8a148c4138e0a8a470e841d386fb069245b2279d3350b9e11aa25dcd9107420e9c92b834f19fa0d2c705832916e912766ea8d91000235542bf83a10ada0e9c24e8d73040212ec11c84f31b56115c6e29257069e039467e834b1c1637dc26d8329096a2dda279cdd5093a12ec11c8d91000235546b982010c1636440008d5507320e841d39227240e053c90f83111d9e33f41a58e0b06522db225dcde708ba37141a794b4893b37541d083a72402087c24e8de708ba37140a7939a893b37fc6ea8f6909da3322113c0011aaa12746c8917b041a080464282271ae512760ff80011aaa054c64282110cbe379a249cdab0aea0e846ea8465276d11ae6fb8dd5000235541d5857f073215b42708cab050a12ec12e8bb6886b0e8c1ca83108437086c5da8ad9033a2c92214c1bb04c51096367933a8437086c0cf81a115a5086e56081a3163d00862db887310260ee4339401982221272008c493004216b430b83e1086a245c3a187050022046409c82690b0e2692008c0110926178c21484250df616b464c90928023124c37d80210e86185c21a89170bc624dca1183e104d204642da88731026) (ReplayFast.packedGroup 6 0x440cb434f87c224fa190c6310dae02ba046c08d0116008a165c099008600420a0c59d0b520f5c0c0827d02821e5c0cb8099002103c6078832105961e8c092434b8c760a9c19c81f6868b17e430e86b9097a4b2219fc0471a8a110c30a8750867719a404e84a680230044293432980223dfa18cc0111af90bb600894368557004476b427180224f32117c0111b2d08360088d7083fb00446cf41f380222afa09dc0110275072e00886ec821b00448d840c380224532057c0110be1008e008802280f711948b740758c460154106802b00ea078404185fb252a1e2203ac055041a00ac85e406784fe1c5a02ec05504f6071a027c215255100f6115822e804f009c033803d00f6013c0e5805d04b201741d083a7068e437c05780750186374c2318da68187030c23194ba818701d4a5c40af80ba0e841d3834721be527a02ec3a70712191402e92070742053c1a3949f0e621c442ea9180809f01ec01e864500ce009c00080c3015e08f4677804f0b8e34546828d090e3e34ac1a78d1109d2043431b8d20818701ec01e864500ce00042ba83a1292202bc0a7823c815f019c01e807b009e28ba03dc0c300ce0e841d381f300ce0c6417680c3004e00f403d815b298a527a03dc001074e0e6418890770c8a1cc42ba83a10e5e072c37980750be61754307807b03fe47846e3949080f700042ba83a1065206f48ea81fd00f634e438f8d5080f715b42bf84db00f635fc6368daf1b32335402b89b080f701ec6bd8d9518d202bc669407b80f6314c640407b8e5e0aac3fa84e900f609c46f5431985da030c0138067007a41dc32280010e620e642ba83a10e5e0e9c0aa831906264bfc0e594310de2183c19d806f10ca4784194433b8aea44740fc81ff0652422c0de4329800234446808c571a1a345468e802b19bd0c66033803d01860bb4397869b0aea0e8469281bd23aa07f4a4f42ed8186009c033803d20ee0bb40e5838885db0e841d381f380d2087c0a781f284e31ccc8d240c3804e00f483b81b30c8a0eac2bf83a70af60a9c15281cb05da01a499a81550186028c138805c85db0e2406142718022053c020926a818715d41d08865018508ee28e82278b224c0a112c041087907ce93c834b03e906160158053010501ee33e935c809f000403d804f1a7101ee000820f041234d2027c20f040a356201ec03d004e019c399872f0cbe0884445846b030a0adc8a7804f00f636346b68e031bde0c9c5418a850cfa28fa03dc18500020e9c1cc83130e5e464a030d13f00ae4eb2027c6070d2500f600880011a8e019c6c180270e661cc41d083a700f631c4106802b007a08f46b1805500c2013c0f98de506920c9c8d6896d0f9a44bc89f8de1044a17c431c8ddd0d425302112c72f16fe00046a3802b0be6183c8b58dd90cfa2df20f9c73107420e9c84d863d068e1c42030c02700ce01ec01e8d63000208f46c18d4718e208341d083a70a463794030909b19ea0d1c94e406180ce360c013807b007a358c0008d4718e2083411e85231bca018427e90d3170d018639990e500c100f62ba83a1007a36b4638803d009e07cc6ce8465039637220f9c1b328a2360c67a80530002351c015820d0c2a37840f6d3ad227d00f601e854d113100f60008d4718e200ac6c1820d0e5e36cc02b804f01061e24897913f1bc207b46ce8605007907b6000873107321cbc1d392ff0c2a0c44379404f8396013a0f1cc7b231e468a03dc14f00ce009c0e58d190aea0e840cb949103c636740208cf51b9200046a38d83073215b41d38155240e0c4466c81811bc200d4172807b1b66214c0008d471d8621c40ff8d63291644fa03dccf500f6360c1d0872f074e11141a7846d1bca0d2c416882f0652417c8348b3917ea2fdc574935f0d764f9a0f1ccf50002351c6c1839907420e9c215805d069e05546f2834b0622336419482e514c9071e02a85448337081401584e50f3e0a1c89a40e5854a45f203ac7310e5e50ea033c271004d01866e48ddd09d236ca02ed4b30d4d013e1c48dc918e2117c6d9403d80ba0712013c04f004e019c6f3803d000235540e38c85040635cc7b684af0925013e01381ff00ce379c01e80011aaa4b5431a8d730406066a013c02700ce379c0278dc5007a01d4318806103c501d601380671bce013c6e2803d0aea15ec0728553029e321422f807481cb382c0338de7009e371401e81ed19fa0394112823b1ae632148f3815719c9039601e804f1b8a019c6f3802701ca382c0f683a1074e1c145bd83510c6a078e96a81e283db054401e41e382b2530a072c0671bce14d4a51873100db18c4387402780ce379c013806d1bfe18bc29a8731133d01b603086a1170d01860338de7046e00f2013c0671bce013c6e2803d00da009c6ff862500c220ac3e980e51ae6018c97840e58aea15ec0724061a33e11246b980611eda33f2013c01100da019c6f3804f1b8a00f40008d550e661cc42ba872f0af618bc11b8971171247d42f88e070be6182c6d58027104a467c6b980e59eda332c2a940278072442c89780270dd20712036c0671bce00f411b8b8480cf019c0e38c8480cf00f40368ccb1ae6019c0278dc50c4200046aa8575074200ac230810d0baa18dc6ff80e5277614d4389833f276d03960008d550e661cbc4128829225e220c3cf822304a21ae43498df680db)) (q (ReplayFast.packedGroup 6 0x38a4101860b04863cbc98084851d1211cc04a81c30f7e1ad416b828725ed11ce2428cc2861b182c004848924e1090e0208f3500ba38a41018243046e3c34186845508be3c9444b84a3244e153429a8f3b1d8250a476a430d80823cd402e8e29048608dc78682030056015404187890f0e44bc35a913f1e7e0c3476092ff08e63c9492182d70132134a186c0411e6a090c11b8f0d00ba38a401580550406020c3c4912f05ca07142e585ff111a0254143912d1e4a13a4186424380823cd4121847308ea3c92269c28709d23a2479d84d32496025223ac0411e6a182c19ec4e922f23cea121c0411e6a01747148203048628ba12dc0b11e7d090e305845f10ee3c9202ec065047247fa020c0411d12011c04c8c77012a1afc02e8e2900ca090c22a88e48487019402382050c4617ec329887f10fa44bc35a92c71e4a11d404982351e1a44ac96186da80bb0104744809918ee025435f82050bf60334693802b08d2157c19e887f10fa0a1c89786b50f3e071412d8255048613a47928071238d01060668d27008238a402a846927ca0172020c06509160104472c093046a3c3446fd20711b31c8479f46db9d82052476a430da4963cea002c1ff11b23b040028f3f18d61f2c18682fd1e1a4bd4083c2131c51001601b861d0bf2106c37186db0dca2174002810691b34b7c2e68f3f060a1c84786421fa4023cec786821f041e3be401f857d012a122c2488f191e5e12d43908f3f25be4afc18682fd1d824bd401b8251248a441c29348d59e7613d4792452f8b26040c29748cf8012447a464c58b0dca228487648ab87ae512a447c3730e25222e2da92a110d11fce28385b887c70f8c3f946ed87ca1bb2027c001009d1a7e0818b8e8d0b084ca6445278bea1a12265c4630d3d0c860db83208283149c0a0442787de109a1b4c23906d107f61ce81fc8677132c19d48858002352a438c0011a9d21960008d5484a709741294289851e0a2213dc05504f5218e1f18d3c874b0f2c9a542cf874a0b3a417c1a1284520b6007939e904f0e049e348258002352210bc001042d0eae0008d3a83930de40e441fd875607f205fc3d71e8e1a3c05f8d7525be33aa38cc3d71a7e4c8a388c5b90e0321344334403880616d234ec8f111961bc40d189128c4b0fd44764545904a151437889508aa71cbc9e144fb8bd617948db40c189f6232c06088f1076a24642a9905b07c20ed438083f907ee2384476835d0c2e41ea2a9c0c111e213ec46583b50aa6068c3808913270e411448588ed06ba4c6a2a9c919018223c427d90c11195030627d88cb1232189446885531226067ca3783ed0e22030434e9146818306c439783cb218633fc007801d0e321a8c47082b30182236c15a8c8b04ba0bac46b4711923217ac2f285ef07e20fbc8db88e111da1c4477e455389f61d742a9862511a20f2c465872f0bca06d42f781b726d623b438887051c120ebc1f893eb11c20a1c48c85eb0bca1a8c3578e9b1e7a3aec0b681891d9a052c77544fb92321cbc2f585e50bde149c41384fb07e223b447086af0d4620b4489875d0e223b62416c52707e2238430188c5107e22fc31288d102c21cbc27d88ed07b24d4447382c527e2236c82a928911fd209e293891911e220b44318825104e431446d482d91e24dcc07d852707b24de441688e7120a1b9c41788e107ea23b4382885321c61d5a417c287105d218e29383f910c620b44174863923223c429383f911c243bc052891310c619c43b3932290c7180c45f91011ede223c46d850b10c3415447f485386aa0b149ff4831a1663c02413c82718fd20be92082bc905b17742f793790ded20ae15782bc8c4b05943978624905313b43ac4827881e1d9a412c8d11226068447847fd81aa1a942808eb08fa7230c449864f0d811f3e975935e8f2f173c407476d87b2430a3a1c59307111bc62aa86f08e3306d40db8d1f1a420eba380c19d11a1139e1b684e68de3232c37883e10bde179438781b3036e1c041a98363069a0d2408c839107ee0c7c4a48999033a4a6c83093848e030f8438089e32536231c822881312ce13360ce84cc8e030f8438087192156273a38cc19d208a2572380c3b526351bc6378835d11d91bc61f086f1253637c44d346f187c2232c1da90808ddb047c4b246d7823214fa367d0690e511a9e2d28b828d331aac06a93388cef0b1422546738772058412093408cd31d6435d85b68cc3118c964463b92421b94473462587e60f2c8614617a0ae22ba2f8cef11c363bfc1018ef68bc70464979457b9df63c3c172857a8b9f1ea483493c521323bca2d6c1b3036e22aa2bfc1b3036e266a2bdc2e71bd9154e007801d0182192c9d7454591e20674465452782c61cbc1eb90c28a4717742f787fd02c6177400781b5002e06dc00e82ed075e0f5c8e8445188a2101a27dc16307de0f2486144f38a06141c54e44e783ca44e226dc7051501133ea4c8a45149a19ec52744bb823e0d6438383e5211d12e6832818a862b0b341b78314894f13042b1852c893b111c27d4493a0aa0af2236c87310264b12008c3f900210d461a888ae88d71b9c47b40c98192427a222c0d50f6109f61e4859f04fa11140c04451a2a616d2224c4e709d2200445f8752888b523c1658c58875b0edc97e84048743161c3bd909e87130ed45c54351a4da2032008c5a90f2e) (q (ReplayFast.packedGroup 6 0x15401a8f19005a081c02190bd00cd010e0218ef9006a3c6422a845b1e4a18cc08d406780823c041038055006a3c6401687ff00ce3c9403a92571da901d60218ef900823c041038055006a3c6419292c303ba189c1438f3b2496025405994891d11019e0208f01040e015401a8f19005a462c0208f01040e0b5c1438815233e019c04a924b2321019e01a8f19005a349c2fe84412919010e0208f01040e015401a8f19005a349c302807508463b0404287890f0e442c89786b522e231bc2298c8f038a44fc2c7825105b60b8c0218f2f00ce187c79282d72286467c12083230a3a126c18140679e7e182412880351e3231bc254845322e21ad40208f010c0a06ac20d8d271d46019c04380950166095433c8e89272a44a4792862d05ae467c43a828d0a3a202436640679e023cec18492e2808700d478c8c6f095201047808055005a078c03d8e89012a010c2e880671e764b64751408580823c0402a80351e3201d410382a280eb00d478c845508ca103479740418442010202ed2011e75010689e8f2f00824e7419b805c8083010479782a7038101762378f2480833da4751403580823cd401a8e2900ba11d2027c2391c5101060278035091638a201ac0350082489c79a404180823c040428f2500ea3cbc2758ea300de033a03ac483009d01060278041086e01d401a80e501c23be2072c0e50f0e1ad427282870f1244bc03a820b00561e7c1288f43082a0af2020c04f08e2120c9478f251e5e010477c40e5809e115407281c71df1039603a80350c320386114928480eb082c0278455006a3c3403a8ef901ca0384744827727222362072c0350f0e1ad491987211daa3cfc079850f2722415423c40e180aa11548d140cf810a3c9402780cf1e76228c10a8ef909063cbc3fa86bf10f20252067c0851e4a013c2418432810b11c4027407d83fe228a027c03525fe3cfc3908f0d02ae00d603e8f35006a3c340278085041e033a042c0351e1a01f479a88d9009e021479280351e1a01f479a8ec1240e38a43e284611ec62b2c77c404f810a3c9402780351e1a01f479a8ec108aa122c2418e291e5e084c7b1878923f644bc441912b0e423be42748f3f1e863cec07085f5012a09e48ae40e18ca6221c35f8094810b11c404280cf8f8a3be2058c2591da9021601a8f0d00fa3cd404288df1c51021602780351e1a01f479a80851e02033c03a408588e241da027c0351e1a01f479a8ec11a521884311861d1e4a3c0479d8471009e317c44c9201054e3be476a85351c523d7c895805301d60c744bf403580fa3cd401a804d8c4211cc79240359a5234ac0708f01043a00d477c804d0c32318c027821703a63c94037826b1d4601ce1a5830c806b0384780821d02b238a403e8f3504220214744807311463cec058803508e2120c36140b180fa3cd40ac8e2904223b0407684690f463cbc89784d101621e6479f403581c23c0410e81591c5201cc4518f3b00fa3cd410880851d12135c04a86630d7217ec7608035035225cc111887f225e1aa405881c50d923cfc16c93ee80e701f479a82111d8201bc03b80731d463c9476a846109d606147978789090644bc842825a810b0384780821d010a3cfc9038e2902e2070c0c292cf1daa3a8c74e80e482e301f479a8ec101da11a43d18f2f225e0752042c0e11e0201f479a8ec101621efc9348085090203b622a821d08c23c9441192731132498c76a40859d8202c43e391fb02b2021471440e180fa3cd476081711df2081414181591c520154076800b0012011c744827b1e7e02c43df87c70d6a47ec0ef92cf050e0384751427b81da011c74481711df201f479a82050506056471480552346070e03e8f351d8200d43c4912f0f3e070c128809522ba3d0a076c1711df201f479a82050506056471480551a4e03b4744843f1e7e1854938847109063c9479784e909d609ec8d1443f80aa01f479a82051d8202c498887c6881b4a647a140ed82e23be403e8f35040a0a0c0ac8e2900aa17ec760840d1e7e02c43df912f0d6a21fc0ef8653050e3d0c20a93f9012a1afc79785c701d9103603e8f350c2a110c93884d108e23cbc7928041808211ba141c1711df21204067c45500fa3cd410281d900aa11842348f251e5e033c0058009008e4e9c74481d50f7e1ad40ef828701c20c220eac1c305060252067c929012a033c12e82811d11033e494809500fa3cd41028ec1006a07643cf87bf0f861ad444481df050e075479d83090a4e033c25485d5087d075631c86b10bae49c20b8ccf900fa3cd40b8820b090105c602686190452074c69481d5104a02a404a81711e7e01f479a840d09030564714440d8bee3d0c04291fb1106194c35f8f2f0b8e1032239c6230c3a3c0479d8077043a228a237c4eb1d45090e83b8f00838313b479d40cf88de0c6a03ec48900fa1dbc714407d9d82090c0e08f2f09123a8c32f802900a207fc11b82211e1a3c0403e80cf1daa495c2758f24838312247519301095e3a24786802f06d238a423981ff045a088477c82e5038111ce305847288eb3a8c2408f250c161234437830c83833c04751805126023a2403e87890f0e44bc35a81c1038a070c12885cb012a077c9de830888e7196c91288d4861b13d479d4243861a090c77c84890f89090e1218f691e01090e2398f250c3e090c797447380ba) (ReplayFast.packedGroup 6 0x20c0208f35006a002c78c8e29005a1e24885896309524c3c7a1405388ee00ca028c7a5032d00de02991170a9a3b52005c005006a3c640208f350bf2002c04a80671e5e1afc25a80510cc200dc03a405180823cd4311861d00ba3c02005c0330016014479d803308fe3c94275919d1d45014601a8f190afa3be400280411e6a187402880671e5e32e474491f909da3a8a033c491006501460208f3500661af4005c4911e5d0016002809500160144714400b80e63c040ff80411e6a34a4695821304223c340058ef880a3001404a803300ce0142039c04100e63cd2033c0411e6a019c780807384160814714857d1df1019e0ff80411e6a34a469580670016480477c82111c5100160208f35000a3c041058209010a38a2002c03300823cd40028ef9042238a4900805188fe124424740058066019c0ff80351e32010479a85f91a5201444518f3b0d72198c10b80451d1202cc25e881b103a207c444879d24ca1a0c128800480cf010479a8f0d043e041a028c1ff00823cd46948d2b00260024037806900ee3a8c7148f2504263c34631805104d601ca028cc63039e074c17c85d50bae448c0fb824f0671002e309827901520744005800906020be40fd91230bbe093c19c81f4806700cc71480351e32010479a85f900f6442c0338f2500fa014406b80ed1e7e038404a80b31d12046c329888323f6049c78686851e863b542e39434824f019c792805101ae00d478c80411e6a17e403e80331c5203b479f807b2216038404a80b31d12046c329887d0d6a2e1c0168963095244bc0938ef9191e0714128868105b2087461b851b1e020e940cd4127806a3c6403e80331c5203b479f807b2216038404a80b31d12046c1148b868237010479a81ff0426084478693b11df103860768f3f00823cd401a8f19006638a4016807b2216258c25480e11e8503b60208f35006a3c6403d910b0e420df478681571d81035e02080d71e6901460288f4281af188c1214051806638a401a8f1900823cd4016807b2216258c79784b71d12491404a80d700fa12a492685f900a23cec30e8653110647ec1838ea300864d5477c4043a25e00d478c80411e6a17e40e286e71e7e1d0402140d780823cd40ff80d680a300d478c80331c5200b403d910b00823cd47979245012a01f40338f25249a17e46948d2b0946221c7518f3f00a21c841be86e30dce3c347608c37180201343a38305260e32f42f8407d80823cd401a8f19006638a4016807b2216258c254924d225e17e4327807d1e5e12dc35e92451d123cec04a8f4304fe199c44386951e7e184c37381c51df101f60198e2900f6010479a80351e3200b4885896309521452033c0411e6a00d478c80331c5200b403d910b12c612a4310807d1e02082c0768ea70a02019a076c057240501f60208f35006a3c640198e29005a01ec8858963095201f478687211e7e3d0c0708095298e144c79740e18e820ab203ec07d1e7608740208f350c4200cc714807b225e0384072930d128903960208f35006a3c6412882791df2084464740e180823cd401a8f1900f6442c04a86b90cc602cc74480411e6a00cc71480351e3201ec885924d0bf2106c5c389bd04221aa477c86dd27623cfa03ec21d00f6442c093807d1d45035e108878b1df101f60208f35006a3c640198e29005a258c25484eb00cd01ee0198e2900823cd46948d2b0f9a01ec0ff8213041608447868f011df241dc79280d71e7601f4043801300124b74631866d0671035e69484f51d460a940378431042d033e02a80531e02208c76a407b80f63d0a043c0411e6a0a1c15384e51e010136020804d1e6901ee43f8789006a3c640208f350bf201ec32986210c3a3c940678f3a80f71e240208f3500f63c940678f3b0d7a021a067c0351e3200cc714802d00823cd42518ea3060e021e94c8f2e80f71e2401a8f19006638a401680570101010e885912f18de323c2548251241900ce01a8f1900823cd40218f0124023cec04393351d1200cc1a2809504323be40aa8ec1195e3cfc0ac807b1e19021e0208f35010e3be41078084810f010c10c8f008087010479a804304120212021c0431df208ac517408582b23c3203dc0411e6a00d478c912b1e861f1c3a0881f192101d60aa8ec0809f179c34a404380823cd410280351e32010c11a8f0d0072188c02787cd0d6a442c43e8963243a12a4033c5151e5d013e0208f352466053c76a404380823cd41028a2e8083010c71480671d82054c03a8ef900823c047868201008638a403d804f092a053c9688ed480cf010478080751df201ec02780431c5200d478c80851e1a08046578f3f092a1824033886f06d2123a042c043090101d60218e2900ea02143178f3b008638a493a8600810b013c306865880f74b6c027c043009d01d61b48f2e80cf00d478c803900823c0410080431c5218cc92b815523ea3b547608f3f01d614a406b404380863c340338ef9046e12bc79780751e7601ec43b860080f701047808627040600d478c8605005a06ac20d86070c12025479f807b096a1aec33188171036208443a88890ef21a0c36f81c480eb010c78680411e02019c77c84af1e5e08dc10180351e3218bc9289179012a197c2eb807b08fa205c1548f2480cf010c786860d046221dc79280431e1a08c430684af067a3cba021c0411e02)))) (q (q (ReplayFast.packedGroup 6 0x85e3749182841f1b941b1820e84071554101890c841f1654854420da58214b2102c8cf0879080e1f08201884210740fdc70321ea4a6a0eec80103b9072e0e5890683f3140441e419b8336214429f41f781ca23320fac8470a5907ce2cc841b08423b9c371918283c7213c42241df8eba0f2c1f9948f02a2105a0eec8bf253507562ca890083a3107420f84f70d42246a0e7c161036e27420e5c41b08421b8c2c891830f3507060e0818482e3108420e841f100205c20dbc591036d071e210841d0e06070429e41c38836000c36c81b101f6384c4a041c1a1f623043bb41b78836108420f86e31c76216a0b8c85102e106d61e2919a83670a6415741b18a62157429941ab83563f9c22d90068357119c2308fd283530b345b9419b883e108440041858aba05c6381853c82a71a1c057414d916e052641f949482771b14868935e824f0ecc200411b8b162102083c3d7174d03b61e98182809b204441f880d20be0f842c586690099003e00782ca811b003c0464011801e0042072c00f04f90386007832881bb003c15540d7801e09c2067c00f045d030e007813a8183003c0e540b3801e07ca058c00f018502be00780ae8047003c01140a980be48f2043d0db0e9902162b3819681070fac83a40819e9602047ca82031cdd020610882051c8101f61e886f680f7141c2c5889080ef035403ac241052d01ce3a685a10d29019e9bb8c89203e119c7364041a0be418c020818a80bb06ec7bd40538e06001200ec79b0f1a22b200bcec90eed003e00e805311e2102c208841500ee235c0d9800f002e06c402e88d100ce430c2b7857702c634bc49788cb1906067c04991df1225019e2f285dd036635cc43282050cb2379a02ec1b302ca430c2ba8d7310ca065c101814d1909014e00e835301820f8448c8921076e0fec200880f102241a441f805311961a74378859920a6244a029c921076e33cc47f905511b619f403393f2803b24640608921036201cc47883b7003a017403a88e707c2014c202867d0cf6203c46d88ff0b9e41544654075836e06c418986d9120a1644699405d863e1a740b188f10bba17bc47386f30c7601741b18d8d0ed90176473892100ba4ff42ca886111b5007648c80c1124201cc47885eb0bba003c0da8017003a0e441cc80750d26236c15e867d00f60bb4473807d010223b41ed82fe8103239c47889210b5a0bfc1fe85230c763ef203ec1b5073200741c88017001e0304039807500f60bb447389191242236c33e82bd0bba17ac34988f1036e3c2c029835507be23b497d88d080f7246449088db0cfa17742f5869311e21a7437887691e7101d603a88d70182248403988f1076e06c415883d3079a2384465869d11ce1e5c89b40758182248403988f1076e06c40ff82c100ea0f4c1e688cb0d3a239c1b085cf1b6101d6060807300ea07fc15f88f100f61d842f285dd0bde06dc0d888651eb208341ad862480f70304039807503fe0afc47885e50bba0d9c03d820500fa19647dc407d818201cc0ff82bf00ea23c41b3807b040a17942ee865920da360c861407b8bca17740d985ef036e35647c2906d041901d60d981b102ca058c2a28cff1a0608046834073923203040398413081e01d4473807711ae01ec15988e10bd617940d981b10d5e1a8c03e90c31b1235a41008d4c80fb21c46c582011ad501ee48c89210bd6177434988db0cfa06ec0478885218501de48c80c1124217ac2f285dd056a0adc470869311b619f40478935218501d620784131232030449085eb0bca17740d9800f036a005c00e80750d26236c33e808f063222146c38d670402235c15a893511c101d62078413123217ac2f2800f036a005c00e82b70566238435786a300ea36246c5831880eb238446b81b703620c4448c85eb0bca1a8c357807503b6080410388ed1c6a05242bf40758366003c0da8017003a35a46b5831880e7246406089210bd617942ee81b30bde01cc1e2841709f60fbc1f983f111da234406e88e10d4605847cc8ebb1f86076c14488d707820adc46d40739232030449085eb0bba01cc46b82b70d26236c33e85dd0bde1bcc31d904280e7239c48c85e50bba07fc32c864f06ca3ee2033c5911209017649088e70c76015e1b190a880a70bfc473404d8b160eb2021c3b306ba0d42020d30916c900f61fc8552806f0edc2c586f4806b16843a8403386860d041d7400b8362008c125810d257207e2002c0351e32010479a800508aa116423184671e4a3cbc714800b20ee00f4418400b80823cd401a8f19000a119c71484631e5e1164792800b007a3be2005c00b1e1a001422a80351e32010479a84591e4a035c2338e2920ee3c040aa8ec122561efc35a92c30161002e0208f35006a3c6400284670901001601a8f1900823cd40058e29005a014c79780431e1a00143c4910b12c6531c45884a9012a3a247a1827f0d2e1d0446c4005808200d4005803300a6125c7978f191c5200b40028f35060e3a8c038805700aa3c0432080368087010401980350016014c24b8f191c5200b400280cf23fa002c7148041006600d40298497019e01347978f19005a001479a8ea70d7a1afc79d80951e86105402b87890f0e442c89786b5249a03940438043057208a477c4057806a002c78c8e29005a00140404053801638a40298f2500ae001401a8f19005a) (ReplayFast.packedGroup 6 0x41140e58a7e84632adc0128ab3046208d41598a5c846b013450e83f3156a1a842d48c5907860a1c7cb86b31b96355c45f8f3d014241a49f38cf30ce22a8c2cd85c709c108c655b8a49009a28740128ab3156a4274456905f0b5241e48458a7e804b009411a824f14922a3455a85af04621624a328aa2849f08d45468ab5049e204441f87f2849f0ecc1ff825b14fd08d655a82350d42141c8299149049e21b2012cab704e229242c5825120aa2a8c622886720be2ad4012889484e30f04555814d829a3cda12dc04d143a4b1420383dd06ce0d8c52e8a351c3a29ba128d46f156a414c35082310a0e21b48a48a8d049f224c1f58a5d056a42d451a42318a0e1a84a244229a8de16fa026c04d0d9629720e7c3c5059a2cac0e74201859a0db461f41cb876e37d2080d38502020632026c04d0396080454640bf856202fa100ca6f076208020e5c1cb009a08c411482b3079229bc5248415056a310486e8a348487219c6254229879229bc1598229149108c60268a6f156e2ad41598a491962087615a8a348397013453783ed14060eec0e58a8d080a203c3d493c11555072e10e8ab3140601340e58ab70eba0acc52483cb14de08a615a8a35040750143ec41cb856608a2026c203009a4de4559404d8406058c0268ab70e5e2ad40e58a8d04622924403905514fe2a8c625886710e62b34a2f423183962a341f682312589072e0e582358b0e2aaa118c811107e5254555404d956a08c4546804d1c8d08c61598a49078222549498aa28457418c82f88290319080e501820314920efc10e8ab304562adc55a823120b62a32118c3d107e21d749b3422b840608a65248223a6de2ad210eca03041a2ad20e5c3ed271e09a449f81cb14fd08362c693c884070acc54683b50403416c55a41d586c60ef498c83bd20d23cdc555410181961b9402c90ad1bda22dc07581010f0204943b591ef0f45073e3d988bf16ca4e140e5c6fb0232007a0e3c77510e505c61ea864b087624f430a874a8197073c065858d02e2108420f815f250105c606581cf034623cc0e383f3038e05c49c3890c82e3032c0e7858d02e1071e06581cf033e234a0e1d2c5040620320dbc1730cb1012e1eb804b15d606dc3534185826e0612045c08b030b43bc05ec0b9017a008a0b9c6090c0e22aa0b7c2410105032e0b980cb121a06144698c4f039623ca025c04b25fe06fc45540cb82de073c4668173121a070c06580fb02c2071c48340cb8836108420f93731366313c90b949712d216142d180a502c2272c4028833019505be0e783fb119a05bc210841f03aa08049b989dd0b0e4a043b18d2c840303ec483841b0842161c384949483ab073c4668173034224340e1c8d3270e0fe40ea81c311c507569b989228387106c21080fb120e161c0e18f96836f3514455418582c206dc4834173919a05bc48a818503aa240427f937301f6241ca01817283ab248c0ea8201039e240427f841b083e16cc83f886911ba20d41e987d509810806491811103aa241c10e88e883c703740424185830a248c0f1858b02e1078e0b789e902de4a4c4ce81e313a907de1fc80cf0325078e2c8821c838f106c210841f0b0e08320c2c5a321264dcc07d818502e208040e3858707ce0fac0fb418582de106c20e89d5133a1b9c0b8818503c606c2101c04103ca0b020fbc9a312b2035c4c841f58b161dec87641f38db23d1a0e8c3d70b4a0cfc353804b0a1e110c30888aa839f05bc48a41c383ea22fa042c3f3010a485a0b9c41b0842107c118416f82de073c127416f919a08ac07288d3045605cc2cd921701f6070c0b7841b0842058411a88450a5905ce0e1824f02e6080c11581d103e6088c499859f01ca07da111c1c3049e08ac0b7841b084208a40b08223106620dc42788490486167c90b80fb0a59090e1158421083a249c36b948e8447080c115841b083e12fc260867b044508a60e182030456106c20f8235045220cc2608223814a14944a041f38456106c20f89cb1286149407280a512d213040b082351065074612782030456000c36c8a990ce205bc20d8421083a107c29588451096213c11a88390a7e058425f8119291e255a0e1c2030386211441d81d0838705bc2c882030456107420f81f310aa1dfc27b86a1038627aa0f9c24f083a06120b9c22b02de15543ae817303e605cc115875d02de073c1118942839f05bc2c9817082e708ac072824302e615540e7895e848705bc0b982238b2205c20b9c22b0eba15540b989e48407156411188fa82e305c41c5820083ef08ac0b7841b0842107490b83c901f606942968845109e08d429e81610e1a25320f9c93903e627920b7c55513a205bc0e3895882e7071c4b4416f82de07dc10189ac82df08ac127816f04a2090c0b9425182be16640b8424382de093c38185550ab2108420e80030db24dac3898005037a14f4427889d13b2066e326872282e7093c0af841d12d207040b8416f849e1c0c121815f291e04640cd859907e6523c20d80ef000a05cc0b7814b13ba27147428ec509b22a62127c5551219090e2cb815f0aaa05c44e842358842107c40242318b1e130436a852c845f4d7c276818c8453106c210841f0b2a08a2115c20311e508a633d885e8337108420e819a8447141448d421f804e160a008c3d30f5a02dc0c080bb0021087620d8421213e)) (q (ReplayFast.packedGroup 6 0x19248a840eda0aa0cc4a2080ed089a2aba076d05501da0cc62ab8c64857f0fa406a827085070d9432787ba83b713fc8a841919436283c82a8a19024713fc076c1231f2d030e5448a9309fe0322007c1650b56050c0ed83d320aa0a0c1fc82450332065c06c800f018602ec8e2817d01da01242b68285075e19940c84283989e0a0a051c0b7014615ac0764283857e076c9c3839b028616ac2d790550ece0cc4141835306f20cec3828df111821df48c98726867705942d290ef264608cc19d868d1f7d0a0e82a833100320a0a198d44114a62a0c53d82958c06142c4b5401987a60062141cc7f0d36464c7e3835d06b2299a0edc7c903b60adc9c480cd02860a544fa89fb13f20d746f888c71026281c3518283115d0a560d1814314ee37c4462883f28de155c2d9850319350a4635582951f2d076e0a18c4f2712033451681db034627d44fc83670e0a37c41f188c1101a1fdc45783810661076e9c480cd270e0f640a18a7714aa1c146f8835f03b6230446187f70fc20a4219ec135255e503c16a870f0a424e3419e88aa80db0b5403640f586b2193ca0c409b9ac2026c027c3af01ea064445585d9009d01de1b281bb00ed0cf619d9088867307ac02043298a8e219a191c6e70e5905061fc8140863f4404413431987664552186c0bb0045001e09291e5000d0c263468689015d0c1e3828c1c860b0b141ac87aa86071c145bd40cf87f209141e982cb00a207dc06780dd24420662028c12902120142180c5d922950bfe30a91f285f31934351813a85db0e446e542e38872137a165c3d328190ae68ee887a855b0dec15d42ab817a43e2154c67b19ad0a8e30190cd213d078e05b81e28533193c1b2872c84eb09ac13a83ae851b1c145e7428987820532087c10f0176525a141c383010509f6398913a8023167c008404d809a49c2065c0cb0ba5001e065800684ef032c42e425b81961dc2127c0cd023247c210ec42b0a55073e067919680ef1054779405d86d6073a02bc05700ee01740ef8a8d07c22ad48228a7f06ba41e4463881308020ed41d8824f1405017602b872f00ee05940128ab300ba087454681a304b6280c52e935126e643bc92083f901ae0424982826c843b017455982b705662ad451a8a5d0c9e1a8c997860280bb2acc02b802500ba2a340d18a0326a229bc1b1805d151a29241d983e10439017602e8415156a09dc52e8603118a20fc2839151155509de03b82b5146a141c327930b21a629fc37d938b0262088e152834c81df0b3497d405d80ee015c1f983cb1492105c0d2936906f6223c53f8a6f146a5014382805c80f74c9c214405780f61d8403d8a8d156e03bc55983b700ae01dc55a904514fe088c52e82b1146a0d6ca3a422380ee03bc559807b151a2aac8228a7f156e0a1c74b82bf14de0de4389921a81df01ec5468057156e00940d18a0320aa2a8c55a867b044501ee03b827718b2015c1598a5d056e28d41f9807b082a41140778a7f26ca2d7213bc75f00f701dc1f98057078e0acc52e82b7146a06949b48a7f241629ba02bcab700f6015a111c50725f1015e546807700ae2acc1f0904514fe2aac1ae859116e1015e5468a49004a162c0d18a0307c209dc53786e500ad01ee5248ab700ee2ad433e807b18b203940668a03213a22b445a87dd112601d452e82b526c628d203dca49156e2ad433e83c100f62aca0eac2cd1c7101ee350807a80ef07540128a1d00ee2a340ce8a0326a229bc1b183b107be08768638ab480ef28740128077056e0acc55a8a3514ba0874559819f14064154551850b0d46193c09d421d80ee0adc51a8ab503aa4dac0018a7f0db24cca03bc1d5143a29241118ab326d62a6453f86710e0a2d9446187e111262ad435080770d822974327821c844729240ea83cb143a00940cf8a0326a24dcc5378aab01f61b9c55a8223081e09f415a8a3504ff193c17b836526ad09f652481d526a229bc1dc90ef014a058c3978a1d02c229743eb844b0ce20b0c2049259075d088e0ea935114de2aac37383b921de02949b980fb079606949918a7f0ce20b141ac87e705e628d43f782b50fb64c9452e41d5956e088c50e802504fa2a340d08ab326f229bc1f681d484fb088c50e8aab05062acc9bc8a6f213e22b482f827d14920acc13f8ab484fb088c1418ab326f229bc29280a504fa2ad2141c223143a0fb414182b320aa2ad452e8aa30d464d3a141caab14920f04141823514fd0a0e55a83730782088c5558a1d024219f445688b3116a417c3f687db0c062d9452e86fb056a0a6451a828314de06ec374842904c202941c6949701f60bd2141c3ef02c6424c2b681b484472ad450e802514060674546822314920acc52e9353117e41a47738aaa844728741118a0284ff4d4c52e427d877a32c433e8a350fae0ad452e427b81aa1aac0b742798cfa1f5a007d373001e43ba13bd2930d5a2a8a138c6ab09fe3fa212dc0250346280c555858720aa2a8c128cf9709fe25aa11ace791e6d072e27f849b22b6035435587b6809b00342904025809a28740128ab30396077c5468235140605041fc8a5d156a08c41d8824fa6a229ba11ac04d143a009455981cb03be2a341da8ab5208a29fc350835d217d08c61f090590c05072e0268a1d004a2acc1188a0301ca2a340e58ab684632adc1188a8d004a2acc0268a1d0397) (q (ReplayFast.packedGroup 6 0xedc2ff4625a83e4a4c8ab90930ace422c3108623271217fc02b4623a59a1c5a310caa902462ac22ffc01d26360d7453e45db8bb617fc0d1862113e6003c02b81a3003a2802310c1a3008709043558043010642544fc461f808627e22ffd47b0bb751bc1ee8a090346176a193c3dd0482020c066938927160a4c239805714ca0c9419390a08a6f1c3429b8c72817704448ab8cdb017602dc2b380dd032a4ecc0ad449998e629f216fc58d0bb5084e1dc83e904250b6e25d87fb27c5094e37c85fe8427090433e821305b6094c16f42dd87ea151a109d33705ba4ba4130420b872603e2006c00d0012051a104c20b040f081c10482131c81081e7ca82071cdd082e7d98e4904163e0214dcc071f8d087628e928d0a81063e3c1832281ab0fb412086ab01aa1dcc0c7829a83bb147494d81dd117e1264423821d1e9118761ae861c8beb0ee412085f48c3b1c14266d28309991866196923e8c2f0dac166943d0cb24f4431884268c2b0fb49ba44b5896a22fa302c6a102dd18061e892468bff31441c784e2893b141424e45fd8df60df207fc1f12461001e07f800681c31a2c070404587ae169499480448bf31c0c75b91308bef153c0ad45f58d5640ca2f8c7eb0be105eea2a817a8be3203c23943f787ee38e2078c16120be1e845b286fd01e10e361b785dc866b0fac08f870d280e0cd4461838d208115de1f5857686971a8c1a592388bdf1d046c945eb8fd212ea2f3c3bb27ad179611f93cb0c51177616692ee824f0d8c09341138216044c01145d38b4a424c99193490465174638190a121fa3cda2e7c3ed0d21172e37283bd002d1716381937b214116b638190308707126c0b083ed0afd07360e680228703329c94d433382c2200a127c35d2472231c40988c30fc223043fb8705115e0e0c1c08297049e0cca0fcc49b0d4207e22d5d29b11764f4a0cdc7770e0623043be819a8b2f1b8c851457f8b1e07722bbc6a3093614042bb457da6a60ec41b18616831f0cac0c7456582be216428e85648aef035441e434b91861f8446087f70695130628084c0872b0e541258d6083bb14740ee456fa5ce419a1a8c24507ea0d422b5d07d1159157e38388c8885319f409091dd0851157643386fb0f0915162a290c881cf141c0734549918a20fc20285b28a8b4db4462453f8a0e1a8403f4537918243ec8504533888e3032163c8ad058e22ca21ac3cd1a3509ae13584348a63092c273452b871a0bba294d1131155149e541860314a5021607d81190109148e433905f22611386270886c89ff13fc35b438b8a1616cc433886920be20ec24d86a1219241c427b853707162002289cc7322622b72287c71300a5140e3819462820342b44569063020113ee1d983b1147913e643485b289eb079411e44eda8a62a4a273c3f5233513961d98ac089c3224c94844d7a7922e92269c50b20fd132e41f87e28987064452344c184820fa424d86a509f112fe2c490f682bb2834285815c897b25ac3a944b98a16298225bc6ab1e5912d61f59410895f05345504277903e09da251d38f175d1256066827086171a8453042fb8dfe2982138c3eb04e1032e2c48c4480bf017c065418586160bea00cc379003104b60968184836b0fbc0da448f801e015a246c3f509cd00860d08020890f0f7c25c40cb8c56032a242c1a30b89120e0078a44880716341da840289030f44060874c88fb141c57d44798b1a1624570447798264c7c5d44475a7562b9a239c3b3115d076e3cd90ff03b510de1f586ab1941075e27f8a88808b075c02480450d4d003e21b82b3001d11be1f3846e88731aac529400f801e10e421b8c4f08e6155c07185af0cbe13cc28c8ea11e52194464f4473944e1b2c505447187de3052204c4f3081111be1f58a5288a71a8c1cb444d957a4d4c511417382e6195a184c72f26461694043830888870fbc13e444186e60d3221fd421003d10ee2b3867488730adc21b40a3848e028a21bc00f28e6155c2d784f327c110ce2da8367289910c653c850914f503862d080e08857107c9e0442387c2100a210c50714e5107e3d48869292910769e08a8a883716342c38af68713040c1c4403d848a00f220cc6e713ed10364fd93c114cd102652b84191539101628384ff154d0eb683483ac880313fc55443ff8a162a221f1c137025a0f8a09ec145027a008a1fed1db17fa1b8c5fd43e3861a43ba1ecc4ff15410f565458a93213e299a1d6ca1b142a1e6c511439d8b16161c558439b890e138a17dc00105f50e669c084cb18c23f2a0d5c1ab13990df609c85ec86db21cc40993f6866304dc198430d816e0c321adc68d0ded0d46169855286874e3c609410d873a475408640ed8b0e16245a6400f8b5e003c07694b7056603b41a1819f001e16bca5b8a0706a227d4351864f0a0e04ea1a8c2b7231107ce0f989fe86971c144314343801e16bc07694b70566003c2d780ed296e288450786031186224c3518343068b193c9964343856e282a19fc5af0a9103b607682b3067d0d0628380c8867f41541a081a115222a2c544850b03222a4c9b990ef26a203ec052833f14cd0d0682a800f1432288450d850b0322288c9b990ef26a203ec0528a11067f1b9c2c385af0ece454499188690ce2130a198c12d0045064628585890dc619ec8af917681db41540078191066203b452d8a610677) (ReplayFast.packedGroup 6 0x16340bb41798ed605e45274479a86248c400f4471878a11c221fc5870a05076e32792b282bb015c065c0ed0292010c21f80cb02ba067c1f4816106ee0f14007848326a204448ab80a508f22af40ed8a4c8907281c31589f283b709040ed4479801e11e415c84c288f3003c2608a4e82bb003c0ae8a208197032c21f441fa71e2b420e5c2890c8e311c20f8ab08197052402181cb0195076e0ed931e888b4e3c54241db87821a040ed40cb801e1114065886920d250b2222c4a926a2003c06588690f523d1221fc0ed029211e4222819f095e27fc1bb83c526a204445508aa909060f0411a8a7b059a04e421f44afa526067c007827b13e50a265048a01051227ca222c44508f305240218a19252612b41334397941a0a2450d42bf9f2e22fc8348a0d250e286a15cc24105720482133c21d086d076e45688b50f421f6c1618df304cd03b602b80ed03b611e40a44265895e2aa20edc0ed072e052402181db04ca0afc56242659512003c9a884ed116e075c25f41db82921b2c076412394820a2454540ed89aa0e5c0a4804309ca068c09180ed169e09940ed8ac484cb286400783cf022205f40528a1b04ca2832272c3970086052426a947b0245076e0ed8ac68247288c076d35101da2b140d18123158d03b607685be89ab010c50a447983421b2a06ac1611f2e22fc46188c50fc21ee406a4397808611e422281490086015c23c8397142a003ca1383ad875a203a1cbc479072e4d44256935107ba003c25cd155076e1392256c58d0b0e2b1a1cbcb470b0e1aac23c8396890b162c2c38b5488f34a4c9c144778d461f3a222c6cb02910d161f4844486731354455421d8a0e28820a4c04114a1027e25c8a588083010c020809f043a052218cc58b024214348af421d8b16029c9498a0f02c2296452d8319001e063402b8a53070a087425690ce863329643568a3a8293010c0208a0f0b1605240f5c48f03ab1c042da418da12615b4088816306ee0f141f782cd04ea49ea0a4c04114760f040a68a5a813f0104021809f14aa06840d18ac325262cc40ed8b2e813f0104a3d8a548083010c020809f14c5029e507819f13e9027e04f8a0f033e4d444fa409f941e298c04f935106ee0a341f782cd03a9027e9a8809f0b6a21a43d4886720c614d400783ed271e24fc0c693850df6016408c801f15ba2f344c78007173101060218041014e06840cf8bdd26a22b7a053cb2d166e068c1a2409f8b1a161c5714007877e05e40538177005e001a020c0430082283c53181eb26a2027c23c85b510ce417c1ef8e4b0631027e04f85af0c01027e9a883df076e027c0a48ae286330edc57241eba6a22f5c56f80838e0225ea020c0430632298c9a8804117b62b9c1ef82de808301045f293c8808316bc3b383d10b4218043a7874d0d0e03049a8808317b62fac57383df0c46161c9c7848510ce2f4c1a98367008207ac5b5408388ee0f7c311886710e6204c4f6906701062d6c1b783388c4725ec314447788364f22041c0830dde027a18cc535165a2cd459b8319165e142c2dc887310260f84962848f16350d169a88ac286332cc42c38b2d0b5e0f8430083191635020e0418bca865325ac3bb41d583aa163419485b483ab2b8c194949483930ecc37a40bb8b0e4f2204fc9ed159d020e4f68b988087020c0218a51039229541f98377013e0adc05d81d508f211da04fc3f326d216bc3af83450b1a1cbc15d809f08ef29845298a590a1603121a2c62313e9072652a83f326d216bc3af83f306ee072415d81d51e8e1b645308a532666289a0e4c72f068a163404f8a53018a04fe2838a60813f0f141668d1b271604fc0e48015013d0d1694989f4810711dc041804314ce0adc5148a730c721a8c46188930689028e08780a301ba484a041c47714e6010c5338c4f00ae28f412086390d46230404190fb019a4e2c9098a6502321c348508a6c8c73180c539409f813e008a25ec703089316340af851d089213ba23bc04308ee12f42c6815f189e015c89888c5107e16cc46090fb0e06141c224851d155d12f623b858d02be12f40078638897b11dc2c6815f097a18e602b87032262230446290fb107e16cc224851d15151126224853c897b29041f586ab1f2e230c3f09389019a476223bc4bd08ed18c641f880b20ba16ca25ec623189e12f402b462387e6424c2b38de888ef27ec9a8929318420fac23b800f00ae075c381897688ef044466d856721164d4494991571842075c311938900ae16cc433886920be41a46398477181d04fe1f9836b287204fa317c70d0a1650ca2edc35d0bb518ae351867f269918a6a4a8ae2851b1c4c1468004860f1c0c18343b783460b7a0a4c14910210c9e386850709dd010e0218a5100860c9c9a8946f13ea068c1db879100ad0ede9a889f5034651bc1f08133069e100c9c786fb06a619ac52943278086298c1db947b034627d4849856714b6422c11a8a528087010c7cb86ab1182230c46390fb0fc2204c3148a6d02460c9c5359055147918a67cb88c5107e51bc4fb81a30b69176e38387f88087176c9a880430c52003c02b81a3097b51bc38186ab28da12f2021d3510c56068c02189f28c570f743124629801e015c9a8946f0f211896a3782df22aa18861d989f28c03168434786008bff16d498b88668bb7176c312800f00ae4a4c05d836f0c42))))) (q (q (q (ReplayFast.packedGroup 6 0x288c00d8a1b00360b6406582670081032e003872f06ee006c51080cb00ae14741e282b523121ce4049812314320b3420d84e50bde4b840ad80d303e2046417184270aba16ca065c00700360b6429a80cb024a0ad40919188824b0ad41bb83c50836139409c85f72579048e3278a130e0a37c41af872a81ff291c1bb82d901fe0fcc021938700ae03bc09088c121f612f44f94121947e41e452640ff80362832076c8a128b1016602c91508037001c090801b01fe04440d082d915262a2c52083c1046a1b8c53b801706de177401b80ec8243006c00381a1033e16bc0c3821b01fe2bf41e082d90242057400b86e315ed04862d78187000e086c0d0819f01fe2bf41e08121117e41a479b8af6824337c43bb8b6515da17f457c401b81fe048416c85af000e047c0ae8535030e047c08894972526375c1e2875f0d2e133c0d28eb900363ba2090c0ff000e067c16c85af023e057450489f30782005c3718a00823f0ddc1e282b50ebe1ce208ac11f0a6d03fe9a880ff000e061c9c140ff81fe0ddc003935107a2067c3bb88c121f6280429a937d0a8204644fc801f135e0b3431f92310e1e0c4c4e485d9042a361207fc00726a2067c0c382d902ba0ad48c48a0701f3193c075c5070d4204ea049c67f0a1613842d94059a8f21b1a003c2d9000e010c0ae809301d6121402c40eb85b2024c0758f651689024e16c800702ba010c07c809300824d4421f8ac681f34d44a3782d901d7001c1a280408127163416c800702ba0166281804080770f7c2364037879e0de4075800124f500be834802f150a4274541402f95e60484541400781f200dc017803b000e04441e7809306f2016407f947b168503fe07c8007006e00ec0178093079e04441bc805907b603fc1ed846d090a16d207fcb29164250ac85540eb86f20f3c166812b09da48ec08a8022812f156c048c09102b501661669421091900ee00393510076048a01bc00701fe025c01780eb007616d402c8037035e219a04bc007012e03fe017803b01fe3d940e440ffa56e16d4433886920c6417c83483ed127e4e1437d81190bda0d0c09080f19be22a0a04bc02f0076025c075834f0bfa00da075c58b0b0e2f1201bc0370945025e95b83ed28ae17f449f402fa6a2001e07c8007005e2c9c07c8007005e2c8425681a907a21cbca4a938f10ce21ac58e884f0efa0dbc27283150db2025c59181770125025e1fa817906fa076c585405983aa2eca017c02f000e2b542c383ed127e17fc20f86fb06fa2b5a017c00703520f440e583b50b1a16d4439881327320d4c43487a920a249f4017882f012e219c831904f01d603ec08c805907be0b640e380f10a6a03fc9e484c081e304943d1825b035a03c20e5c58d0b6a219c00381cb035e0a24a2741cb8352001c2c681cb0512515a0e5c3d10e5e0b341b783f509ca05e41be92f50bed001e12b80f9000e12b40e54257800e03e41448a1481ff0b341fa83150bda03fc1a34007800e095c1ef8265258a203482f8e4b1be22d9458285fd15e108ae1ef822a84af095c003c0071402161c003828907da24fc9c782690df62bb408c85ec800f001c1068c2305130ad404940078b1a0fb49c785ff000d06be166836f05b9001e2c685b510d21ea41df81610f6209a402c81af000d09962c381c884af0efc9f441a9835227cc12b81a9078605345234257949e06a612b81a901f20e5a12bc1a901f2288a0e5c3e1097106a60d48b4527922af20d4cb450b6a21a48348121155e0f04445403b856a00ea0bcc1e508f505de166848d09862bfa049c03b26a206a401d872f07a2024c07c946f288e51bc39783d101264e3c9e48a8281270b341b7840680770eb40d48177024604449499497272a1a5c01d84cf012612442028f2a82ef51bc1d681a902460f141bb8433051216d443488730f5205e4527817701f64bd4166844482f30a24a3787a902f20294834816107862cac90a93e705860b3407d867105fe11440e5825704ca202426f83e509fa0a9a228cee7148d10ce07c84be88370ddc1e282cd080f139497a43ad875a101c7b2803708a21bd41b38530875b101c08883cf07f606a407c841b07f60eb220dc353167e0b3497a440795b651bc37a80f90866282a0d4c1a906ee15b49a8840708360dbc9c78a76880f101c2b6935107be1892203c56d26a206a41bb835301f2101a2b6c1a906ee0d4c2b64407895a16d44398813080e28522b6c39d08a2048a298c3b316c50eb61d6840685ff315417f831689cb0b3491d84ed022506a60d484e50b5e120c2ab865f0a3213cc78344e594661394a4a42a78c8629f20d4c5af07ea0b3491d85310e5e0f442768113035249ec9708c5502b6046409c855b0582185c20b85ef00ae07c421386fb246218f424b84fd0b72219c42790a11c3e28ca0f8c3d10e5e0b340f882a722460a74337882c8a630fd42d782c1078a1d52276c1690a61051ea2085b48037455c949801b272a051a091c123152503e61fc84ed059a04c4259836f247647340f8938721164e2c2b880d90226056c07c81f7007e48c418b44ed87f24e1c24144e590ce417c26acdf114550b8e27e82e309e5130e08c85e889834e3c5d640e18baa175c07044bf872e288a241c48300ad10ee9df88688593064c0cb91d30591011e1648047087512be2838a38890714d42874177877e) (ReplayFast.packedGroup 6 0x8601093730036068450d858701f6001c50883b3043a16cc1b186e710d221cc3f5881305e60e1c09340ef822e056a04bc2c506ae0cba010c01b270600844fd801b142a16340038a6701de1072010c09713e6006c9c18107000e27dca378020820f006c4f74021a7ba0084115880c81df1e9c3d4906320be21a411785b681cf0fa49a284cb26b1030e831905f045d024e51f8a830c0a294a042c53f1521013ea37853f140d01061568416804b0094898402f86ae46e200dc01b009e010c0208a5b15623e5c012c6cf117d006e00d804f008601045238a5b004a015c0178507155d009687780a526e603ec62781431516009453e402f9f2e231441f86ab0b6618c42b080cd271600ba027c04100360144003804f148e2a843568ab0809f01441fc81650e5e4dcc2d280d707ae3584125804e8083006c04980ef0086010404280572712050c06680c3023603242ab84308187298c1388aa8810b147402180e7080232941de85d1044e021406140418036024c083938900ae4e2c9b980fb01de010c2c3804101ff11bc63984390eb103be04987c900ae1c0c20284ee8127006c077938900a200542d193870722060c05e807100ca01bc0c08133189e024c02180070b5e1a6c3b186e701ce3e748098eef1d0218b40ab845f19463f1a077c0930036014402185a30b0e001c02b851d0dce3294077921701f6089c47b83eb14c503be1ea92a314a9039e2c380c9086e298a06cc6ab0615024e00d809300ae313c02882bc81274dcc07d80510086161c0148091027d010602088be8053161c014405182fe014409481cf01b901461fc81f7032e04240288571041500a601485b28083211c5c640299a862e32012c24107620d542f8847310a6203c36c91010a51006e0208c4f0052009400d800714da2a2c1f083630805010602080290b1a009400d85bf14b5010602080290b1a009400d8a8b090604c49c580930df61514557404180ae00a42c6801b0f2100a650080258036010406c842b008600a4073802502624e2c04986fb00ae525488284488053001c6278a66804b001c014802481cf001c53340d98082025e1f083b68083010400d85870b7e27d2020c01b0f9200943e4801b0a1e01044fd85870b6a04c49c5851d10ce213c82f80930df61d4c04b853c81a70d948d5409789d213ba049c3730445010600d800721d227da00dc01b000e01045238a0102be068c5508a6d1516313c02b809314b6036401740938082006c5238a0103462a2c15a8a3315422c040498aae8083025c00d8b0101ce313c02b80d301fe03bc20280410192159452740ff80362c0404b80ff01cd034e62780570a3a001c535810301a6089c53d8aa901df422c2b38405023d039e0d180071482299c54488590f5221a40eb85b2812f03bc04b89fb0157313c02b4097815603bc00d8b01000e16bc29a812101ce4e2c1b98131012d04860eb86b681df006c4ff89f3015627d430f80d9892a4e2a055c01b13fe1f2427f805681230fac235401ba8de006a020c00701de10848af402f94fa12d424c402981a6299200dc0290346006c5458aaf189e14fc02b401b895200a404880070346036401784fd189e015c28e83f301960104098801b0ce24f9c459884908421ba4297402f989e015c00385b310d241a4077851d108e14bc37586e10192293c3d488570156247c55e81030a5a219c41d905f272631cc017938b019a13bc350849d094245d4385827681df29d4539909d147900be433905f10d200bc09040d994ce2a441a08a92812300a40b280070e5e168407783f30796048c9c583730262047c27e84f300361a1c3458f6b075e0b4c06c92cd0576045c04840d985a613cc098837307960ad406c82a5095e4cac046834d064238aa08fcc4f00ae001c2d9886910da211c449811f079604c41b9938b189e015c15a92fb054a0b541a6870f271a1d44338869f14e64a445144123805203fc077411f8d3e010a07fcc4f024a015a077c1a302be001c5208a6715220efc091805702861f2453b867714a900a65008029189e015c014812528da04c41b9938b189e001c2d780ef012f4b3400a82bb022e025a077c37302624e2c152834d0df613ba073d46d12d6144a014c0e700ae1f2401440e7a8da1ada06dc3590abd011e1ac85f8805300a423e843715bd00a602183e1005230b446340299f2e11d2003c0070b0a424ca37401b832e011c164400780360af400d85af0ece001c9a892930d2e101428b84cf204d001e00d8007270600a41b780ee8053006c160800700364e0c1fc93870052015c02080fe80530de4003801b27060fe49c3871300ae16bc3b3828707a2036c07387031f92156c0a5814f08aa3b4474180290b421d3c34384810c36079c4468f9e81cf015c2d784050a2e16b206dc37907f24e1c0c980d901b6044c04b40cb8a0e2af200dc3c506ee032c00d833f2469010602b804101ce281c54180d3155d010609088c5107e16cc2838a4c8037032c00d82d9023e0afc020411f8e6a16bc08f415d917e41a47738a1a81970ddc2d780cb26a205743af945c82bb032c00d9351144503fe5428abd064e2ac2065c37705b2032c1f98043270e0ad402b80ef024a2abc38180ff0c9e141c86941258246281c54180d38e0a034c63941238a0e1ada07fc507018a28aa069c8c121f61122065c0ff0036)) (q (ReplayFast.packedGroup 6 0x282204fc1eb03aa051c04f41ad807a06b20eac19521d202ec01e8b010b6a21a43d481ac8323058c088836f24f6000427341478566006a01ec03d03d6006c0a382b303d6006c06781630b5e1d8c0ca801b073a16d44338d3103a9051e01e81eb0036033c0ca819107da0e742ff403d807a02ec397816303d6006c0ca80cf017e0754433814683ab07ac831905f03aa201c3bb8a10807b02ec2d78767007a065205dc01b056607aa01ec2332646183c16c86f70da64e340f3949510ce418c82f801b03d600f412280bb07ea075672581d4827f04fc1858631118a45620f5c19503de07ac0f8c13f28de0c2c03f41ef8d6607ac2d781c7080a145c17d41eb8452071c35985af0a2e101425b41e794da43a454541db83d6006a0eaccf7142907360d08a1083930f341b784ed02420b3493d923b0399071e82a801a835b10345454195891e006a06dc0db032a28aa0d4cabd01b62a0a0cbca83031a29ca0cac7290dca0a0a0c8c1f5144505e61e481a482cf283c0d08a54829f03740ca414d8ac613da096c3bb10d234dc43941278e060c0a017c2c5005d04861b784e482030f1430b40f98b22165a05dc3d3017500de088803681d7000413a40e782ce0d4201ec165007902ee0b18308810f1cc4043409fa8ce006a03bd31d0201016615a8a60804341a487689f6803700845238021149a006c01080770682293a00dc021149a01dc02c801b0042161c37383ed26e603ec47b80570aae290c32680ea80ef008409340598036161c010805900ee16d443487a9278227ca03bc021003601642c3800709ad01660cf89f28037006c50680218036016450d8161000e29b4010809f155e01dc34d8ab1232619f46588a3306f60ad452d82b9042602947de90f90d2d01de003809f008a01645578a6d0036286c01080bb2882039c28387190e22015c03b8a33056a155c52d82f9152d039e9b9810921de510405e80fb077205842d880e714660dec15a808914b609043519341027629f432281e90479039e0dd827f01a21b6419c40bb80b22abc00d8a1b0a0e25ac24f409f8036016450d8a0128de071c5574093981206ec5ca405980b2024c0038021017603e40b085570792015c07381210476032426980fb242e525c2d180a5057210a404f82b51461039e2c38a73250e06444598a6b1092168c915859680b3024c2ab800701ce464c55e8a750d3603e401080bb0126015c0998a8506e604b434b84cf15523ef4285915100b2408c01488670e3e124407d884f21e24282096c0570792168c0c080fb0a0e00a2090c5870a3a08ec06480fb0242079a08fc60314b103e6073801b000e288c508821d0191039e0038021012602ec00d937301f6047c073811726e603ec0cb40e78b0e29cc07c80e7029103e615a8a7301f228a208fc58714222884373811e8177006c096814d0176072c2158a06817704b405d814d0042161c003819f0832053c4f882b501ce27d20a7c3650c9e1cb444e889f114a417c88087eb107e4d6c8a886bb26bd05360038178825b00842c3801b000e284451089ef0dce040c08fc27f14160ad41338a0e812700840d685870036001c04981bd14d20ee437385b5029a21a454f87eb26e603ec17b8a2f056a1022062c77d0645024e00380c5035a006c0ed81d5000e464c34d80210b5e1d7c2ad80930a3631948174093879206947a085a302fe43e405c81810662055c77784171f8e06241f883590125031601081ad0036001c9b980fb21de029408f8587039207bc279937301f643bc052811f0212161c2d9886710d221ac82f88470efa053c5c6805703522a9c51c80bd025a2d94062837b0df64c4c54141a98dce4dcc07d90ef014a047c2c3864d06461c8c1a983590df607c451881a9056a29620f8d373021243bc05e812d03e206a42939313144d07c615a940f09a907be5398a6b0a1a16cc433905f26e6042487780bd0eee06a45b280c500ae052437d8a65025a07bc22041c98b0e2844510814f14160ad40d48a0e835b006c00381c90b0e27f450b8a69077e040c0d641c98042006c003858703e207242da886910d61ea43be81792782281c0d4864d13ea0c8c15a836513e105e6539817913ed07262c381c90396067c28691510352193443589f50efa0ad41918365231107c62c38a1113de2884081842b0352053c50782b52311079e9278aa683b7288418c8a2283ab29d418c8a72839f288c0cf8a08839728840cf8a06835708f48df81aa839328440cf89f6838f067c9e441af87824c7c79b8c04835b067c21d85b48353114c2a881bc82434c7c45692550241065e2c38b8d109a21120c7c3650376193c7aa85391f6d060e1ac88bc82f3067c10641779fe231447bc414f8dce0d94328818f05ed04ce373835905b5041e1dc81bb020d049e0038a3c824b14ac12f412386ba2fda090c217263d047e2c48509085a13e441a8847094d046e290908881871b9c14c403b86ea13d2010c01b007600845488a15093e231441f9495151500ee01d80210036283452383df292a001c1b68a3c8077046c010803b023e030c406411f800e525408f40c3818616e208fd3dd14d9046e010801b000e28449ee8811107e525450d40218036008452081a11419045e2ab8056820f0d5c17840218042041c5488a8b0a0e0cea083c01b142a008600d81a114420084511821d2641) (q (ReplayFast.packedGroup 6 0x384c52d80fb0b9d00f60148021007a149470980a501f6010482a83bd04762abc13c8a4680830ef411d8aaf282a2a8201ec02900422a2c2c88a910b3e43b411d88b501f61f6c4548181014a0f4c520824110f500a6003802100522f64599816117d2147484f8591047622b440280fb242e168c24d8be68053008400386e5077a1cd45478ab9155a147484f88b3116a089c3be87db01f60a64a4b9217146e02942d182b7187a4c945254025800e32945564021a8d6009416c8021007a01040148bf117da2cdc373819b0ab22f8a014c3eb05b20094010803d0082168c90b80fb21f2029482a802916b22d540218b28805300f401282d90042010487c80a520aa058416c8abd149e11341dc88bf232600a2020c17f0b46485c08490f90172008c82a83c90a6a1d7454c800326d601149b880410d16136436c80e30ab2052c0ab8155271a47ac32b873900f20764029804f051a06f41cc850514c1014e0d58a16809f036419a8a83033629e201ec007004a008455d800702fe168c90b810921f202e401180fb20aa0b64022803d17de2ccc5f48b9b0e061b9c0998777033609fc5e888c117be2da41b9877d011607a49248722807b001c1f585a3242e03ec87c80a520aa00f45a88b57164a010e30186e708d60ee445f85f90ac20c7c225403d82c2001c5568ab91496180c1dc86e7117e00a6225831f0bf1008601280210052384c07d8ab11446185455440298eba31fc2e94021800e2aec9b980fb000e2ab452f8021154900962498a9326e6006e07d801a8043163c048401b9516285430a8a88801f2a3c003c0070042068c012801b001e013c02b40258052001c010801b001e015c0d080cf1436009400e8a22804b006c01480cf004900a601480430042006c007946b00ad00a60038021003606841fd85af296e059c82a944104a22862012c0070042068400d83fb0b5e52dc50d800f00ae4d4465281cc8043006c01282b30042006c00780570b1a0212012c03d0036009415b83c70086003c02b80290e6a16bc3af81a501b606a2012c01b001e015c014803d0086009452a403d803600840b580070b5e52dc029802102d6001c0e580210052001c0cf815d0c0500a6010801b007a00a4003801b001e015c0cf858d02d6057c0218149039e0fac0e586a300fe13f42858a191e8e1a3c36c81dd143500f600d803d00530acc5498a910d4200a201ec021007a01a400d800f00ae16340b581f10d56020c065807e8107006c007805702d607c47cb88bf0f52020c15b858d1e8e1a3c36c80a3014e027c54140a78036003c02b816b03e23e5c460877d0d56163403f8299095d028e15b83c707760b64098938b06e60fdc96683a3257e46f41428065014a05ea04fd20b1471020e00d800f00ae16340b581f10d56101403f406982d6001c0538007033e05ac0e586a30036003c02b858d043a01fa01ec01b004229540078057226222fc423869f151500a60108a910036003c02b858d0b5e1d9c03f864b07fd008600d8069056600a401e808300860b642c589f51f2e008445f4083a8da27bc00d800f00ae162c194403d80d200a400d800f00ae0b2c82a8083007a010c04f80fb04760f642c58c3a813f078ca4b408380d2051c0348029013e006c82a800f00ae020c5538a19023e2a8408a88bf14f641a40c6909f14d5020e00d800f00ae162c2858aaf144214740b081150106065a04fc01b20aa00a42c5809f154e25ac08f409f8052027c0a480a305522aba051c0290036003c1c28056813f0ef40648aaf282a296a034c02913f6006c04f80cf151641540078057142a058408a8a7703ae01a204fc01b20aa162c544825114a9020e84f86e9058d01a600d800f00ae2a2c28e905515120f4c2c580c90b66299c43388690222455c4029069062a029436c873f09621cda029c2b3014d00f6067801a805300a45048029007a006c15989f5140e180c460877d0d46006c007805728de0adc4f8870300fe193c28581f30e4500f64fd8029805200f455e81c7028e5094554829514c500f65498029807a006c0e3800f2882015c01480cf0146101406685b30a4604fa014c01b038e00a4159801b001e015ca20854901fd00a600d800f00ae43bc9b98109061a071c0e8944126a203ec39781630b5e0fbc1598373056e04d4920826d271a0b540db870f069a0cdc034855b092e13f41948a1b0052284201eca9100364154007944115120e2c02b4007813e001c0f58245001e00f41fc8053079a346c098836f096649fc8f6403d807a51ec073803d0b16076a01ec03d013e001c0f582b30b5e020c05d8601144502ee2c680bb01ce06545098a190c5e2882073c09f000e07ac1598a14810700f40418194817707ac04f8007048a0acc1e685af01761d946978d3109cd00f601e89ef013e001c0f582b3007a16bc0ca906f01ce18043b2903f15e5039e01e819520de039c5778a830b12142c3818c3881cf027c003803d03d60fd4166836f0176151c5848243160502ee39780e70391027e0f5801b0566027c2c685b5017621a43d481ac813f027c01e89f681770f8416f40538e26014c0ca409f807a027c5a285b510d21ea40ea93c1077607ac00d80bb03ce0f84211812d06c20ac45ca41e7807a027c5a285b510d21ea40ea93c120d242b461241d5807a027c0ea81f5160d075604f803d0742) (ReplayFast.packedGroup 6 0x2a6a022c00714e20d8c547401380260acc00880570aaa004c82a801100ae313c020c007154a297c50f8577157100f609b815500d606042b48c988077001c5388a5f151e2aec5408e97155900de0038a5f1c5e287a012c00714e2011c55d401d8a2e001c52f8aa515721ff450f401b8022005e2aa80568027004402b8555000e004c00b8abb14e22a3c1f08071041e2a9200bc007001e004c05f801100ae0f8c0678a71143e0ec41b1800707be2a943b38ab90a2e14040fc86a11dc6062485f4013800e29c452f8a8f07620f741b1907280230044009801707e24da49a893790ebd005e0089379002e014c00d8013004a00dc1c6401b802e00449bc83cf002609140c8802500a5005e9a880118026010400b801101ca384c07d803d14ea28442e78a6c8023013c0088017003a29d2008c01120aa013c022804121de005c27d931b06ba0d9c532803b1451004600b80410022013c00d8b9d00a201b43818be1117e41a479b81af174501b659e904502464c6a028c3df14ea29ac1c08a3c8037010400b937301f6156400d404f802e299a00dca6b14d229b41f0842d0b1e16aa008c041002e004c008801b142229ac53683e10665006e59d8bf907062fea00bc0170026010401e8e1301f60ad4072801b009e0ef4372823b00da0d640288b5326862c52036ca8316f232c41598baa80a30b141ac941b0975013e0278b5916aa2c6407a8b42809f1ddc46087f70efa12ec5418b7f0186306a00dc03d0d36384c07d82b501ca0acc1b9801b009e1b9411d8b531642063c58a404f96b22d5458c8079165100f670983f10eba32a200dc1611c26042407d8525056a4dac159837300360ef4372823b0eee0fb445f87eb20d2459c02782ab24760b0c17a877305e609541b28b5e803702943bb88bf22021fac00d8bc5172a0ee404983650249006e3bb88c10efa22fc42383ed0e061b9c47b81b10e464cf40e0836508b215645c440178e0614d400b871300361cd43b086e50d36413200dd46b002e01040098a7715260d640a088bd1429005ea35804100361cd434d876107fa0ef4822859f002e00f45a48b47163e1c0c11d85911e6e19f407680fb116a3b3c45487db0cb900f6028803d184501467a0904500a1005e1de83d320aa060407d823b168e005c60f401ba8d6006c0368075184d01b600d8041208a01b45a58b47163e4dcc87780450dce03ec01d827f161d01b600d804100de309403690ee80df006c02090450dce01bc03ad0ef008201b602282c10077004c29a812b06ea01d405e80892476503c036803a80eb004c09583d70e5e0fd42cf853502c60e546b085d304fa027429085bd0b0501be3b0869b1e8201460cd89c680370104822859f07a6415400d81808083001c538804100ea004c1e482b500fe31040378051000e1cd4603869b0d2e30f404184152085010603f806f002601d41f8804100a301440038a81155a04cc50f4041800e01042e98aba808333bc3af804126e501fe00982b300e901be03a807f0e6a01ba041c00701061cd45df86971f7a3dcc0dd82e504762e42041c007077a2f1c5b08bc105063cda03fc00700ea004c1b982b3056a01fc9b980fb0106035c5ab8b2516a201e458b408380ea4dcc08490ef06e616941e481a5002633bc29a8163030e020c19e82aa810701d400983c9056606940c390ef26e604242d28cef0a6a058c1ca8d610886027408d407f800e2e5c5e48c43180e1a6c0c740798dce09fa03ad46b001d01c60038ab900a2287c1ef93fd20aa292a021c3e10385004e009804326f229440219379002601c40728e1301f601d45088a6d07d21a4203ac071008603949bc801314ea28449b5869914c901c603a8013008601c41ee904526f229941278a7280eb010c9bc801314cd01c6038804326f2004c533801d803a29b2038c04326f2004c53a8a1102c20fa45368777117e211c038827b147901c69b980fb20aa29ac539857f0b1e12ac2d584b122d101a68d4873a80a7001c55d4043800e297c009805300861cd403483f300421d7c9b440698026014c03480250087001c009804280d3001c8458567212629c2029c007155a014c0038a1f022a2a02012c029004a003a029c01300a61cd4034806f87921d7c0d240698026014c01083cf02220c5401486d907d616440078f752229014e003804380424d4455d4029800e2ab2012c0070bb62a02010c00714e1004e014801300860084072946b17a9004e00980530049013e5e1867d0cf62ef2009c53500420094021904501ca004c39a82d90e261c0c014869b07fa30445d88e010be900a60108043004a00a42cf85a911520bb40c0401380420094021859f01ca41142d4873505b20f4c05982cb0302004c097814f00de01c40278053877a51a2027c5350e261a6c1fe87031f363bb4808855902ae14cc1928fc48087001c52f8025000e010c8984047a13e2ab2021c8bf12f22ab2020d0ef07ae16940b1809a804b001c010802514be039452d8ca514a90096a358021004a03948228a7715161b9c0234025800e008455d8041004a2a3a020c00707d62ab49b980fb0d561c0c373875b117e2304461884721f61f84851937d0b1e0464552921320aa0334525807515710086a358020807b16442e540178b2a005a014c0fb047500860108029141e28841518a1a805300a4010803d14aa)))) (q (q (ReplayFast.packedGroup 6 0xfb44e480fb0016024c02b400b8aaa020a000ca73078a0fb494d8df116ca015c54186fb059a0dac4e4801f084e4e5c18980f3028a04f4000821502d2002c0da408d9522020c2aa808c814b020c9bc8a72811b1b641f6808300ae02343ae8777157a22fc834908d140e384c07d80938d222aba046c05714e611c4541936907e21a64530407ba6f2281a039d37922fd01663658a60809f1f7c9be40498e06013a01fc023011a04d4077403380960214039803f009200cc036809307961cbc03d805880e7012c042803f056601c40368083009200cc0298073082602946778cb100f60082052c06d01270d7c0444073807e01b4024933f00b30d94010403f856601c403680490066016401081bb007e104c7ac403f856601c403680590042020c049803f009200cc159807100da016401081bb1ea20fc420b807100da06ec3a08f550dce00a202cc06d0106012401983c500b249ec18b86d90c9e01ca02cc049078a00cc159803f00b204840594059874e1cbc3998d87114e0c4a01fc2b300e2020c33e805307961cbc0368049006600fc1b2835f004201ec044403f806601241598071007e020c33e805300da193c1e5872f0db20fc402c81bb004201cc03dc12124f501ce666808880b301b4041864f1e9e49743048f570cb248bc00391392719012615984150822020c03880490ce2029c33e874f00a50126159841500e2104402c80490db201b40418353004206ec1dc8cb100a601cc03790ef26e6029407d807a80e70fc40398373011101ce0368021010632c402983b903761b6417581070fde1f6ca0b826100fe08fc3a785a10d16021c37b4059856610542088049004201c403680831962193c029874b0e9a1684014807f0c32145c373850120350126041836b016100ce15983f1000200cc20a84111086020c036803f05d601241c786130fca0eac004829f054209340398058809301c403683532902014c1e092ed005100fe338804880670acc01f87cb071e012401940939962014a024c0710106029c33e8053079600d2019c03f004201b415987cb2516173429c838f00020824a30829d00663f0476582e9208500ce04784130066056a01fc1b905660fc4049803f010601c4029867d0782023c024806f0052164439e88b50fb6098c13080a5047e0614a4b4049807e014c04182b300e201b40498c55037219f49f388b50fb6224c1319417014a01fc26f84fd252100fe1f883c50126020c159806d0c9e3154000803f014e03842d080351a2e138c17e84df0ae616041d784fd0d420a7c09d819900e900fe041806d0c9e00fc05886a1028602e402b403f8126020c036864f056601c4187806f007e4ad40e980e100fe031c0568e92807f024c047808300da193c1e28001007e012405782cd0202448c1038fb2815f056c003800d0bee0252049c3c505660fc433887e5082e024c15986130ce243ac05787e50012000403682eb25a60162057c3c510321e2c0be82b30fca184c338800102ca02ec18080af03fa06d4041806f0112014c2b593e681770fc41e284170ce2024e04980b3810602c603680070d421f4c864405987e20c0405781fd055e06d492d404b80960ad4042404b856a016402581df141d012e15a804b14c5016602582b514c60ad402c82b70eba0f2c1b88a9900060cb493b86b314a6036476c4059856a061c07186b3153219c42ce875d07960164343837114a603641f687051d7641ac82584eb016218f4807404b856a0adc51d80b300b20adc15a804b078219f452d80d9141e164464b404b8e6a0594a4785a918b2027c1f98dcb1aae005496680a1293602ec34b83010b36012c28880f7043d02ee33e8f391d323b2c0b689f481734bac8ac40b3881e0f0402c867d056a296c2c880b90166283a05cd48f023217449c380568167036464b404b8b36523c2d48dcb1aae129426e8d41060202bc30880f70096160a057c5d52149029e2678a9900fe01c433f80828147028c029802126e643bc07d80a5014e021404182b500da02bc1598070815f0ee40448359058a193c0dd87e705de19c43f588ab113e1b640038724814f00840098071013e01d43398088814700a42c880211082022204fcc4f0022015a022c00f008a0d740444045808a0d4c04e800f06ce01b41a980a3013e01d410086cb0109027e166809e81470b341a994b7013f4e2c4408e1d019a07641488084813b0b340088111079e4d4402b927b284204e41a6815b0aae086204dc8ab07ae09cc877409387a20b343a0876706d64e5a003c00709b5024600381a68117001c4884089800e2a02042c00714bd020e0038ab880ff001c5524079800e30ca03ac007143d01c60038a4a80df001c502406d800e28da035c0071869019e0038bba809f1a842238505009d01462cf90930049013e3ad88c1118643ec3bf814d0a79012e3988733015d00ee2c9819d0711009600880570aaa00ec02580070c8a29c40228025155a0314459404b8076019c3b38233271a05ca01dc04f02b2001c0288067009e012c009801100ae1a6c603803b1e8240ec740835300d606f41ba8467285e08440bb403b82861f2401d406b800e29c45478abb155a2d044ef404f80a2012c022804e80a31d8c025d37302aa004c3b38067000e012c2e9937100a1019e008811680a3019c54d404f800e1a6c14d4047800e) (ReplayFast.packedGroup 6 0x119c002405d885e001202dc50500090166232800480a7118c002404988c20012023c45f0009011622e80048087116c002404188b2001201fc457000900ce2348004805f0f44017400b87c2002a014c489216d005e1f08016804b016c0434023a21a01f43a4402194020674545401f8d2203e4371859106fe212494b401d8c9a001200dd38d223500662ce8006802b111c00240138b52001a007c559000f003c0098093000d003e00780290032014c0448df1117e41a4943801500e1003e00c80530112003c6f888bf20d21e6c0144019800e169484980138026009400340138002001c04f807502c200741f783c90042058c009801900e200cc677875f07720a1c22590ef05860ebc04d80e924b1006600381790039001600c80470aaa011c00f801b13fa008c00283ef06e60694822936b078e06f454f82d90dca15ec7a087cb181608542124005804629e41628359008e00140de948f0bc6015a011c01f007e06f4011403f808e007c00d89fd07e6077ca47936900ae04645ff85c51805008e53484710009007e00f875d007d007e00f8a790046313c02b804100d6523c08c8c73118243ec9be8c308083008c6278057003e29e400d89fd07861664020948f02320f9c03485c500862ee48b28377078a1b64a47812907e631642d48c4f02ca009c70880dd021a02841d785c3059d010e00d89fd2536171445f9069213a30ba020c01b13fa313c00f8a7900020104a05807880471d7c0de801f0045010600a8066807f006c024401f803601242aa9045037a1d7402b8a9f142e006c4fe805d13ce29a200dc01b008d00665438a9d00320f8400f856e80330064517403d8e06015a00cc01914f2007c44d40198032011c8228a168033007c01e8a79007e295c118857d14d20ed41d982cd13fa0064521403f856200fa01ec04707f6187401e403f87c2007c1fa820103ca010401f880d20c6417c9ec818b16ca0e8c8924041803e0fec1a9836300862e7a00fc0470aaa011c0de904514f201044fe835d076a007a020c04707f6014201fc187037a4e649ee83b3173d00f602889fc806f14ec7fa40238aaa001638991f7000900760518006802b001c087809f20aa0f1c009801126a204448ab818d06ee0acc02b80b70a3e0cc4011815b007a0194a1082d121aa0072003c041008a00fc00a8059000e0acc01b405980e201d40008d790065010603d8535008a012401f801500ea01bc0458059004201dc029804100e20f2c0108371040601b2020c045002a01d4045804900f601bc29a803f00b2008403b80530c960acc020407b808a00fc00a80570e0600cc143803680b301140248470808b0114007806f007e005403a861d01120124787836f00f501263b38033002a01d4365803f802a52dc0198015296e00fc000808900de0d2c0368075056e01c41df80d4807f0054a5b8097002a01d401f808504f601c201fc01500ea52dc03782b700da0f1c000864f06e60fbc20b8cef010a0fa43af86030d4611dc45f88c1118604ec338877d0fc213f401f83650042040402486b31bb50126166837307de0f1c30188c30fc21a8c1f481b501d6092411f824704d6366c2f28297022603040c481350c6e3b9201fc7eb078e000404286a306e60fbc20b875f056e01b4327815f007e00841dd805900920b0c2f3802880b336248e48d80809303ac2a9823f0bca1dcc14986fb03b2034c47c82e11ea500fe1e383ef06e60b3408080591b0248a447c4015807e01bc00a800f076a01140a1801e807f027400ac00107e602940448131189e0dcc845819300ae159c2b98575019a00cc350816f22660a1c1f58071047e4b3400a804903f20f1c21a804700fe069401f80ef238602641cd8d40814b01bc055800100660d2c03686a307ce1c143ab88c30fc2230487d815f056e01c41df824108960a4c195937d00510276007806f076a011404483db000e4d1a04bc2870065024e1b7809c811b1764a5440878c4e1e3a041c74d221a021c1ad407b801e00a403d806f0206008203dc04500de1d0c01440738d16054a02cd1c100b23eec35f8fb480b3470402c86bd1f65016635d91c0809f1a84000403b88fe478a017c7c5274a00ba01ac5e1009900be0df843d240a00d200bc04f2535002e28e81fa8003002c0008011140d000600580830002288400b8abd03be2a441da802f2635002e0058056805f0004510808306ba4114541401fa636015a00bc0171522020c0008a21155e1e6c456905f208a03c200bc0011442027c5038083291e046462780570b8a2aba000c0830076000402c8abc8003002c02b8083002e00049b5800315061b6400f8a4d005e298415a8a390bd6041a017c01701064dac34c8a82803f005c041936b1506002c02b80010776007c15b82b3147229843da8097051600ba02cc5990016015c2e58000803f020c00f803b8036281a00fc0170002020c557830527822a0c3d7936b117242b455e401780022a4400b8a0706c600ec557401780020b6401240018106000400f8a83155e1bb400b401f803e0294503861d150629cc000807300b228e2039c0a5140e187454183b514e600041b384cd217e121c37d81190bda036202cc20100b100065398187010600041fd8072800329cc041807b1522023400088bf20d2020c0018abd1dce2aba00fca91010602340018abd14e6)) (q (ReplayFast.packedGroup 6 0x464c02a8063008613142c18c831bbe01246de404380ce400c7f180431ce101e601b8041001e0fc49b4869b0022015c04587130e06019c8c99038806f003c0558036807f003c0554037850e012c01b800f002200fc03c84790d3501e601b800f004e022c03c83c50242272203cc0672326406a01bc011006e01e48c98713007a40b2045c287001e012c32f4079806e00440078377056a197c38980672036407438e8fa8806f00443898057001e50c415a9087007e029c0338ee1006e4072015c2b3001e004434b851500ae133c002803b00f21c0c01580510129021e1c99222810b018438940818022223a03ec3ef06920e4c0d2407580fa040202fc6b301b2412a022c03d0089011e38180288037006c02f4029801e004405b8028806700f4018401b8036011c0198f1e803f01d400f80a480bf3c740428f2880a71314056404581b2464c823403f84b200fc02b4035806a4b4c21e403f80da000201ad2d32366037c0df803e8063017c80e8e73008e4012014d4711fd6014a00fc0750066028a00dce27008a388a002c01b000a02ac7fb8015003d006e002801b0022015c00a80672001006e002808b0c16023c03f8069002200a42628039006a02b2002c01b006202040208e7b000a010481a40818062006c0498096803702dc00d8fe1006318cc053401b8162394c059806b0f8a38cc2fd854d1c2e152c04a8543010e31d4322808f0992383483b80311c82020405487cd225e071416c871b1cee421400d40b1816202de008806b814e447c2ea806a8167004410240b180663f5c0208fec80f3122c112405f80be397c0198ffc80ef3fcc80a80431d05016603b807900b2011c7e8408b8082022a057c6330071001e00a8006815b01542c1407b80ce01ea055c05b000100b603181692171001e0168006807f00fc00340038006001a053d3f5000d02869b58006813b2a640034099874a001a043c5a7000d01fe2dd800680e31d74003406f8b92001a034c5c1000d018e2cd800680a7018c0348e6b00a639ca034c00500b24072031cfe51cae00cc7ee405f808a01247354055800e156401340518cbe0094870402d9cc215540168fff013a00cc80380570c1643843819014805b398401680511fa500b6002802d00be401c7d3865f03fe00948708657202a18d47c5805524c1017e002925f200d014603390070502330c3e28f611d16402c12e800b2742403c32f82b101b1002e005801f80ae00462aa80068017002c5208011147a291c00f847100a228fc1f883f3147628342a090fb118248e4000401f800e1d74527801f06fe0fb42e8806f1419014600893691479002e1fd800700be28fc72588bf00c228340b0805113e6291c0ce851d0016164c90c84f110010186822800680bf0d7403f83fb00c90046003805f002227cc1dd8061149e16644f38069141a411451f4061800e4dac0ef8a3f0306283202fc0070db21b940018a4e8083171c003403f8b36350201cc65f004a195a015c02b0072400401f90168073014c0208ff680573f847e680451fad0096110860d014e00ac06882370c16181c30486550baa07fc02f8fab1fae408c7c78039227e1efc35a8061089e0c6c75790d900490186053802b0c0e017c3058655047202aa02fd0d90c1a029c01580d1046e182c30486550baa17cc0ff8061089e0c6c893808700be018c0128ea91d621e5474f40639efa3e4462d8098804b00947338fad230e316c815405f8f9a44bc0e287d123f6018c7d78f7d1f5a3aa476d8663051e017c62d8fb080c70b9c73481751d65018630680a7046e182c304865503fe01843e6912f047201c2030c237014e182c32a81ff047202840318060814302bc71e406380c6396c7fc8055230e189c0f0807725860c740508ede80c7018c40a9143235a0c7403b87150a9e38540218edc8143153c38a40998e3a3e4a038c0d1010e01c489f80619f423e940218e4480570da411086550a32171c2ea82370caa146428a859b0c1a182c303860903fe02b418d8099016200ac72c8e611c9a38dc7218039227e1efc35a881505ae028470c402b81663e8c7ae8fd300560182059c0b7005a010c02a8fa703da3d82056c2370caa1834305860903fe02e405680b181663a02056c0ad01763e8c7ae8eab005602c205dc02d00863ab47d38f61016344fc3e08174815b39647308e4d1c6e383c7218039227e02b405840b98baa19549fa8518816f3e2c0218e4281430a1c6a940998142026427140b39fe2010c80940b19c9a39f47408e591c6e009401c8792815b1efc35a80ac815702ac7eb40af9f0e010c7c440ad85ae0a1c8e540ab9fee010c73240a78002195402d40a59c42014c71340a380b23c5204fc7032079027604e803f008e396204ece6100b23f4a038c0711ff639a40218fda81370fd444c93612399025e80b80591cdd024e02980051cc901fe03f931a811739ec80580431fd9022608281271bc5021e068945b0072393a038c0711f9e011c72a407180b201c2042c0491c4901fe1da862080eb01d4712407d8442109a03dc0151fe901e672b803f1cbd01de7ee8ffd008639aa03acf29000a3c4a038ce5d007e39a2035c00924e1007e94d801f117e03ec8348e1300d63cda037c119291d01b632f805b002a00747fa406b87860f044f940218042286a033c01d000101960288006800b) (q (ReplayFast.packedGroup 5 0x14007801100ae000400380410e06000c030871304b200c2001c0030022015c00e8007001e00140058001008200240a593730232008400b937d21f623043bb8a148013096400d4001801201fc00e800f0072178400c865f004a0004011800b01ee18d43de8003004e1454325802d005605941cf83a9215e20aa004c001001e00e431a80510f7a007400c800b02a20044001801f00de05c48eb8013057a0024006803507ea06ca000c01100ae1c0c00780410022014405780570002016c00a8ffc803f003c05780510022015c002870300b100760018761000f003c0088057003a0014003401d8016003c12c400b801e002c02887bd0022015c381801d009e37ea00ec01100ae1c0c007800b00721784057865f004a0144002801d00d2010403f851500ee0134029401d8022015c381800f001602bc32f8051000a0164913823702b5002e0058005001e00ba005c00f000a0044005801b00d6007a005c00f0022002c0088057001e001438180328017021400180650042004402b8067001602ac01d8899016e09640148ee11cc600747c68fd500ba0472017c0410022015c003805700ce3fac04f401d80ae07fc000804700d90016007801123c60014020805724de002a002c00f0022478c002400b815601ea002c057002a019c02b8703202a01448034003806e00bc001800b000a003c00e80390f7a01d431a9431232601f4020803f01b240a200ec01d008200f200ec037003a002c002803f0d66036480c871f1f5900f6017800308e2464c34d80050d6603648244037805e000c0058005001e00443a28051011a1fc401f80d9006e01042389193209100de80c8fad0e4240a2017c011007a0044389801d800a00fc35980d9205601048254003800a003c00880a1007a000c00e8036800701c400583cb082e0e7c05080110e26021c04e80030032003c01c865f0bc2177c319938d056e08b411c80fd005e0c4402c810b0a4200aa01bc071000a1acc06c9036803b01c400e871300bd007600e830680170014007801106ee0dec1b9865f082a102c20882bb006e006404e826f0106019c005403786ee001400880810d361acc0224033805200c2002c08b07e20a1c0078011000a006403880a1000602741e582b326d2012c389938d082e026403981590da2029c033800b006600ae03f84c70159002e3898088800b022c1f88287001e004401584a9006e010415993690d36012c03c806106e6021c04d923b000a02d40aa90b123263d0400783fb00ce3a5476380911d69001634d8063009215e4129804309a2330c002919300ce3dc474a825d0015010e34d91930085012603f80410d36) (ReplayFast.packedGroup 0 0x16)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36298 : (runProg 6 (evenMask 217) (s36298,get4 s36298 0) p36298).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1.H1 := by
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
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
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
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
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
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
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
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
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
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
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
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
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
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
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
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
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
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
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
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4285 := (m.poolC true [19, 41] [16] 0 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4373 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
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
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5942 := (m.poolC false [57] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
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
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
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
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6701 := (m.poolC false [57, 58] [12] 0 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 63] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h8 h39 h60 h63 h64 h72 h76 h80 h88 h103 h106 h108 h120 h124 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u63 (R u45 (R u39 Z2396 39) 45) 63)
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have good : Claims4 f s36298 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3591,Z7782,(R u1 Z3 1)⟩,⟨Z991,(R (R (R Z4761 u8 8) u72 72) u106 106),Z991,Z991⟩,⟨(R (R Z1628 u24 24) u64 64),(R Z5613 u120 120),(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u49 Z2530 49),Z6701,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R Z164 u8 8),Z3795,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1138,(R (R Z4844 u8 8) u72 72),Z1138,Z1138⟩,⟨Z1854,Z6024,Z1854,Z1854⟩,⟨Z2754,(R Z6882 u64 64),Z2754,Z2754⟩⟩,⟨⟨Z476,(R (R Z4015 u8 8) u72 72),Z476,Z476⟩,⟨Z1344,(R Z5158 u106 106),Z1344,Z1344⟩,⟨(R u39 Z2033 39),(R Z6296 u80 80),(R u39 Z2033 39),(R u39 Z2033 39)⟩,⟨(R u60 Z3003 60),(R Z7421 u80 80),(R u60 Z3003 60),(R u60 Z3003 60)⟩⟩,⟨⟨(R Z720 u80 80),(R Z4300 u120 120),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u29 Z1469 29),Z5373,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2326 109),Z6510,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3337,Z7583,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3641,Z7808,(R u65 Z32 65)⟩,⟨(R u88 Z1022 88),(R (R (R Z4780 u8 8) u72 72) u120 120),(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5723,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2578 49),(R Z6783 u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3860,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u88 Z1178 88),(R (R (R Z4869 u8 8) u72 72) u106 106),(R u88 Z1178 88),(R u88 Z1178 88)⟩,⟨(R u45 (R u39 Z1885 39) 45),Z6080,(R u45 (R u39 Z1885 39) 45),(R u45 (R u39 Z1885 39) 45)⟩,⟨(R u63 (R u39 Z2795 39) 63),(R Z7074 u80 80),(R u63 (R u39 Z2795 39) 63),(R u63 (R u39 Z2795 39) 63)⟩⟩,⟨⟨(R Z533 u12 12),(R (R Z4042 u8 8) u72 72),(R Z533 u12 12),(R Z533 u12 12)⟩,⟨Z1363,(R Z5215 u106 106),Z1363,Z1363⟩,⟨(R Z2133 u106 106),(R Z6336 u80 80),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u60 Z3067 60),(R Z7457 u80 80),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨Z787,Z4476,Z787,Z787⟩,⟨(R u93 Z1492 93),Z5434,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2363 109),Z6552,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3422,Z7689,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3688,Z7846,(R u65 Z65 65)⟩,⟨(R u29 Z1044 29),(R (R Z4802 u8 8) u72 72),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z1762 u106 106),(R Z5845 u106 106),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u113 Z2617 113),Z6813,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z294 u72 72),Z3883,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R (R u88 (R Z1253 u72 72) 88) u120 120),Z5058,(R (R u88 (R Z1253 u72 72) 88) u120 120),(R (R u88 (R Z1253 u72 72) 88) u120 120)⟩,⟨Z1946,Z6154,Z1946,Z1946⟩,⟨(R (R Z2862 u24 24) u64 64),(R Z7200 u80 80),(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩⟩,⟨⟨Z556,(R Z4175 u120 120),Z556,Z556⟩,⟨Z1400,Z5253,Z1400,Z1400⟩,⟨(R (R Z2212 u44 44) u47 47),Z6370,(R (R Z2212 u44 44) u47 47),(R (R Z2212 u44 44) u47 47)⟩,⟨Z3195,(R (R Z7487 u64 64) u80 80),Z3195,Z3195⟩⟩,⟨⟨Z904,Z4584,Z904,Z904⟩,⟨(R u29 Z1509 29),(R Z5489 u106 106),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u108 Z2472 108),Z6596,(R u108 Z2472 108),(R u108 Z2472 108)⟩,⟨Z3489,(R Z7726 u64 64),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3739,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z1117 u24 24),(R (R (R Z4822 u8 8) u72 72) u120 120),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1828,Z5988,Z1828,Z1828⟩,⟨(R (R Z2680 u120 120) u124 124),(R Z6855 u64 64),(R (R Z2680 u120 120) u124 124),(R (R Z2680 u120 120) u124 124)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R (R Z3994 u8 8) u72 72),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1316,Z5106,Z1316,Z1316⟩,⟨Z1974,Z6224,Z1974,Z1974⟩,⟨Z2956,Z7371,Z2956,Z2956⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4232,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1424,Z5322,Z1424,Z1424⟩,⟨(R u45 Z2301 45),Z6426,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R (R (R Z3312 u120 120) u124 124) u127 127),(R Z7538 u64 64),(R (R (R Z3312 u120 120) u124 124) u127 127),(R (R (R Z3312 u120 120) u124 124) u127 127)⟩⟩,⟨⟨Z960,(R Z4680 u120 120),Z960,Z960⟩,⟨(R u63 (R u29 Z1557 29) 63),(R Z5547 u120 120),(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u113 Z2512 113),Z6664,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3540,Z7754,Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3596,Z7789,(R u65 Z19 65)⟩,⟨Z998,(R (R Z4766 u8 8) u72 72),Z998,Z998⟩,⟨(R (R Z1632 u24 24) u64 64),(R Z5636 u106 106),(R (R Z1632 u24 24) u64 64),(R (R Z1632 u24 24) u64 64)⟩,⟨(R u113 Z2550 113),(R Z6710 u64 64),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u76 Z175 76),Z3813,(R u76 Z175 76),(R u76 Z175 76)⟩,⟨Z1160,(R (R Z4850 u8 8) u72 72),Z1160,Z1160⟩,⟨(R u108 Z1858 108),Z6036,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨Z2769,(R Z6944 u80 80),Z2769,Z2769⟩⟩,⟨⟨(R u76 Z486 76),(R (R (R Z4024 u8 8) u72 72) u106 106),(R u76 Z486 76),(R u76 Z486 76)⟩,⟨Z1349,(R Z5188 u120 120),Z1349,Z1349⟩,⟨Z2041,(R Z6308 u80 80),Z2041,Z2041⟩,⟨(R u63 Z3012 63),(R Z7438 u80 80),(R u63 Z3012 63),(R u63 Z3012 63)⟩⟩,⟨⟨Z729,Z4336,Z729,Z729⟩,⟨(R u29 Z1474 29),Z5380,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2331 45),Z6518,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3352,Z7597,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3649,Z7812,(R u1 Z37 1)⟩,⟨(R u88 Z1026 88),(R (R Z4786 u8 8) u72 72),(R u88 Z1026 88),(R u88 Z1026 88)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5757 u120 120),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2589 49),(R Z6791 u80 80),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z256,Z3866,Z256,Z256⟩,⟨(R u88 Z1182 88),(R (R Z4874 u8 8) u72 72),(R u88 Z1182 88),(R u88 Z1182 88)⟩,⟨Z1924,Z6092,Z1924,Z1924⟩,⟨(R u39 Z2803 39),Z7120,(R u39 Z2803 39),(R u39 Z2803 39)⟩⟩,⟨⟨(R u76 Z539 76),Z4124,(R u76 Z539 76),(R u76 Z539 76)⟩,⟨Z1370,Z5220,Z1370,Z1370⟩,⟨Z2156,(R Z6342 u80 80),Z2156,Z2156⟩,⟨(R u60 (R Z3076 u44 44) 60),(R Z7462 u80 80),(R u60 (R Z3076 u44 44) 60),(R u60 (R Z3076 u44 44) 60)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4492,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1496 93),Z5443,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2412 109),(R Z6566 u64 64),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3452,Z7706,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3710,(R Z7850 u64 64),(R u65 Z69 65)⟩,⟨(R u93 Z1077 93),(R (R Z4807 u8 8) u72 72),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1789,Z5956,Z1789,Z1789⟩,⟨(R u60 Z2637 60),Z6834,(R u60 Z2637 60),(R u60 Z2637 60)⟩⟩,⟨⟨Z298,(R Z3946 u106 106),Z298,Z298⟩,⟨(R u29 Z1261 29),Z5075,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z1957,(R Z6168 u64 64),Z1957,Z1957⟩,⟨Z2893,Z7285,Z2893,Z2893⟩⟩,⟨⟨(R u76 Z593 76),Z4202,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1408,(R Z5264 u120 120),Z1408,Z1408⟩,⟨(R u108 Z2221 108),Z6382,(R u108 Z2221 108),(R u108 Z2221 108)⟩,⟨Z3205,Z7495,Z3205,Z3205⟩⟩,⟨⟨Z923,(R Z4608 u120 120),Z923,Z923⟩,⟨(R u93 Z1529 93),Z5501,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R Z2485 u80 80),Z6608,(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3496,(R Z7732 u64 64),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3759,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1121 u24 24),(R (R Z4828 u8 8) u72 72),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1837,Z5996,Z1837,Z1837⟩,⟨(R u113 Z2713 113),Z6860,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z406,(R (R Z3999 u8 8) u72 72),Z406,Z406⟩,⟨Z1323,Z5115,Z1323,Z1323⟩,⟨(R u39 Z1983 39),Z6244,(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨Z2965,(R Z7391 u64 64),Z2965,Z2965⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4247,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R Z1434 u12 12),Z5335,(R Z1434 u12 12),(R Z1434 u12 12)⟩,⟨(R u109 Z2314 109),Z6434,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R (R Z3316 u120 120) u124 124),Z7543,(R (R Z3316 u120 120) u124 124),(R (R Z3316 u120 120) u124 124)⟩⟩,⟨⟨Z970,Z4703,Z970,Z970⟩,⟨(R u29 Z1567 29),(R Z5567 u106 106),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2516 113),Z6674,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3563,Z7760,Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3618,Z7794,(R u65 Z23 65)⟩,⟨Z1005,(R (R Z4771 u8 8) u72 72),Z1005,Z1005⟩,⟨(R u88 Z1643 88),(R Z5656 u106 106),(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R u113 Z2554 113),Z6766,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u76 Z187 76),Z3827,(R u76 Z187 76),(R u76 Z187 76)⟩,⟨(R Z1169 u24 24),(R (R (R Z4855 u8 8) u72 72) u120 120),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R u108 Z1862 108),Z6058,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R Z2781 u120 120),(R Z7015 u64 64),(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨(R u76 Z497 76),(R (R Z4029 u8 8) u72 72),(R u76 Z497 76),(R u76 Z497 76)⟩,⟨Z1354,Z5198,Z1354,Z1354⟩,⟨Z2067,(R Z6316 u80 80),Z2067,Z2067⟩,⟨(R (R Z3047 u124 124) u127 127),(R Z7444 u80 80),(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨Z767,(R Z4395 u106 106),Z767,Z767⟩,⟨(R u93 Z1484 93),(R Z5398 u106 106),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2335 45),(R Z6532 u64 64),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3359,Z7609,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3656,(R Z7817 u64 64),(R u1 Z41 1)⟩,⟨Z1030,(R (R Z4790 u8 8) u72 72),Z1030,Z1030⟩,⟨Z1735,(R Z5772 u106 106),Z1735,Z1735⟩,⟨(R u113 Z2603 113),Z6800,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R Z269 u8 8),Z3875,(R Z269 u8 8),(R Z269 u8 8)⟩,⟨(R u88 Z1228 88),(R (R (R Z4887 u8 8) u72 72) u106 106),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z1930,Z6126,Z1930,Z1930⟩,⟨(R (R Z2836 u103 103) u120 120),Z7148,(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨(R u76 Z544 76),Z4152,(R u76 Z544 76),(R u76 Z544 76)⟩,⟨Z1382,(R Z5228 u106 106),Z1382,Z1382⟩,⟨(R Z2160 u44 44),(R (R Z6348 u64 64) u80 80),(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z7467 u64 64) u80 80),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4536,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1501 29),(R Z5457 u106 106),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2450,Z6578,Z2450,Z2450⟩,⟨Z3460,Z7710,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3718,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1095,(R (R Z4813 u8 8) u72 72),Z1095,Z1095⟩,⟨Z1815,Z5966,Z1815,Z1815⟩,⟨(R u60 Z2648 60),Z6842,(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨(R u39 Z315 39),(R (R Z3982 u8 8) u72 72),(R u39 Z315 39),(R u39 Z315 39)⟩,⟨(R u93 Z1287 93),Z5090,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1963,Z6196,Z1963,Z1963⟩,⟨(R u113 Z2927 113),(R Z7292 u64 64),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u108 (R u76 Z601 76) 108),Z4210,(R u108 (R u76 Z601 76) 108),(R u108 (R u76 Z601 76) 108)⟩,⟨Z1412,(R Z5293 u106 106),Z1412,Z1412⟩,⟨Z2235,Z6396,Z2235,Z2235⟩,⟨Z3209,Z7517,Z3209,Z3209⟩⟩,⟨⟨Z931,(R Z4651 u106 106),Z931,Z931⟩,⟨(R u93 Z1533 93),Z5527,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u49 Z2498 49),Z6620,(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3505,Z7739,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3763,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1127,(R (R Z4833 u8 8) u72 72),Z1127,Z1127⟩,⟨(R u108 Z1846 108),Z6008,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2734,Z6871,Z2734,Z2734⟩⟩,⟨⟨(R u1 Z420 1),(R (R Z4006 u8 8) u72 72),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1329,(R Z5131 u106 106),Z1329,Z1329⟩,⟨(R u39 Z1990 39),Z6260,(R u39 Z1990 39),(R u39 Z1990 39)⟩,⟨(R (R Z2993 u106 106) u124 124),(R Z7398 u80 80),(R (R Z2993 u106 106) u124 124),(R (R Z2993 u106 106) u124 124)⟩⟩,⟨⟨Z685,Z4274,Z685,Z685⟩,⟨Z1444,Z5343,Z1444,Z1444⟩,⟨(R u109 Z2318 109),(R Z6446 u64 64),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3320,Z7554,Z3320,Z3320⟩⟩,⟨⟨Z980,(R (R Z4752 u8 8) u72 72),Z980,Z980⟩,⟨(R u93 Z1581 93),(R Z5582 u120 120),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2521 113),Z6681,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3570,(R Z7767 u64 64),Z3570,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3633,Z7804,(R u65 Z27 65)⟩,⟨Z1018,(R (R Z4775 u8 8) u72 72),Z1018,Z1018⟩,⟨Z1659,Z5670,Z1659,Z1659⟩,⟨(R u113 Z2558 113),(R Z6778 u64 64),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3841,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1173 u24 24),(R (R Z4862 u8 8) u72 72),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z1871,Z6068,Z1871,Z1871⟩,⟨Z2785,(R Z7030 u64 64),Z2785,Z2785⟩⟩,⟨⟨Z512,(R (R (R Z4034 u8 8) u72 72) u120 120),Z512,Z512⟩,⟨Z1358,Z5206,Z1358,Z1358⟩,⟨(R (R (R Z2081 u72 72) u103 103) u120 120),(R Z6328 u80 80),(R (R (R Z2081 u72 72) u103 103) u120 120),(R (R (R Z2081 u72 72) u103 103) u120 120)⟩,⟨(R Z3051 u127 127),(R Z7451 u80 80),(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨(R Z774 u80 80),Z4446,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u93 Z1488 93),Z5419,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2339 45),Z6540,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3382,(R Z7629 u64 64),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3675,Z7840,(R u1 Z45 1)⟩,⟨(R u88 Z1034 88),(R (R (R Z4795 u8 8) u72 72) u120 120),(R u88 Z1034 88),(R u88 Z1034 88)⟩,⟨Z1751,(R (R Z5798 u106 106) u120 120),Z1751,Z1751⟩,⟨(R u113 Z2613 113),Z6807,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z282,Z3879,Z282,Z282⟩,⟨(R (R u88 Z1249 88) u120 120),(R (R (R Z4894 u8 8) u72 72) u120 120),(R (R u88 Z1249 88) u120 120),(R (R u88 Z1249 88) u120 120)⟩,⟨Z1939,Z6146,Z1939,Z1939⟩,⟨Z2841,(R Z7166 u64 64),Z2841,Z2841⟩⟩,⟨⟨(R u76 Z548 76),Z4167,(R u76 Z548 76),(R u76 Z548 76)⟩,⟨Z1391,Z5235,Z1391,Z1391⟩,⟨Z2204,Z6360,Z2204,Z2204⟩,⟨(R (R Z3180 u61 61) u64 64),(R (R Z7482 u64 64) u80 80),(R (R Z3180 u61 61) u64 64),(R (R Z3180 u61 61) u64 64)⟩⟩,⟨⟨Z883,(R Z4564 u106 106),Z883,Z883⟩,⟨(R u29 Z1505 29),(R Z5466 u106 106),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R (R (R Z2460 u44 44) u47 47) u64 64),Z6586,(R (R (R Z2460 u44 44) u47 47) u64 64),(R (R (R Z2460 u44 44) u47 47) u64 64)⟩,⟨Z3465,(R Z7722 u64 64),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3733,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1112,(R (R Z4817 u8 8) u72 72),Z1112,Z1112⟩,⟨Z1821,Z5974,Z1821,Z1821⟩,⟨(R (R Z2676 u120 120) u124 124),(R Z6847 u64 64),(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩⟩,⟨⟨Z340,(R (R Z3988 u8 8) u72 72),Z340,Z340⟩,⟨Z1307,Z5097,Z1307,Z1307⟩,⟨Z1969,Z6212,Z1969,Z1969⟩,⟨Z2946,Z7323,Z2946,Z2946⟩⟩,⟨⟨(R u108 (R u76 Z611 76) 108),(R Z4227 u106 106),(R u108 (R u76 Z611 76) 108),(R u108 (R u76 Z611 76) 108)⟩,⟨(R u60 Z1417 60),(R Z5308 u120 120),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u108 (R u76 Z2286 76) 108),Z6408,(R u108 (R u76 Z2286 76) 108),(R u108 (R u76 Z2286 76) 108)⟩,⟨(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64),(R Z7521 u64 64),(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64),(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64)⟩⟩,⟨⟨Z936,(R (R Z4659 u106 106) u120 120),Z936,Z936⟩,⟨Z1553,Z5537,Z1553,Z1553⟩,⟨(R u113 Z2508 113),Z6656,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3530,Z7744,Z3530,Z3530⟩⟩⟩,⟨⟨⟨Z139,Z3773,Z139,Z139⟩,⟨(R u88 Z1134 88),(R (R Z4839 u8 8) u72 72),(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z1850,Z6016,Z1850,Z1850⟩,⟨Z2744,Z6876,Z2744,Z2744⟩⟩,⟨⟨Z455,(R (R Z4010 u8 8) u72 72),Z455,Z455⟩,⟨Z1335,Z5142,Z1335,Z1335⟩,⟨(R (R u39 Z2001 39) u47 47),Z6284,(R (R u39 Z2001 39) u47 47),(R (R u39 Z2001 39) u47 47)⟩,⟨(R (R Z2998 u106 106) u124 124),(R Z7409 u80 80),(R (R Z2998 u106 106) u124 124),(R (R Z2998 u106 106) u124 124)⟩⟩,⟨⟨Z695,Z4280,Z695,Z695⟩,⟨(R u76 Z1453 76),(R Z5356 u106 106),(R u76 Z1453 76),(R u76 Z1453 76)⟩,⟨(R u109 Z2322 109),Z6498,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3328,(R Z7565 u64 64),Z3328,Z3328⟩⟩,⟨⟨Z985,(R (R Z4756 u8 8) u72 72),Z985,Z985⟩,⟨(R u93 Z1593 93),Z5599,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2525 49),Z6692,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3578,Z7772,Z3578,Z3578⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3593,Z7784,(R u1 Z5 1)⟩,⟨Z992,(R (R Z4762 u8 8) u72 72),Z992,Z992⟩,⟨(R Z1629 u64 64),Z5615,(R Z1629 u64 64),(R Z1629 u64 64)⟩,⟨(R u49 Z2531 49),Z6704,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R Z165 u12 12),Z3799,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1140,(R (R (R Z4845 u8 8) u72 72) u120 120),Z1140,Z1140⟩,⟨(R u108 Z1855 108),(R Z6026 u64 64),(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨Z2755,(R Z6883 u64 64),Z2755,Z2755⟩⟩,⟨⟨Z478,(R (R Z4016 u8 8) u72 72),Z478,Z478⟩,⟨Z1346,Z5163,Z1346,Z1346⟩,⟨(R u39 Z2035 39),(R Z6298 u80 80),(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨(R u63 (R u60 Z3005 60) 63),(R Z7434 u80 80),(R u63 (R u60 Z3005 60) 63),(R u63 (R u60 Z3005 60) 63)⟩⟩,⟨⟨(R Z721 u80 80),Z4308,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u29 Z1470 29),(R Z5375 u106 106),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2328 109),Z6512,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3339,Z7586,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3642,Z7809,(R u65 Z34 65)⟩,⟨Z1023,(R (R Z4782 u8 8) u72 72),Z1023,Z1023⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5734 u106 106) u120 120),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2579 49),(R Z6784 u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z244,Z3861,Z244,Z244⟩,⟨(R u88 Z1179 88),(R (R Z4870 u8 8) u72 72),(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨(R u45 (R u39 Z1886 39) 45),Z6082,(R u45 (R u39 Z1886 39) 45),(R u45 (R u39 Z1886 39) 45)⟩,⟨(R u63 Z2796 63),(R Z7080 u80 80),(R u63 Z2796 63),(R u63 Z2796 63)⟩⟩,⟨⟨(R Z534 u12 12),(R (R Z4043 u8 8) u72 72),(R Z534 u12 12),(R Z534 u12 12)⟩,⟨Z1365,Z5216,Z1365,Z1365⟩,⟨Z2145,(R Z6338 u80 80),Z2145,Z2145⟩,⟨(R (R u60 (R Z3073 u44 44) 60) u64 64),(R Z7458 u80 80),(R (R u60 (R Z3073 u44 44) 60) u64 64),(R (R u60 (R Z3073 u44 44) 60) u64 64)⟩⟩,⟨⟨Z793,(R Z4487 u106 106),Z793,Z793⟩,⟨(R u93 Z1493 93),(R Z5436 u106 106),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2364 109),Z6556,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3424,(R Z7696 u64 64),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3691,(R Z7847 u64 64),(R u65 Z66 65)⟩,⟨(R u29 Z1056 29),(R (R Z4803 u8 8) u72 72),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R Z1763 u106 106),(R Z5864 u120 120),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2626,(R Z6817 u64 64),Z2626,Z2626⟩⟩,⟨⟨(R Z295 u72 72),Z3884,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1254,Z5059,Z1254,Z1254⟩,⟨Z1948,Z6156,Z1948,Z1948⟩,⟨(R (R Z2864 u24 24) u64 64),Z7207,(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨Z557,Z4183,Z557,Z557⟩,⟨Z1403,Z5256,Z1403,Z1403⟩,⟨(R u108 Z2217 108),Z6372,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3196,(R (R Z7488 u64 64) u80 80),Z3196,Z3196⟩⟩,⟨⟨Z906,(R Z4593 u106 106),Z906,Z906⟩,⟨(R u29 Z1510 29),(R (R Z5490 u106 106) u120 120),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u108 Z2473 108),(R Z6598 u64 64),(R u108 Z2473 108),(R u108 Z2473 108)⟩,⟨Z3491,(R Z7729 u64 64),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3741,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1118 u24 24),(R (R Z4824 u8 8) u72 72),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1830,Z5990,Z1830,Z1830⟩,⟨(R u49 Z2682 49),Z6857,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),(R (R Z3995 u8 8) u72 72),(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨Z1318,(R Z5108 u106 106),Z1318,Z1318⟩,⟨Z1975,(R Z6230 u64 64),Z1975,Z1975⟩,⟨(R u60 Z2958 60),(R Z7376 u64 64),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4236,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u60 Z1426 60),Z5325,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u45 Z2306 45),Z6428,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R (R Z3313 u124 124) u127 127),Z7540,(R (R Z3313 u124 124) u127 127),(R (R Z3313 u124 124) u127 127)⟩⟩,⟨⟨Z962,Z4686,Z962,Z962⟩,⟨(R u29 Z1564 29),Z5549,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2513 113),Z6666,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3542,Z7756,Z3542,Z3542⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3613,(R Z7790 u64 64),(R u65 Z20 65)⟩,⟨Z999,(R (R Z4768 u8 8) u72 72),Z999,Z999⟩,⟨(R u88 Z1637 88),Z5645,(R u88 Z1637 88),(R u88 Z1637 88)⟩,⟨(R u113 Z2551 113),(R Z6712 u64 64),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u76 Z176 76),Z3816,(R u76 Z176 76),(R u76 Z176 76)⟩,⟨Z1164,(R (R (R Z4852 u8 8) u72 72) u106 106),Z1164,Z1164⟩,⟨(R u108 Z1859 108),(R Z6042 u80 80),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨Z2777,(R Z7008 u64 64),Z2777,Z2777⟩⟩,⟨⟨(R u76 Z488 76),(R (R Z4026 u8 8) u72 72),(R u76 Z488 76),(R u76 Z488 76)⟩,⟨Z1350,Z5193,Z1350,Z1350⟩,⟨Z2044,(R Z6310 u80 80),Z2044,Z2044⟩,⟨(R u63 Z3016 63),(R Z7439 u80 80),(R u63 Z3016 63),(R u63 Z3016 63)⟩⟩,⟨⟨(R Z747 u47 47),(R Z4356 u120 120),(R Z747 u47 47),(R Z747 u47 47)⟩,⟨(R u29 Z1475 29),(R Z5383 u106 106),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u45 Z2332 45),Z6520,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3353,(R Z7604 u64 64),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3651,Z7813,(R u1 Z38 1)⟩,⟨(R u88 Z1027 88),(R (R Z4787 u8 8) u72 72),(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨Z1712,Z5759,Z1712,Z1712⟩,⟨(R u49 Z2590 49),Z6793,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z264,Z3868,Z264,Z264⟩,⟨(R u88 Z1184 88),(R (R (R Z4883 u8 8) u72 72) u106 106),(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨Z1925,(R Z6100 u64 64),Z1925,Z1925⟩,⟨(R u63 (R u39 Z2807 39) 63),(R Z7136 u64 64),(R u63 (R u39 Z2807 39) 63),(R u63 (R u39 Z2807 39) 63)⟩⟩,⟨⟨(R u76 Z541 76),Z4136,(R u76 Z541 76),(R u76 Z541 76)⟩,⟨Z1374,Z5223,Z1374,Z1374⟩,⟨(R Z2157 u44 44),(R Z6344 u80 80),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R (R u60 (R Z3077 u44 44) 60) u64 64),(R Z7463 u80 80),(R (R u60 (R Z3077 u44 44) 60) u64 64),(R (R u60 (R Z3077 u44 44) 60) u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4500 u120 120),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1497 93),(R Z5447 u106 106),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2421 109),(R Z6568 u64 64),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3454,Z7707,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3712,(R Z7851 u64 64),(R u65 Z70 65)⟩,⟨(R u93 Z1082 93),(R (R Z4808 u8 8) u72 72),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z1812 u103 103),Z5958,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u60 Z2639 60),Z6836,(R u60 Z2639 60),(R u60 Z2639 60)⟩⟩,⟨⟨(R Z299 u72 72),(R (R Z3978 u8 8) u72 72),(R Z299 u72 72),(R Z299 u72 72)⟩,⟨Z1278,Z5079,Z1278,Z1278⟩,⟨Z1960,Z6184,Z1960,Z1960⟩,⟨(R u49 Z2895 49),(R Z7286 u64 64),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u108 (R u76 Z595 76) 108),Z4204,(R u108 (R u76 Z595 76) 108),(R u108 (R u76 Z595 76) 108)⟩,⟨Z1409,Z5266,Z1409,Z1409⟩,⟨(R u108 Z2223 108),Z6384,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3206,Z7496,Z3206,Z3206⟩⟩,⟨⟨Z924,Z4615,Z924,Z924⟩,⟨(R u93 Z1530 93),Z5521,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u49 Z2490 49),Z6610,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3498,Z7733,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3760,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u88 Z1122 88),(R (R Z4829 u8 8) u72 72),(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨(R Z1839 u44 44),Z5998,(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R u113 Z2714 113),Z6861,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4000 u8 8) u72 72),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1324,(R Z5123 u120 120),Z1324,Z1324⟩,⟨(R u39 Z1984 39),Z6250,(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨Z2966,(R Z7394 u64 64),Z2966,Z2966⟩⟩,⟨⟨Z671,Z4248,Z671,Z671⟩,⟨Z1440,(R Z5336 u120 120),Z1440,Z1440⟩,⟨(R u109 Z2315 109),Z6436,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3317,Z7544,Z3317,Z3317⟩⟩,⟨⟨Z971,(R Z4715 u120 120),Z971,Z971⟩,⟨(R u63 (R u29 Z1568 29) 63),(R (R Z5568 u106 106) u120 120),(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u113 Z2517 113),Z6676,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3564,Z7761,Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3619,(R Z7795 u64 64),(R u65 Z24 65)⟩,⟨Z1009,(R (R Z4772 u8 8) u72 72),Z1009,Z1009⟩,⟨(R u88 Z1647 88),Z5661,(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u113 Z2555 113),Z6770,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R Z190 u72 72),Z3829,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R Z1170 u24 24),(R (R Z4857 u8 8) u72 72),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1863,Z6060,Z1863,Z1863⟩,⟨(R Z2782 u120 120),Z7022,(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨(R u76 Z499 76),(R (R Z4030 u8 8) u72 72),(R u76 Z499 76),(R u76 Z499 76)⟩,⟨Z1355,Z5199,Z1355,Z1355⟩,⟨(R (R Z2077 u103 103) u120 120),(R Z6318 u80 80),(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨(R (R Z3048 u124 124) u127 127),(R Z7445 u80 80),(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨(R Z771 u80 80),Z4424,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u93 Z1485 93),(R (R Z5399 u106 106) u120 120),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2336 45),Z6534,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3373,Z7610,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3671,Z7835,(R u1 Z42 1)⟩,⟨Z1031,(R (R (R Z4792 u8 8) u72 72) u106 106),Z1031,Z1031⟩,⟨Z1736,Z5774,Z1736,Z1736⟩,⟨(R u113 Z2604 113),Z6801,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R Z270 u8 8),Z3876,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R u88 Z1229 88),(R (R Z4889 u8 8) u72 72),(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨Z1931,Z6132,Z1931,Z1931⟩,⟨(R (R (R Z2837 u103 103) u120 120) u127 127),Z7149,(R (R (R Z2837 u103 103) u120 120) u127 127),(R (R (R Z2837 u103 103) u120 120) u127 127)⟩⟩,⟨⟨(R u76 Z545 76),Z4155,(R u76 Z545 76),(R u76 Z545 76)⟩,⟨Z1383,Z5230,Z1383,Z1383⟩,⟨(R Z2162 u44 44),Z6350,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7474 u80 80),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4547,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1502 29),Z5458,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R (R (R Z2456 u44 44) u47 47) u64 64),Z6580,(R (R (R Z2456 u44 44) u47 47) u64 64),(R (R (R Z2456 u44 44) u47 47) u64 64)⟩,⟨Z3462,Z7718,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3719,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1101,(R (R Z4814 u8 8) u72 72),Z1101,Z1101⟩,⟨(R Z1817 u103 103),Z5968,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2651,Z6843,Z2651,Z2651⟩⟩,⟨⟨(R u39 Z316 39),(R (R Z3983 u8 8) u72 72),(R u39 Z316 39),(R u39 Z316 39)⟩,⟨(R u93 Z1292 93),Z5091,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1965,Z6200,Z1965,Z1965⟩,⟨(R u113 Z2928 113),(R Z7301 u80 80),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u76 Z605 76),Z4212,(R u76 Z605 76),(R u76 Z605 76)⟩,⟨Z1413,(R (R Z5294 u106 106) u120 120),Z1413,Z1413⟩,⟨Z2241,(R Z6398 u64 64),Z2241,Z2241⟩,⟨(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64),Z7518,(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64),(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64)⟩⟩,⟨⟨Z932,(R Z4652 u106 106),Z932,Z932⟩,⟨(R u93 Z1534 93),(R Z5528 u120 120),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u49 Z2505 49),Z6624,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3506,(R Z7740 u64 64),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3764,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1131,(R (R (R Z4834 u8 8) u72 72) u120 120),Z1131,Z1131⟩,⟨Z1847,Z6010,Z1847,Z1847⟩,⟨Z2736,Z6872,Z2736,Z2736⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4007 u8 8) u72 72),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1330,Z5136,Z1330,Z1330⟩,⟨(R u39 Z1993 39),Z6270,(R u39 Z1993 39),(R u39 Z1993 39)⟩,⟨(R Z2994 u124 124),(R Z7400 u80 80),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z686,Z4275,Z686,Z686⟩,⟨(R u76 Z1445 76),(R Z5345 u106 106),(R u76 Z1445 76),(R u76 Z1445 76)⟩,⟨(R u109 Z2319 109),(R Z6448 u64 64),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3323,Z7558,Z3323,Z3323⟩⟩,⟨⟨Z982,(R (R Z4753 u8 8) u72 72),Z982,Z982⟩,⟨(R u93 Z1582 93),(R Z5591 u106 106),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2522,Z6682,Z2522,Z2522⟩,⟨Z3572,(R Z7768 u64 64),Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3635,Z7805,(R u65 Z28 65)⟩,⟨Z1019,(R (R (R Z4777 u8 8) u72 72) u106 106),Z1019,Z1019⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5691 u106 106),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2575,(R Z6779 u80 80),Z2575,Z2575⟩⟩,⟨⟨(R u65 Z226 65),Z3854,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1174,(R (R Z4863 u8 8) u72 72),Z1174,Z1174⟩,⟨(R u45 (R u39 Z1873 39) 45),Z6070,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R Z2786 u120 120),(R Z7033 u64 64),(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨Z524,(R (R (R Z4035 u8 8) u72 72) u120 120),Z524,Z524⟩,⟨Z1359,Z5208,Z1359,Z1359⟩,⟨(R (R Z2082 u72 72) u120 120),(R Z6330 u80 80),(R (R Z2082 u72 72) u120 120),(R (R Z2082 u72 72) u120 120)⟩,⟨(R u60 Z3054 60),(R (R Z7452 u64 64) u80 80),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨Z776,Z4448,Z776,Z776⟩,⟨(R u93 Z1489 93),Z5426,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2357 109),Z6546,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3413,Z7630,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3680,(R Z7841 u64 64),(R u65 Z62 65)⟩,⟨Z1035,(R (R Z4799 u8 8) u72 72),Z1035,Z1035⟩,⟨(R Z1759 u106 106),(R Z5800 u106 106),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u113 Z2614 113),Z6809,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z290,Z3880,Z290,Z290⟩,⟨(R (R u88 (R Z1250 u72 72) 88) u120 120),(R (R Z4896 u8 8) u72 72),(R (R u88 (R Z1250 u72 72) 88) u120 120),(R (R u88 (R Z1250 u72 72) 88) u120 120)⟩,⟨Z1940,Z6148,Z1940,Z1940⟩,⟨Z2843,(R Z7169 u64 64),Z2843,Z2843⟩⟩,⟨⟨Z551,Z4168,Z551,Z551⟩,⟨Z1394,Z5236,Z1394,Z1394⟩,⟨Z2209,Z6362,Z2209,Z2209⟩,⟨(R (R Z3181 u61 61) u64 64),(R Z7484 u80 80),(R (R Z3181 u61 61) u64 64),(R (R Z3181 u61 61) u64 64)⟩⟩,⟨⟨Z894,Z4568,Z894,Z894⟩,⟨(R u29 Z1506 29),Z5468,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u108 Z2466 108),Z6588,(R u108 Z2466 108),(R u108 Z2466 108)⟩,⟨Z3471,Z7723,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3735,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1113,(R (R (R Z4819 u8 8) u72 72) u106 106),Z1113,Z1113⟩,⟨Z1822,Z5978,Z1822,Z1822⟩,⟨(R Z2677 u120 120),Z6848,(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨Z343,(R (R Z3990 u8 8) u72 72),Z343,Z343⟩,⟨Z1309,Z5100,Z1309,Z1309⟩,⟨Z1971,Z6214,Z1971,Z1971⟩,⟨(R u60 Z2947 60),Z7345,(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨(R (R u76 Z612 76) u80 80),(R Z4228 u106 106),(R (R u76 Z612 76) u80 80),(R (R u76 Z612 76) u80 80)⟩,⟨Z1418,Z5313,Z1418,Z1418⟩,⟨(R (R u108 (R Z2289 u106 106) 108) u124 124),Z6412,(R (R u108 (R Z2289 u106 106) 108) u124 124),(R (R u108 (R Z2289 u106 106) 108) u124 124)⟩,⟨(R u63 (R (R Z3237 u47 47) u61 61) 63),Z7523,(R u63 (R (R Z3237 u47 47) u61 61) 63),(R u63 (R (R Z3237 u47 47) u61 61) 63)⟩⟩,⟨⟨Z941,(R (R Z4660 u106 106) u120 120),Z941,Z941⟩,⟨(R u29 Z1554 29),(R Z5538 u120 120),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2509 113),Z6658,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3531,Z7745,Z3531,Z3531⟩⟩⟩,⟨⟨⟨Z141,Z3774,Z141,Z141⟩,⟨(R u88 Z1135 88),(R (R Z4840 u8 8) u72 72),(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨Z1851,Z6018,Z1851,Z1851⟩,⟨Z2748,(R Z6877 u64 64),Z2748,Z2748⟩⟩,⟨⟨Z459,(R (R Z4011 u8 8) u72 72),Z459,Z459⟩,⟨Z1341,(R Z5144 u120 120),Z1341,Z1341⟩,⟨(R (R u39 Z2002 39) u47 47),Z6288,(R (R u39 Z2002 39) u47 47),(R (R u39 Z2002 39) u47 47)⟩,⟨Z2999,(R (R Z7410 u64 64) u80 80),Z2999,Z2999⟩⟩,⟨⟨Z696,(R Z4285 u106 106),Z696,Z696⟩,⟨(R u76 Z1456 76),Z5357,(R u76 Z1456 76),(R u76 Z1456 76)⟩,⟨(R u109 Z2323 109),Z6500,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3331,(R Z7566 u64 64),Z3331,Z3331⟩⟩,⟨⟨Z986,(R (R Z4757 u8 8) u72 72),Z986,Z986⟩,⟨Z1606,(R Z5601 u106 106),Z1606,Z1606⟩,⟨(R u49 Z2526 49),Z6694,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3579,Z7773,Z3579,Z3579⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3594,Z7785,(R u1 Z15 1)⟩,⟨Z993,(R (R Z4763 u8 8) u72 72),Z993,Z993⟩,⟨(R (R Z1630 u24 24) u64 64),(R Z5618 u106 106),(R (R Z1630 u24 24) u64 64),(R (R Z1630 u24 24) u64 64)⟩,⟨(R u49 Z2532 49),(R Z6706 u64 64),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R (R Z166 u8 8) u12 12),Z3800,(R (R Z166 u8 8) u12 12),(R (R Z166 u8 8) u12 12)⟩,⟨Z1146,(R (R Z4847 u8 8) u72 72),Z1146,Z1146⟩,⟨Z1856,(R Z6028 u64 64),Z1856,Z1856⟩,⟨Z2757,Z6915,Z2757,Z2757⟩⟩,⟨⟨(R Z480 u12 12),(R (R (R Z4022 u8 8) u72 72) u106 106),(R Z480 u12 12),(R Z480 u12 12)⟩,⟨Z1347,(R Z5172 u106 106),Z1347,Z1347⟩,⟨(R u39 Z2036 39),(R Z6300 u80 80),(R u39 Z2036 39),(R u39 Z2036 39)⟩,⟨(R u63 (R u60 Z3006 60) 63),(R Z7435 u80 80),(R u63 (R u60 Z3006 60) 63),(R u63 (R u60 Z3006 60) 63)⟩⟩,⟨⟨Z722,Z4324,Z722,Z722⟩,⟨(R u29 Z1471 29),Z5376,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨Z2329,Z6514,Z2329,Z2329⟩,⟨Z3341,(R Z7587 u64 64),Z3341,Z3341⟩⟩⟩,⟨⟨⟨Z35,Z3644,Z7810,Z35⟩,⟨Z1024,(R (R Z4784 u8 8) u72 72),Z1024,Z1024⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5736 u106 106),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2587 49),(R Z6785 u80 80),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z247,Z3863,Z247,Z247⟩,⟨(R u88 Z1180 88),(R (R Z4871 u8 8) u72 72),(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨(R u109 Z1906 109),Z6084,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u39 Z2797 39),(R (R Z7081 u64 64) u80 80),(R u39 Z2797 39),(R u39 Z2797 39)⟩⟩,⟨⟨(R Z536 u12 12),(R (R Z4044 u8 8) u72 72),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨Z1368,Z5217,Z1368,Z1368⟩,⟨Z2146,(R Z6340 u80 80),Z2146,Z2146⟩,⟨(R (R u60 Z3074 60) u64 64),(R Z7459 u80 80),(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨(R (R Z798 u8 8) u12 12),(R Z4488 u106 106),(R (R Z798 u8 8) u12 12),(R (R Z798 u8 8) u12 12)⟩,⟨(R u93 Z1494 93),(R Z5439 u120 120),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2365 109),Z6560,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3427,Z7697,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3707,(R Z7848 u64 64),(R u65 Z67 65)⟩,⟨(R u93 Z1070 93),(R (R Z4804 u8 8) u72 72),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1765,Z5942,Z1765,Z1765⟩,⟨Z2628,Z6831,Z2628,Z2628⟩⟩,⟨⟨(R Z296 u72 72),Z3885,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R u29 Z1255 29),Z5064,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1951,Z6160,Z1951,Z1951⟩,⟨(R (R Z2865 u24 24) u64 64),Z7255,(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨Z558,Z4184,Z558,Z558⟩,⟨Z1406,Z5259,Z1406,Z1406⟩,⟨(R u108 Z2219 108),Z6378,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3197,Z7490,Z3197,Z3197⟩⟩,⟨⟨Z907,(R Z4595 u106 106),Z907,Z907⟩,⟨(R u93 Z1527 93),(R Z5492 u106 106),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨Z2475,(R Z6600 u64 64),Z2475,Z2475⟩,⟨Z3493,Z7730,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3756,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1119 u24 24),(R (R Z4826 u8 8) u72 72),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1831,Z5992,Z1831,Z1831⟩,⟨(R Z2705 u61 61),Z6858,(R Z2705 u61 61),(R Z2705 u61 61)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),(R (R Z3996 u8 8) u72 72),(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨Z1321,Z5109,Z1321,Z1321⟩,⟨Z1976,(R Z6232 u64 64),Z1976,Z1976⟩,⟨(R u60 Z2959 60),Z7384,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4238 u120 120),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u60 Z1428 60),Z5328,(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R (R (R u45 Z2312 45) u47 47) u61 61),Z6430,(R (R (R u45 Z2312 45) u47 47) u61 61),(R (R (R u45 Z2312 45) u47 47) u61 61)⟩,⟨(R (R Z3314 u120 120) u127 127),Z7541,(R (R Z3314 u120 120) u127 127),(R (R Z3314 u120 120) u127 127)⟩⟩,⟨⟨Z967,Z4687,Z967,Z967⟩,⟨(R u29 Z1565 29),(R Z5552 u106 106),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2514 113),Z6668,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3543,Z7757,Z3543,Z3543⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3614,Z7792,(R u65 Z21 65)⟩,⟨Z1003,(R (R Z4769 u8 8) u72 72),Z1003,Z1003⟩,⟨Z1639,Z5653,Z1639,Z1639⟩,⟨(R u113 Z2552 113),Z6726,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u76 Z182 76),Z3823,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1165,(R (R Z4853 u8 8) u72 72),Z1165,Z1165⟩,⟨Z1860,(R Z6044 u80 80),Z1860,Z1860⟩,⟨Z2778,Z7010,Z2778,Z2778⟩⟩,⟨⟨Z491,(R (R Z4027 u8 8) u72 72),Z491,Z491⟩,⟨Z1351,Z5196,Z1351,Z1351⟩,⟨Z2047,(R Z6312 u80 80),Z2047,Z2047⟩,⟨(R u63 Z3018 63),(R Z7442 u80 80),(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩,⟨⟨(R Z748 u47 47),Z4364,(R Z748 u47 47),(R Z748 u47 47)⟩,⟨(R u29 Z1477 29),(R Z5386 u120 120),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2333 45),Z6524,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3355,Z7606,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3652,Z7815,(R u1 Z39 1)⟩,⟨(R u88 Z1028 88),(R (R Z4788 u8 8) u72 72),(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨Z1723,(R Z5768 u106 106),Z1723,Z1723⟩,⟨(R u49 Z2591 49),Z6795,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z267,Z3873,Z267,Z267⟩,⟨Z1193,(R (R (R Z4884 u8 8) u72 72) u106 106),Z1193,Z1193⟩,⟨Z1927,(R Z6112 u80 80),Z1927,Z1927⟩,⟨(R (R (R Z2834 u103 103) u120 120) u127 127),(R Z7144 u64 64),(R (R (R Z2834 u103 103) u120 120) u127 127),(R (R (R Z2834 u103 103) u120 120) u127 127)⟩⟩,⟨⟨(R u76 Z542 76),Z4144,(R u76 Z542 76),(R u76 Z542 76)⟩,⟨Z1380,Z5224,Z1380,Z1380⟩,⟨(R Z2158 u44 44),(R (R Z6345 u64 64) u80 80),(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R (R u60 (R Z3078 u44 44) 60) u64 64),(R Z7464 u80 80),(R (R u60 (R Z3078 u44 44) 60) u64 64),(R (R u60 (R Z3078 u44 44) 60) u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4527 u106 106),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1498 93),(R Z5450 u120 120),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R (R Z2433 u103 103) u127 127),Z6570,(R (R Z2433 u103 103) u127 127),(R (R Z2433 u103 103) u127 127)⟩,⟨Z3456,Z7708,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3715,(R Z7852 u64 64),(R u65 Z71 65)⟩,⟨(R u93 Z1083 93),(R (R (R Z4809 u8 8) u72 72) u120 120),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R Z1813 u103 103),Z5960,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u60 Z2645 60),(R Z6838 u64 64),(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨Z300,(R (R Z3979 u8 8) u72 72),Z300,Z300⟩,⟨(R u93 Z1281 93),(R Z5081 u106 106),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1961,Z6190,Z1961,Z1961⟩,⟨(R Z2916 u61 61),(R Z7289 u64 64),(R Z2916 u61 61),(R Z2916 u61 61)⟩⟩,⟨⟨(R u76 Z599 76),Z4207,(R u76 Z599 76),(R u76 Z599 76)⟩,⟨Z1410,(R Z5278 u106 106),Z1410,Z1410⟩,⟨(R u108 Z2224 108),Z6386,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3207,Z7514,Z3207,Z3207⟩⟩,⟨⟨Z926,Z4616,Z926,Z926⟩,⟨(R u93 Z1531 93),(R Z5525 u106 106),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2493 49),Z6612,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3500,Z7736,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3761,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u88 Z1124 88),(R (R (R Z4831 u8 8) u72 72) u106 106),(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨(R Z1842 u44 44),Z6000,(R Z1842 u44 44),(R Z1842 u44 44)⟩,⟨(R u113 Z2720 113),(R Z6862 u64 64),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4002 u8 8) u72 72),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1327,Z5127,Z1327,Z1327⟩,⟨(R u39 Z1987 39),Z6252,(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨Z2979,Z7395,Z2979,Z2979⟩⟩,⟨⟨Z682,Z4266,Z682,Z682⟩,⟨Z1441,Z5340,Z1441,Z1441⟩,⟨(R u109 Z2316 109),Z6440,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3318,(R Z7545 u64 64),Z3318,Z3318⟩⟩,⟨⟨Z972,(R Z4716 u120 120),Z972,Z972⟩,⟨(R u63 (R u29 Z1569 29) 63),(R Z5570 u106 106),(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u113 Z2518 113),Z6678,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3566,(R Z7762 u64 64),Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3620,(R Z7796 u64 64),(R u65 Z25 65)⟩,⟨(R u88 Z1016 88),(R (R Z4773 u8 8) u72 72),(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨(R u88 Z1650 88),Z5663,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u113 Z2556 113),Z6771,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z194,Z3830,Z194,Z194⟩,⟨(R Z1171 u24 24),(R (R Z4859 u8 8) u72 72),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨(R u108 Z1864 108),Z6062,(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨(R Z2783 u120 120),Z7024,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z502,(R (R Z4031 u8 8) u72 72),Z502,Z502⟩,⟨Z1356,(R Z5201 u106 106),Z1356,Z1356⟩,⟨(R (R (R Z2079 u72 72) u103 103) u120 120),(R Z6320 u80 80),(R (R (R Z2079 u72 72) u103 103) u120 120),(R (R (R Z2079 u72 72) u103 103) u120 120)⟩,⟨(R Z3049 u124 124),(R Z7447 u80 80),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R Z772 u80 80),Z4432,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u93 Z1486 93),(R Z5401 u106 106),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2337 45),Z6536,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3375,Z7618,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3672,(R Z7836 u64 64),(R u1 Z43 1)⟩,⟨(R u88 Z1032 88),(R (R Z4793 u8 8) u72 72),(R u88 Z1032 88),(R u88 Z1032 88)⟩,⟨Z1737,Z5781,Z1737,Z1737⟩,⟨(R u113 Z2605 113),Z6802,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z273 u8 8),Z3877,(R Z273 u8 8),(R Z273 u8 8)⟩,⟨(R u88 Z1232 88),(R (R (R Z4890 u8 8) u72 72) u120 120),(R u88 Z1232 88),(R u88 Z1232 88)⟩,⟨Z1936,Z6136,Z1936,Z1936⟩,⟨(R (R (R Z2838 u103 103) u120 120) u127 127),Z7160,(R (R (R Z2838 u103 103) u120 120) u127 127),(R (R (R Z2838 u103 103) u120 120) u127 127)⟩⟩,⟨⟨(R u76 Z546 76),Z4156,(R u76 Z546 76),(R u76 Z546 76)⟩,⟨Z1386,(R Z5231 u120 120),Z1386,Z1386⟩,⟨Z2189,Z6352,Z2189,Z2189⟩,⟨Z3158,(R Z7477 u80 80),Z3158,Z3158⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4553,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1503 29),Z5459,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R (R (R Z2458 u44 44) u47 47) u64 64),Z6582,(R (R (R Z2458 u44 44) u47 47) u64 64),(R (R (R Z2458 u44 44) u47 47) u64 64)⟩,⟨Z3463,Z7719,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3721,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1102,(R (R Z4815 u8 8) u72 72),Z1102,Z1102⟩,⟨Z1818,(R Z5970 u80 80),Z1818,Z1818⟩,⟨Z2670,Z6845,Z2670,Z2670⟩⟩,⟨⟨(R u39 Z320 39),(R (R Z3984 u8 8) u72 72),(R u39 Z320 39),(R u39 Z320 39)⟩,⟨(R u93 Z1293 93),(R Z5095 u106 106),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1966,Z6204,Z1966,Z1966⟩,⟨(R u113 Z2933 113),(R Z7305 u80 80),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u108 (R u76 Z606 76) 108),Z4216,(R u108 (R u76 Z606 76) 108),(R u108 (R u76 Z606 76) 108)⟩,⟨Z1414,(R Z5296 u106 106),Z1414,Z1414⟩,⟨(R u108 (R u76 Z2275 76) 108),(R Z6400 u64 64),(R u108 (R u76 Z2275 76) 108),(R u108 (R u76 Z2275 76) 108)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z7519,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨Z933,(R Z4655 u106 106),Z933,Z933⟩,⟨(R u93 Z1535 93),(R Z5535 u106 106),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2506 113),(R Z6628 u64 64),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3527,Z7742,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3765,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u88 Z1132 88),(R (R Z4836 u8 8) u72 72),(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨Z1848,Z6012,Z1848,Z1848⟩,⟨Z2737,(R Z6873 u64 64),Z2737,Z2737⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4008 u8 8) u72 72),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1332,Z5139,Z1332,Z1332⟩,⟨(R u39 Z1996 39),Z6272,(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R (R Z2995 u106 106) u124 124),(R Z7403 u80 80),(R (R Z2995 u106 106) u124 124),(R (R Z2995 u106 106) u124 124)⟩⟩,⟨⟨Z688,Z4276,Z688,Z688⟩,⟨(R u76 Z1447 76),Z5353,(R u76 Z1447 76),(R u76 Z1447 76)⟩,⟨(R u109 Z2320 109),Z6494,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3326,Z7559,Z3326,Z3326⟩⟩,⟨⟨Z983,(R (R Z4754 u8 8) u72 72),Z983,Z983⟩,⟨(R u93 Z1590 93),(R Z5594 u120 120),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2523 49),Z6684,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3574,Z7770,Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3637,Z7806,(R u65 Z29 65)⟩,⟨(R u88 Z1020 88),(R (R Z4778 u8 8) u72 72),(R u88 Z1020 88),(R u88 Z1020 88)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5694 u120 120),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2576 49),(R Z6780 u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3858,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u88 Z1175 88),(R (R (R Z4864 u8 8) u72 72) u120 120),(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨(R u45 Z1879 45),Z6072,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨Z2787,(R Z7053 u80 80),Z2787,Z2787⟩⟩,⟨⟨Z528,(R (R (R Z4036 u8 8) u72 72) u120 120),Z528,Z528⟩,⟨Z1360,Z5210,Z1360,Z1360⟩,⟨(R u45 Z2084 45),(R Z6332 u80 80),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u60 Z3056 60),(R Z7453 u80 80),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨Z780,Z4451,Z780,Z780⟩,⟨(R u93 Z1490 93),Z5432,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2358 109),Z6548,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3417,(R Z7631 u64 64),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3684,(R Z7842 u64 64),(R u65 Z63 65)⟩,⟨Z1039,(R (R Z4800 u8 8) u72 72),Z1039,Z1039⟩,⟨(R Z1760 u106 106),(R Z5807 u120 120),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u113 Z2615 113),Z6810,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z291,Z3881,Z291,Z291⟩,⟨(R (R u88 (R Z1251 u72 72) 88) u120 120),(R (R (R Z4899 u8 8) u72 72) u120 120),(R (R u88 (R Z1251 u72 72) 88) u120 120),(R (R u88 (R Z1251 u72 72) 88) u120 120)⟩,⟨Z1943,Z6150,Z1943,Z1943⟩,⟨Z2846,(R Z7172 u64 64),Z2846,Z2846⟩⟩,⟨⟨Z554,Z4172,Z554,Z554⟩,⟨Z1395,Z5245,Z1395,Z1395⟩,⟨(R (R Z2210 u44 44) u47 47),Z6366,(R (R Z2210 u44 44) u47 47),(R (R Z2210 u44 44) u47 47)⟩,⟨(R (R Z3182 u61 61) u64 64),(R (R Z7485 u64 64) u80 80),(R (R Z3182 u61 61) u64 64),(R (R Z3182 u61 61) u64 64)⟩⟩,⟨⟨Z897,(R Z4573 u120 120),Z897,Z897⟩,⟨(R u29 Z1507 29),(R Z5474 u106 106),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u108 Z2467 108),Z6590,(R u108 Z2467 108),(R u108 Z2467 108)⟩,⟨Z3472,Z7724,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3737,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1114,(R (R Z4820 u8 8) u72 72),Z1114,Z1114⟩,⟨Z1824,Z5980,Z1824,Z1824⟩,⟨(R Z2678 u124 124),Z6853,(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R Z347 u72 72),(R (R Z3991 u8 8) u72 72),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1311,Z5103,Z1311,Z1311⟩,⟨Z1972,Z6216,Z1972,Z1972⟩,⟨(R u60 Z2949 60),Z7354,(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩,⟨⟨Z618,Z4230,Z618,Z618⟩,⟨(R u60 Z1420 60),Z5317,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u45 Z2298 45),Z6416,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3306,(R Z7530 u64 64),Z3306,Z3306⟩⟩,⟨⟨Z957,(R Z4667 u106 106),Z957,Z957⟩,⟨(R u29 Z1555 29),Z5540,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2510 113),Z6660,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3536,Z7746,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u12 12),Z3793,(R (R Z162 u8 8) u12 12),(R (R Z162 u8 8) u12 12)⟩,⟨(R u88 Z1136 88),(R (R (R Z4842 u8 8) u72 72) u106 106),(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨(R u108 Z1852 108),Z6020,(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨Z2749,(R Z6880 u64 64),Z2749,Z2749⟩⟩,⟨⟨Z465,(R (R Z4012 u8 8) u72 72),Z465,Z465⟩,⟨Z1342,Z5146,Z1342,Z1342⟩,⟨Z2030,(R Z6292 u64 64),Z2030,Z2030⟩,⟨(R u63 (R u60 Z3000 60) 63),(R Z7412 u80 80),(R u63 (R u60 Z3000 60) 63),(R u63 (R u60 Z3000 60) 63)⟩⟩,⟨⟨(R Z718 u80 80),(R Z4288 u106 106),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R Z1461 u124 124),(R Z5359 u120 120),(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨(R u109 Z2324 109),Z6502,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3333,Z7580,Z3333,Z3333⟩⟩,⟨⟨Z988,(R (R Z4758 u8 8) u72 72),Z988,Z988⟩,⟨Z1612,Z5606,Z1612,Z1612⟩,⟨(R u49 Z2528 49),Z6696,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3585,Z7774,Z3585,Z3585⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3595,(R Z7786 u64 64),(R u1 Z18 1)⟩,⟨Z997,(R (R (R Z4764 u8 8) u72 72) u120 120),Z997,Z997⟩,⟨(R (R Z1631 u24 24) u64 64),(R Z5633 u106 106),(R (R Z1631 u24 24) u64 64),(R (R Z1631 u24 24) u64 64)⟩,⟨(R u113 Z2549 113),(R Z6708 u64 64),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R (R Z167 u8 8) u12 12),Z3801,(R (R Z167 u8 8) u12 12),(R (R Z167 u8 8) u12 12)⟩,⟨Z1148,(R (R Z4849 u8 8) u72 72),Z1148,Z1148⟩,⟨Z1857,Z6032,Z1857,Z1857⟩,⟨Z2768,(R Z6940 u80 80),Z2768,Z2768⟩⟩,⟨⟨(R Z483 u12 12),(R (R (R Z4023 u8 8) u72 72) u106 106),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1348,(R Z5176 u106 106),Z1348,Z1348⟩,⟨(R u39 Z2038 39),(R Z6306 u80 80),(R u39 Z2038 39),(R u39 Z2038 39)⟩,⟨(R u60 Z3009 60),(R Z7436 u80 80),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨Z724,Z4332,Z724,Z724⟩,⟨(R u29 Z1473 29),(R Z5378 u120 120),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2330 45),Z6516,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3351,Z7589,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3647,(R Z7811 u64 64),(R u1 Z36 1)⟩,⟨Z1025,(R (R Z4785 u8 8) u72 72),Z1025,Z1025⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5748 u120 120),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2588 49),(R Z6787 u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z255,Z3864,Z255,Z255⟩,⟨(R u88 Z1181 88),(R (R (R Z4872 u8 8) u72 72) u120 120),(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨(R Z1920 u103 103),Z6088,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u63 (R u39 Z2801 39) 63),Z7087,(R u63 (R u39 Z2801 39) 63),(R u63 (R u39 Z2801 39) 63)⟩⟩,⟨⟨(R Z537 u12 12),Z4123,(R Z537 u12 12),(R Z537 u12 12)⟩,⟨Z1369,(R Z5218 u120 120),Z1369,Z1369⟩,⟨Z2155,(R Z6341 u80 80),Z2155,Z2155⟩,⟨(R (R u60 (R Z3075 u44 44) 60) u64 64),(R (R Z7460 u64 64) u80 80),(R (R u60 (R Z3075 u44 44) 60) u64 64),(R (R u60 (R Z3075 u44 44) 60) u64 64)⟩⟩,⟨⟨(R (R Z803 u8 8) u12 12),Z4490,(R (R Z803 u8 8) u12 12),(R (R Z803 u8 8) u12 12)⟩,⟨(R u93 Z1495 93),Z5441,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2409 109),Z6564,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3451,(R Z7704 u64 64),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3708,Z7849,(R u65 Z68 65)⟩,⟨(R u93 Z1076 93),(R (R (R Z4806 u8 8) u72 72) u106 106),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u39 Z1770 39),Z5954,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u60 Z2633 60),Z6833,(R u60 Z2633 60),(R u60 Z2633 60)⟩⟩,⟨⟨(R Z297 u72 72),Z3886,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨(R u29 Z1260 29),(R Z5066 u106 106),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z1953,Z6164,Z1953,Z1953⟩,⟨(R (R Z2866 u24 24) u64 64),Z7280,(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨Z564,Z4200,Z564,Z564⟩,⟨Z1407,(R Z5261 u106 106),Z1407,Z1407⟩,⟨(R u108 Z2220 108),Z6380,(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨Z3199,Z7493,Z3199,Z3199⟩⟩,⟨⟨Z920,(R Z4596 u106 106),Z920,Z920⟩,⟨(R u93 Z1528 93),(R Z5499 u120 120),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u108 Z2478 108),Z6606,(R u108 Z2478 108),(R u108 Z2478 108)⟩,⟨Z3495,(R Z7731 u64 64),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3758,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1120,(R (R Z4827 u8 8) u72 72),Z1120,Z1120⟩,⟨Z1834,Z5994,Z1834,Z1834⟩,⟨(R u113 Z2708 113),Z6859,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z352 u103 103),(R (R Z3998 u8 8) u72 72),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1322,(R Z5111 u120 120),Z1322,Z1322⟩,⟨(R u39 Z1978 39),(R Z6236 u80 80),(R u39 Z1978 39),(R u39 Z1978 39)⟩,⟨(R u60 Z2962 60),Z7390,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4246,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u60 Z1431 60),Z5330,(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u109 Z2313 109),Z6432,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R (R (R Z3315 u120 120) u124 124) u127 127),Z7542,(R (R (R Z3315 u120 120) u124 124) u127 127),(R (R (R Z3315 u120 120) u124 124) u127 127)⟩⟩,⟨⟨Z969,Z4688,Z969,Z969⟩,⟨(R u63 (R u29 Z1566 29) 63),Z5554,(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u113 Z2515 113),(R Z6672 u64 64),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3555,(R Z7758 u64 64),Z3555,Z3555⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3615,(R Z7793 u64 64),(R u65 Z22 65)⟩,⟨Z1004,(R (R Z4770 u8 8) u72 72),Z1004,Z1004⟩,⟨(R u88 Z1641 88),Z5654,(R u88 Z1641 88),(R u88 Z1641 88)⟩,⟨(R u113 Z2553 113),(R Z6747 u64 64),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z183,Z3826,Z183,Z183⟩,⟨Z1167,(R (R Z4854 u8 8) u72 72),Z1167,Z1167⟩,⟨(R u108 Z1861 108),Z6046,(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨Z2780,Z7012,Z2780,Z2780⟩⟩,⟨⟨(R u76 Z496 76),(R (R Z4028 u8 8) u72 72),(R u76 Z496 76),(R u76 Z496 76)⟩,⟨Z1353,Z5197,Z1353,Z1353⟩,⟨(R Z2056 u8 8),(R Z6314 u80 80),(R Z2056 u8 8),(R Z2056 u8 8)⟩,⟨(R (R Z3046 u124 124) u127 127),(R (R Z7443 u64 64) u80 80),(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨(R Z750 u47 47),Z4373,(R Z750 u47 47),(R Z750 u47 47)⟩,⟨(R (R u29 Z1483 29) u61 61),Z5388,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u45 Z2334 45),Z6528,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3357,Z7607,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3653,(R Z7816 u64 64),(R u1 Z40 1)⟩,⟨Z1029,(R (R Z4789 u8 8) u72 72),Z1029,Z1029⟩,⟨Z1727,(R (R Z5770 u106 106) u120 120),Z1727,Z1727⟩,⟨(R u113 Z2602 113),Z6798,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R Z268 u8 8),Z3874,(R Z268 u8 8),(R Z268 u8 8)⟩,⟨Z1200,(R (R (R (R Z4885 u8 8) u72 72) u106 106) u120 120),Z1200,Z1200⟩,⟨Z1928,Z6114,Z1928,Z1928⟩,⟨(R (R Z2835 u120 120) u127 127),Z7147,(R (R Z2835 u120 120) u127 127),(R (R Z2835 u120 120) u127 127)⟩⟩,⟨⟨(R u76 Z543 76),Z4148,(R u76 Z543 76),(R u76 Z543 76)⟩,⟨Z1381,Z5226,Z1381,Z1381⟩,⟨(R Z2159 u44 44),(R (R Z6346 u64 64) u80 80),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z7466 u80 80),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4528 u106 106),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1499 93),Z5452,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨Z2435,Z6572,Z2435,Z2435⟩,⟨Z3458,Z7709,Z3458,Z3458⟩⟩⟩,⟨⟨⟨Z88,Z3716,Z88,Z88⟩,⟨Z1091,(R (R Z4811 u8 8) u72 72),Z1091,Z1091⟩,⟨(R Z1814 u103 103),Z5962,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u60 Z2646 60),Z6840,(R u60 Z2646 60),(R u60 Z2646 60)⟩⟩,⟨⟨Z314,(R (R Z3980 u8 8) u72 72),Z314,Z314⟩,⟨(R u93 Z1286 93),Z5088,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1962,Z6192,Z1962,Z1962⟩,⟨(R u113 Z2921 113),(R Z7291 u64 64),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u108 (R u76 Z600 76) 108),Z4208,(R u108 (R u76 Z600 76) 108),(R u108 (R u76 Z600 76) 108)⟩,⟨Z1411,Z5283,Z1411,Z1411⟩,⟨(R u108 Z2225 108),Z6388,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨Z3208,Z7516,Z3208,Z3208⟩⟩,⟨⟨Z930,(R Z4650 u106 106),Z930,Z930⟩,⟨(R u93 Z1532 93),Z5526,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u49 Z2497 49),Z6616,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3503,Z7738,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3762,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u88 Z1125 88),(R (R Z4832 u8 8) u72 72),(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨Z1845,Z6006,Z1845,Z1845⟩,⟨Z2731,Z6869,Z2731,Z2731⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4004 u8 8) u72 72),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1328,Z5129,Z1328,Z1328⟩,⟨(R u39 Z1989 39),Z6256,(R u39 Z1989 39),(R u39 Z1989 39)⟩,⟨Z2990,(R Z7396 u64 64),Z2990,Z2990⟩⟩,⟨⟨Z684,Z4268,Z684,Z684⟩,⟨(R u76 Z1442 76),Z5342,(R u76 Z1442 76),(R u76 Z1442 76)⟩,⟨(R u109 Z2317 109),Z6444,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3319,Z7552,Z3319,Z3319⟩⟩,⟨⟨Z979,(R (R Z4751 u8 8) u72 72),Z979,Z979⟩,⟨(R u93 Z1580 93),(R Z5577 u120 120),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2519 113),Z6680,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3568,Z7766,Z3568,Z3568⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3632,Z7803,(R u65 Z26 65)⟩,⟨Z1017,(R (R Z4774 u8 8) u72 72),Z1017,Z1017⟩,⟨(R Z1655 u80 80),Z5666,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2557 113),Z6774,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3833,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1172 u24 24),(R (R (R Z4861 u8 8) u72 72) u106 106),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1867,Z6064,Z1867,Z1867⟩,⟨(R Z2784 u120 120),Z7029,(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨(R Z510 u106 106),(R (R Z4032 u8 8) u72 72),(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1357,Z5203,Z1357,Z1357⟩,⟨(R (R (R Z2080 u72 72) u103 103) u120 120),(R Z6326 u80 80),(R (R (R Z2080 u72 72) u103 103) u120 120),(R (R (R Z2080 u72 72) u103 103) u120 120)⟩,⟨(R (R Z3050 u124 124) u127 127),(R Z7450 u80 80),(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨(R Z773 u80 80),(R Z4444 u106 106),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u93 Z1487 93),Z5410,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2338 45),Z6538,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3376,Z7625,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3674,(R Z7839 u64 64),(R u1 Z44 1)⟩,⟨(R u88 Z1033 88),(R (R Z4794 u8 8) u72 72),(R u88 Z1033 88),(R u88 Z1033 88)⟩,⟨Z1750,(R Z5784 u120 120),Z1750,Z1750⟩,⟨(R u113 Z2612 113),(R Z6805 u64 64),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z281,Z3878,Z281,Z281⟩,⟨(R u88 Z1238 88),(R (R Z4892 u8 8) u72 72),(R u88 Z1238 88),(R u88 Z1238 88)⟩,⟨Z1937,Z6140,Z1937,Z1937⟩,⟨(R (R Z2839 u103 103) u127 127),Z7165,(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨(R u76 Z547 76),(R Z4164 u106 106),(R u76 Z547 76),(R u76 Z547 76)⟩,⟨Z1388,Z5233,Z1388,Z1388⟩,⟨Z2203,Z6358,Z2203,Z2203⟩,⟨(R (R Z3179 u61 61) u64 64),(R Z7481 u80 80),(R (R Z3179 u61 61) u64 64),(R (R Z3179 u61 61) u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4556,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1504 29),Z5464,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R (R Z2459 u47 47) u64 64),Z6584,(R (R Z2459 u47 47) u64 64),(R (R Z2459 u47 47) u64 64)⟩,⟨Z3464,Z7720,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3722,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1105,(R (R Z4816 u8 8) u72 72),Z1105,Z1105⟩,⟨Z1819,(R Z5972 u80 80),Z1819,Z1819⟩,⟨(R (R Z2675 u120 120) u124 124),Z6846,(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨(R Z321 u8 8),(R (R Z3986 u8 8) u72 72),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1304,Z5096,Z1304,Z1304⟩,⟨Z1968,Z6210,Z1968,Z1968⟩,⟨(R u113 Z2934 113),Z7312,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u108 (R u76 Z607 76) 108),Z4219,(R u108 (R u76 Z607 76) 108),(R u108 (R u76 Z607 76) 108)⟩,⟨Z1415,(R Z5303 u120 120),Z1415,Z1415⟩,⟨(R u108 (R u76 Z2277 76) 108),Z6406,(R u108 (R u76 Z2277 76) 108),(R u108 (R u76 Z2277 76) 108)⟩,⟨(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64),Z7520,(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64),(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64)⟩⟩,⟨⟨Z934,(R Z4656 u106 106),Z934,Z934⟩,⟨(R u93 Z1536 93),Z5536,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u113 Z2507 113),Z6654,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3528,Z7743,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3767,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u88 Z1133 88),(R (R Z4838 u8 8) u72 72),(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨(R u108 Z1849 108),Z6014,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨Z2743,Z6875,Z2743,Z2743⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4009 u8 8) u72 72),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1333,(R Z5141 u106 106),Z1333,Z1333⟩,⟨(R (R u39 Z1998 39) u47 47),Z6274,(R (R u39 Z1998 39) u47 47),(R (R u39 Z1998 39) u47 47)⟩,⟨(R (R Z2996 u106 106) u124 124),(R Z7405 u80 80),(R (R Z2996 u106 106) u124 124),(R (R Z2996 u106 106) u124 124)⟩⟩,⟨⟨Z694,Z4277,Z694,Z694⟩,⟨(R u76 Z1451 76),Z5354,(R u76 Z1451 76),(R u76 Z1451 76)⟩,⟨(R u109 Z2321 109),Z6496,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3327,Z7564,Z3327,Z3327⟩⟩,⟨⟨Z984,(R (R Z4755 u8 8) u72 72),Z984,Z984⟩,⟨(R u93 Z1591 93),Z5596,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2524 49),(R Z6688 u64 64),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3575,Z7771,Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3639,(R Z7807 u64 64),(R u65 Z30 65)⟩,⟨(R u88 Z1021 88),(R (R Z4779 u8 8) u72 72),(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5718 u106 106),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2577 49),(R Z6782 u80 80),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3859,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u88 Z1177 88),(R (R Z4866 u8 8) u72 72),(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨(R u45 Z1880 45),Z6078,(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R u39 Z2793 39),Z7060,(R u39 Z2793 39),(R u39 Z2793 39)⟩⟩,⟨⟨Z531,(R (R Z4041 u8 8) u72 72),Z531,Z531⟩,⟨Z1362,Z5211,Z1362,Z1362⟩,⟨(R u109 Z2122 109),(R Z6334 u80 80),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u60 Z3061 60),(R Z7455 u80 80),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨Z781,Z4464,Z781,Z781⟩,⟨(R u93 Z1491 93),Z5433,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2359 109),Z6550,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3418,(R Z7632 u64 64),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3686,Z7844,(R u65 Z64 65)⟩,⟨Z1042,(R (R Z4801 u8 8) u72 72),Z1042,Z1042⟩,⟨Z1761,Z5809,Z1761,Z1761⟩,⟨(R u113 Z2616 113),Z6812,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z293,Z3882,Z293,Z293⟩,⟨(R (R u88 (R Z1252 u72 72) 88) u120 120),Z5057,(R (R u88 (R Z1252 u72 72) 88) u120 120),(R (R u88 (R Z1252 u72 72) 88) u120 120)⟩,⟨Z1945,Z6152,Z1945,Z1945⟩,⟨Z2852,(R Z7196 u80 80),Z2852,Z2852⟩⟩,⟨⟨Z555,(R Z4174 u120 120),Z555,Z555⟩,⟨Z1396,Z5247,Z1396,Z1396⟩,⟨(R (R Z2211 u44 44) u47 47),Z6368,(R (R Z2211 u44 44) u47 47),(R (R Z2211 u44 44) u47 47)⟩,⟨(R Z3183 u61 61),(R Z7486 u80 80),(R Z3183 u61 61),(R Z3183 u61 61)⟩⟩,⟨⟨Z898,(R Z4576 u120 120),Z898,Z898⟩,⟨(R u29 Z1508 29),Z5476,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨Z2469,Z6592,Z2469,Z2469⟩,⟨Z3488,Z7725,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3738,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z1116 u24 24),(R (R Z4821 u8 8) u72 72),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1825,Z5986,Z1825,Z1825⟩,⟨(R (R Z2679 u120 120) u124 124),Z6854,(R (R Z2679 u120 120) u124 124),(R (R Z2679 u120 120) u124 124)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),(R (R Z3992 u8 8) u72 72),(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨Z1315,Z5104,Z1315,Z1315⟩,⟨Z1973,Z6220,Z1973,Z1973⟩,⟨Z2953,Z7362,Z2953,Z2953⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4231,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u60 Z1422 60),(R Z5320 u106 106),(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R u45 Z2299 45),Z6420,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R (R (R Z3311 u120 120) u124 124) u127 127),Z7531,(R (R (R Z3311 u120 120) u124 124) u127 127),(R (R (R Z3311 u120 120) u124 124) u127 127)⟩⟩,⟨⟨Z959,(R Z4668 u106 106),Z959,Z959⟩,⟨(R u29 Z1556 29),Z5546,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2511 113),Z6662,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3538,(R Z7747 u64 64),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u12 12),Z3794,(R (R Z163 u8 8) u12 12),(R (R Z163 u8 8) u12 12)⟩,⟨(R u88 Z1137 88),(R (R Z4843 u8 8) u72 72),(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨(R u108 Z1853 108),Z6022,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨Z2750,Z6881,Z2750,Z2750⟩⟩,⟨⟨Z466,(R (R Z4014 u8 8) u72 72),Z466,Z466⟩,⟨Z1343,(R Z5153 u120 120),Z1343,Z1343⟩,⟨(R u39 Z2032 39),(R Z6294 u80 80),(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨(R u60 Z3002 60),(R Z7417 u80 80),(R u60 Z3002 60),(R u60 Z3002 60)⟩⟩,⟨⟨(R Z719 u80 80),(R Z4298 u120 120),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u29 Z1468 29),Z5361,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2325 109),Z6504,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3335,Z7582,Z3335,Z3335⟩⟩,⟨⟨Z989,(R (R Z4759 u8 8) u72 72),Z989,Z989⟩,⟨(R Z1627 u24 24),(R Z5610 u106 106),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u49 Z2529 49),(R Z6700 u64 64),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3589,(R Z7775 u64 64),Z3589,Z3589⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36298 ok36298)
