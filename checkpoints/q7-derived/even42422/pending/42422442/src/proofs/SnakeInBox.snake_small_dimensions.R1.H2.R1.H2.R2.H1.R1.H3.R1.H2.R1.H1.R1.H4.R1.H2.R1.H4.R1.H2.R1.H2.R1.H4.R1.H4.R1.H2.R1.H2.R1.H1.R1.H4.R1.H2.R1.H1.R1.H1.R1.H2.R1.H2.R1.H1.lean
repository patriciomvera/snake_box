import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s31205 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3252619) (lf 9076861041537218084932) (lf 57349)) (node (lf 26941055082509) (lf 8265060178308352278580) (lf 26941055082509) (lf 26941055082509)) (node (lf 114912455614601) (lf 1107993270875504708) (lf 114912455614601) (lf 114912455614601)) (node (lf 8389501035) (lf 1153011674626949142) (lf 8389501035) (lf 8389501035))) (node (node (lf 109961364447366) (lf 123156845821996) (lf 109961364447366) (lf 109961364447366)) (node (lf 11879694508) (lf 747682759690207244) (lf 11879694508) (lf 11879694508)) (node (lf 14027423944) (lf 882780298318970888) (lf 14027423944) (lf 14027423944)) (node (lf 16443662549) (lf 17180327968) (lf 16443662549) (lf 16443662549))) (node (node (lf 117108525670533) (lf 117657945423896) (lf 117108525670533) (lf 117108525670533)) (node (lf 35737953542169) (lf 1130494776001740822) (lf 35737953542169) (lf 35737953542169)) (node (lf 1549285556453179416) (lf 8781695088973470040072) (lf 1549285556453179416) (lf 1549285556453179416)) (node (lf 14093884496544365527102) (lf 9002902910864219226148) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 846763051944411276) (lf 123157382692916) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 11806208975238779502624) (lf 1130512369261789222) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 140752589668560) (lf 1153029266276384782) (lf 140752589668560) (lf 140752589668560)) (node (lf 3162407) (lf 8707746005082144538672) (lf 3162407) (lf 3162407)))) (node (node (node (lf 4630585349) (lf 3408255) (lf 1153051260267364422) (lf 4630585349)) (node (lf 130304007577765) (lf 7896161332227578953792) (lf 130304007577765) (lf 130304007577765)) (node (lf 15772246155) (lf 1062963871671484496) (lf 15772246155) (lf 15772246155)) (node (lf 1135037413930401964) (lf 7305793441184017317910) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 112710479093899) (lf 105565330604086) (lf 112710479093899) (lf 112710479093899)) (node (lf 31339638464533) (lf 1130534357749841932) (lf 31339638464533) (lf 31339638464533)) (node (lf 7852433477) (lf 9002749773083725561864) (lf 7852433477) (lf 7852433477)) (node (lf 13798732086116386258998) (lf 1107999865461932064) (lf 13798732086116386258998) (lf 13798732086116386258998))) (node (node (lf 10256777044238822162438) (lf 95667980976156) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 1564827) (lf 90170355646496) (lf 1564827) (lf 1564827)) (node (lf 2056415) (lf 6493992581253686394892) (lf 2056415) (lf 2056415)) (node (lf 141304358772929) (lf 1153055656032239652) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 98967590576260) (lf 138551887888456) (lf 98967590576260) (lf 98967590576260)) (node (lf 11953940565910847266820) (lf 1130511270421233712) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 7852630117) (lf 7305649324896429572116) (lf 7852630117) (lf 7852630117)) (node (lf 3506497) (lf 8707908134668730171440) (lf 3506497) (lf 3506497)))) (node (node (node (lf 13221798021) (lf 139648178307096) (lf 9076870070726705397868) (lf 13221798021)) (node (lf 61026049777679) (lf 85221278220296) (lf 61026049777679) (lf 61026049777679)) (node (lf 114912724033677) (lf 1099008061853302892) (lf 114912724033677) (lf 114912724033677)) (node (lf 7449976937) (lf 1153056754604359702) (lf 7449976937) (lf 7449976937))) (node (node (lf 11678113926) (lf 117661166649416) (lf 11678113926) (lf 11678113926)) (node (lf 1098981675319574676) (lf 1130512367651176462) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 1098999269653250196) (lf 8707655911099364409352) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 16577896681) (lf 8560036937906308562980) (lf 16577896681) (lf 16577896681))) (node (node (lf 13745439023113) (lf 7527082315773431414812) (lf 13745439023113) (lf 13745439023113)) (node (lf 8389107765) (lf 138005084799008) (lf 8389107765) (lf 8389107765)) (node (lf 8389369933) (lf 8560172032700990390284) (lf 8389369933) (lf 8389369933)) (node (lf 3449251) (lf 140748628885542) (lf 3449251) (lf 3449251))) (node (node (lf 1035927981531652230) (lf 7822230229749414133804) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 12027736550504451858438) (lf 1130538758212337712) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 1892455) (lf 882786895388934164) (lf 1892455) (lf 1892455)) (node (lf 3457357) (lf 1107994367903711288) (lf 3457357) (lf 3457357)))) (node (node (node (lf 10134610055) (lf 1572928) (lf 10134610055) (lf 10134610055)) (node (lf 8781505959783715651750) (lf 1044920334828765192) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 7449665551) (lf 5534689829625983565832) (lf 7449665551) (lf 7449665551)) (node (lf 7986913395) (lf 140748628738080) (lf 7986913395) (lf 7986913395))) (node (node (lf 83418980840616371656237074) (lf 139654889193596) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 135802505322663) (lf 1130500273425743892) (lf 135802505322663) (lf 135802505322663)) (node (lf 1108003719927611542) (lf 8707745983091911983112) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 14020088513050675347548) (lf 891802890870915108) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 84122774184073) (lf 117659287601196) (lf 84122774184073) (lf 84122774184073)) (node (lf 4362592311) (lf 1130517866685792292) (lf 4362592311) (lf 4362592311)) (node (lf 8523620447) (lf 738668407972724750) (lf 8523620447) (lf 8523620447)) (node (lf 3195157) (lf 9076861025044543668262) (lf 3195157) (lf 3195157))) (node (node (lf 7046733833) (lf 7896161322331974303790) (lf 7046733833) (lf 7046733833)) (node (lf 7047028807) (lf 138005219033144) (lf 7047028807) (lf 7047028807)) (node (lf 16577781959) (lf 9076861015148939018260) (lf 16577781959) (lf 16577781959)) (node (lf 3408225) (lf 7674737355146901635140) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 155659) (lf 3449251) (lf 8560226107782356140102) (lf 155659)) (node (lf 59926403915789) (lf 9298113875234985246772) (lf 59926403915789) (lf 59926403915789)) (node (lf 128106595131529) (lf 1044943975603830854) (lf 128106595131529) (lf 128106595131529)) (node (lf 7315497005) (lf 1153012774138593302) (lf 7315497005) (lf 7315497005))) (node (node (lf 9597722763) (lf 100067235512366) (lf 9597722763) (lf 9597722763)) (node (lf 1466419) (lf 85221546852364) (lf 1466419) (lf 1466419)) (node (lf 1728595) (lf 1062924286098145288) (lf 1728595) (lf 1728595)) (node (lf 16980549845) (lf 1098986069003108384) (lf 16980549845) (lf 16980549845))) (node (node (lf 7822122132367603810436) (lf 7379508360984463310872) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 516157) (lf 137998776074262) (lf 516157) (lf 516157)) (node (lf 761939) (lf 9003074032256896827400) (lf 761939) (lf 761939)) (node (lf 141304358887615) (lf 8781587017975575740452) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 8117414155484147122316) (lf 116560447045686) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 141300197728433) (lf 1130531060959739942) (lf 141300197728433) (lf 141300197728433)) (node (lf 942183) (lf 675621311724306452) (lf 942183) (lf 942183)) (node (lf 3391789) (lf 7674737344151785357360) (lf 3391789) (lf 3391789)))) (node (node (node (lf 2483200005) (lf 3539327) (lf 1153055658313941062) (lf 2483200005)) (node (lf 103915460010125) (lf 7822338331533634011208) (lf 103915460010125) (lf 103915460010125)) (node (lf 44535388872717) (lf 1130537660848177232) (lf 44535388872717) (lf 44535388872717)) (node (lf 1040495) (lf 7674737329858134196246) (lf 1040495) (lf 1040495))) (node (node (lf 112711552835717) (lf 117659958689846) (lf 112711552835717) (lf 112711552835717)) (node (lf 93089501971846011145191444) (lf 698139315632504846) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 102762974726246480931749908) (lf 7231871349203642138632) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 16577880279) (lf 140753058463776) (lf 16577880279) (lf 16577880279))) (node (node (lf 118207768879239) (lf 112160655638556) (lf 118207768879239) (lf 118207768879239)) (node (lf 2056371) (lf 96767425511456) (lf 2056371) (lf 2056371)) (node (lf 1728667) (lf 8707601870102859120652) (lf 1728667) (lf 1728667)) (node (lf 17248821441) (lf 7674638259462424887334) (lf 17248821441) (lf 17248821441))) (node (node (lf 1026919682631049348) (lf 117661971955796) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 112713432342661) (lf 1130517867491098672) (lf 112713432342661) (lf 112713432342661)) (node (lf 6778560549) (lf 1153011674492731412) (lf 6778560549) (lf 6778560549)) (node (lf 3195205) (lf 1153051258790969392) (lf 3195205) (lf 3195205)))) (node (node (node (lf 2617319431) (lf 98966515908636) (lf 2617319431) (lf 2617319431)) (node (lf 97318524510375) (lf 747682759421771784) (lf 97318524510375) (lf 97318524510375)) (node (lf 130305886822541) (lf 1108015258960576620) (lf 130305886822541) (lf 130305886822541)) (node (lf 7449944113) (lf 882795691481792544) (lf 7449944113) (lf 7449944113))) (node (node (lf 12013707411) (lf 116561923440716) (lf 12013707411) (lf 12013707411)) (node (lf 1499191) (lf 1130531059349127182) (lf 1499191) (lf 1499191)) (node (lf 5839052823) (lf 882780298319167496) (lf 5839052823) (lf 5839052823)) (node (lf 140753999134952) (lf 1153012775078117412) (lf 140753999134952) (lf 140753999134952))) (node (node (lf 2214797335) (lf 9297969746852769595420) (lf 2214797335) (lf 2214797335)) (node (lf 12953559221) (lf 17181925408) (lf 12953559221) (lf 12953559221)) (node (lf 15101305037) (lf 9076861010750892507148) (lf 15101305037) (lf 15101305037)) (node (lf 3383707) (lf 1153029267886997542) (lf 3383707) (lf 3383707))) (node (node (lf 7046750245) (lf 7822239236948668891180) (lf 7046750245) (lf 7046750245)) (node (lf 126458200129735) (lf 108862053597240) (lf 126458200129735) (lf 126458200129735)) (node (lf 7449927751) (lf 1062930883168108564) (lf 7449927751) (lf 7449927751)) (node (lf 3424597) (lf 1071971067906097208) (lf 3424597) (lf 3424597)))) (node (node (node (lf 13355901063) (lf 1753174) (lf 13355901063) (lf 13355901063)) (node (lf 8781505959233624260750) (lf 1071941932593037320) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 5436448841) (lf 8559955857719852957704) (lf 5436448841) (lf 5436448841)) (node (lf 16577880275) (lf 936845484885409824) (lf 16577880275) (lf 16577880275))) (node (node (lf 99516071190675) (lf 6715317487938654404632) (lf 99516071190675) (lf 99516071190675)) (node (lf 1107989974220161190) (lf 1130517865612050452) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 5839167561) (lf 7674737322161552801800) (lf 5839167561) (lf 5839167561)) (node (lf 114852565098911132447113276) (lf 1071946878650089508) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 10268885128) (lf 109962840309806) (lf 10268885128) (lf 10268885128)) (node (lf 8523341879) (lf 1130533259848810532) (lf 8523341879) (lf 8523341879)) (node (lf 15101321431) (lf 8560027918612425900046) (lf 15101321431) (lf 15101321431)) (node (lf 3277079) (lf 1153056755678101542) (lf 3277079) (lf 3277079))) (node (node (lf 7046897673) (lf 7822239241346715402292) (lf 7046897673) (lf 7046897673)) (node (lf 44535120437257) (lf 17181925432) (lf 44535120437257) (lf 44535120437257)) (node (lf 1908841) (lf 891795194289324054) (lf 1908841) (lf 1908841)) (node (lf 3162467) (lf 9002902928456405270596) (lf 3162467) (lf 3162467))))) (node (node (node (node (lf 1204357) (lf 3391869) (lf 1153035867104346182) (lf 1204357)) (node (lf 90673421238059478307651596) (lf 7822284278442500816950) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1044945627757707400) (lf 1071965573368102982) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 130307900154029) (lf 882787994900561942) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 1155085) (lf 123156980039726) (lf 1155085) (lf 1155085)) (node (lf 16308936883) (lf 1130512367516958732) (lf 16308936883) (lf 16308936883)) (node (lf 14295916691) (lf 6125057697579801018376) (lf 14295916691) (lf 14295916691)) (node (lf 16443416757) (lf 1062958370958917664) (lf 16443416757) (lf 16443416757))) (node (node (lf 7822230220957885309060) (lf 7822320290746845429784) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 94905178124558540946620442) (lf 1130531059885998102) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 104576584825608356753915930) (lf 1153052355618258952) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 9445881521099733975230) (lf 8707908128071660404772) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 53330676293657) (lf 109964048269376) (lf 53330676293657) (lf 53330676293657)) (node (lf 1153027620231151792) (lf 1130534359494672422) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 1990885) (lf 81367618813972) (lf 1990885) (lf 1990885)) (node (lf 3424567) (lf 9002902917461288992816) (lf 3424567) (lf 3424567)))) (node (node (node (lf 10000343173) (lf 98966247473176) (lf 9003074071839315427408) (lf 10000343173)) (node (lf 8707655931444491223180) (lf 9371909876321398472788) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 100344827885064449117683724) (lf 1130533264412213352) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 8523735087) (lf 1153030366324899862) (lf 8523735087) (lf 8523735087))) (node (node (lf 918828891447050372) (lf 109964048269376) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 99517816152213) (lf 1130494775464869902) (lf 99517816152213) (lf 99517816152213)) (node (lf 134705007206597) (lf 8707610875103090622472) (lf 134705007206597) (lf 134705007206597)) (node (lf 17114783927) (lf 140753461166112) (lf 17114783927) (lf 17114783927))) (node (node (lf 819738705199775878) (lf 138548935098396) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 9224227824150015983770) (lf 107762541953056) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1810525) (lf 7305703363693911605260) (lf 1810525) (lf 1810525)) (node (lf 3195139) (lf 1153018272770555942) (lf 3195139) (lf 3195139))) (node (node (lf 10847144912193109417990) (lf 138552827412566) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 117111747289221) (lf 1062946279485440048) (lf 117111747289221) (lf 117111747289221)) (node (lf 15638241445) (lf 792714902036152340) (lf 15638241445) (lf 15638241445)) (node (lf 3342661) (lf 936856480001851448) (lf 3342661) (lf 3342661)))) (node (node (node (lf 4764852231) (lf 116558702215196) (lf 4764852231) (lf 4764852231)) (node (lf 105015240155279) (lf 85221278416904) (lf 105015240155279) (lf 105015240155279)) (node (lf 8707854109071898132620) (lf 1130537662861443182) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7315529777) (lf 1107975676205760544) (lf 7315529777) (lf 7315529777))) (node (node (lf 14161436819) (lf 139651667968076) (lf 14161436819) (lf 14161436819)) (node (lf 65424767508503) (lf 1130534357884059662) (lf 65424767508503) (lf 65424767508503)) (node (lf 103367511432038389123694614) (lf 1062924286098341896) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 17181868264) (lf 7674638258362913259556) (lf 17181868264) (lf 17181868264))) (node (node (lf 31338296188949) (lf 7896161312436369653788) (lf 31338296188949) (lf 31338296188949)) (node (lf 12685058221) (lf 1130500274499485732) (lf 12685058221) (lf 12685058221)) (node (lf 16980353237) (lf 6051207674188580175886) (lf 16980353237) (lf 16980353237)) (node (lf 3326217) (lf 9002902911963730853926) (lf 3326217) (lf 3326217))) (node (node (lf 3825524745) (lf 7822320301741961707564) (lf 3825524745) (lf 3825524745)) (node (lf 126458200121478) (lf 127553751547960) (lf 126458200121478) (lf 126458200121478)) (node (lf 6912794663) (lf 8560172037099036901396) (lf 6912794663) (lf 6912794663)) (node (lf 3277145) (lf 140753058463800) (lf 3277145) (lf 3277145)))) (node (node (node (lf 4899151881) (lf 95669054717996) (lf 4899151881) (lf 4899151881)) (node (lf 4362477615) (lf 1107970729612066824) (lf 4362477615) (lf 4362477615)) (node (lf 663625) (lf 675614714654539784) (lf 663625) (lf 663625)) (node (lf 68727329415253) (lf 140749299908640) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 117110136283283) (lf 94568200896536) (lf 117110136283283) (lf 117110136283283)) (node (lf 9076653868811560468630) (lf 1130533258775068692) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 5839069209) (lf 9002902895471056437256) (lf 5839069209) (lf 5839069209)) (node (lf 9445872513900345131228) (lf 7674728330355460833316) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1269907) (lf 138550143057966) (lf 1269907) (lf 1269907)) (node (lf 17114341567) (lf 140754334023716) (lf 17114341567) (lf 17114341567)) (node (lf 6510338129) (lf 1153011674090078222) (lf 6510338129) (lf 6510338129)) (node (lf 3473693) (lf 1044931877552980016) (lf 3473693) (lf 3473693))) (node (node (lf 11611234443) (lf 7379562419573154644020) (lf 11611234443) (lf 11611234443)) (node (lf 5436416009) (lf 1130517868833275972) (lf 5436416009) (lf 5436416009)) (node (lf 128108541542600) (lf 140747554947094) (lf 128108541542600) (lf 128108541542600)) (node (lf 3375473) (lf 8707800059272789360708) (lf 3375473) (lf 3375473))))) (node (node (node (node (lf 80273610948740) (lf 3506557) (lf 1153049061244076102) (lf 80273610948740)) (node (lf 130304007577771) (lf 9298059838636526469184) (lf 130304007577771) (lf 130304007577771)) (node (lf 630859) (lf 1130538759688732742) (lf 630859) (lf 630859)) (node (lf 139104127393965) (lf 1071939182068695062) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 9887797121270128132100) (lf 116560312827956) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 1089971177462849682) (lf 1130531059214909452) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 1744981) (lf 7305649318299359805448) (lf 1744981) (lf 1744981)) (node (lf 2023543) (lf 1044949469739221024) (lf 2023543) (lf 2023543))) (node (node (lf 10256777027746147745798) (lf 7896161310237346398232) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 1548443) (lf 1098963531296833558) (lf 1548443) (lf 1548443)) (node (lf 2056413) (lf 7231790286609372577804) (lf 2056413) (lf 2056413)) (node (lf 141304359002337) (lf 1153049058962374692) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 3020201989) (lf 123158187999296) (lf 3020201989) (lf 3020201989)) (node (lf 46734412161093) (lf 140754334040102) (lf 46734412161093) (lf 46734412161093)) (node (lf 133056612319460) (lf 1107966880112705556) (lf 133056612319460) (lf 133056612319460)) (node (lf 3350935) (lf 8707800048277673082928) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11074117765) (lf 112160387203096) (lf 9076861061328427384936) (lf 11074117765)) (node (lf 1433647) (lf 698139315229851656) (lf 1433647) (lf 1433647)) (node (lf 114912724082829) (lf 1130538761970434152) (lf 114912724082829) (lf 114912724082829)) (node (lf 1144045712696983726) (lf 1153049058022850582) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 1215997189164187654) (lf 138551351017536) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 134702859460773) (lf 137998239203342) (lf 134702859460773) (lf 134702859460773)) (node (lf 990909030104334484) (lf 7231916385199915925512) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 140204310421687) (lf 747687701855387684) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 963870386017198214) (lf 7527046286976412385308) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 4362575901) (lf 127553751547936) (lf 4362575901) (lf 4362575901)) (node (lf 6510321693) (lf 891789696731381772) (lf 6510321693) (lf 6510321693)) (node (lf 3285391) (lf 1044926379994841126) (lf 3285391) (lf 3285391))) (node (node (lf 100067236438150) (lf 139654889193596) (lf 100067236438150) (lf 100067236438150)) (node (lf 1026937276696404100) (lf 1098975073886666779) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 16443547845) (lf 8560081965106489327636) (lf 16443547845) (lf 16443547845)) (node (lf 3260743) (lf 1044943972181000248) (lf 3260743) (lf 3260743)))) (node (node (node (lf 9597689991) (lf 1409068) (lf 9597689991) (lf 9597689991)) (node (lf 131404458746023) (lf 891797947497889800) (lf 131404458746023) (lf 131404458746023)) (node (lf 6376005703) (lf 1130538762775740532) (lf 6376005703) (lf 6376005703)) (node (lf 1657385143260282928) (lf 891803990382395424) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 29139004497941) (lf 123159664394326) (lf 29139004497941) (lf 29139004497941)) (node (lf 100617327796375) (lf 1130493676355878932) (lf 100617327796375) (lf 100617327796375)) (node (lf 135804116066455) (lf 140746615619592) (lf 135804116066455) (lf 135804116066455)) (node (lf 2089211) (lf 9002803831672416895012) (lf 2089211) (lf 2089211))) (node (node (lf 3825410069) (lf 105564659515436) (lf 3825410069) (lf 3825410069)) (node (lf 16980091053) (lf 1130511269615927332) (lf 16980091053) (lf 16980091053)) (node (lf 16980353181) (lf 1107963581577822222) (lf 16980353181) (lf 16980353181)) (node (lf 3260685) (lf 8707908129171172032550) (lf 3260685) (lf 3260685))) (node (node (lf 3288637449) (lf 7822230230848925761582) (lf 3288637449) (lf 3288637449)) (node (lf 57729259987013) (lf 130852286480440) (lf 57729259987013) (lf 57729259987013)) (node (lf 15638257831) (lf 8707800032884510294036) (lf 15638257831) (lf 15638257831)) (node (lf 3391835) (lf 140753326932024) (lf 3391835) (lf 3391835)))) (node (node (node (lf 83572078723204) (lf 109962706092076) (lf 83572078723204) (lf 83572078723204)) (node (lf 401453) (lf 698136016963354636) (lf 401453) (lf 401453)) (node (lf 6510223433) (lf 1153003977105915912) (lf 6510223433) (lf 6510223433)) (node (lf 13724936101522781667380) (lf 127550328602656) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 99516071190661) (lf 105563317338136) (lf 99516071190661) (lf 99516071190661)) (node (lf 4362543159) (lf 140747891441684) (lf 4362543159) (lf 4362543159)) (node (lf 6510157849) (lf 8781587002582412951560) (lf 6510157849) (lf 6510157849)) (node (lf 9335178535360133824700) (lf 7674737337554715590692) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 85837127663781805736280084) (lf 109963242962996) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1581121) (lf 137999849816102) (lf 1581121) (lf 1581121)) (node (lf 141302345474257) (lf 891790796243009550) (lf 141302345474257) (lf 141302345474257)) (node (lf 3195173) (lf 140749299974192) (lf 3195173) (lf 3195173))) (node (node (lf 15771984011) (lf 8265006135112823734324) (lf 15771984011) (lf 15771984011)) (node (lf 114912455614661) (lf 1130533261996294212) (lf 114912455614661) (lf 114912455614661)) (node (lf 16040943819) (lf 7305649325995941199894) (lf 16040943819) (lf 16040943819)) (node (lf 3195253) (lf 8781695121958818873412) (lf 3195253) (lf 3195253)))))) (node (node (node (node (node (lf 90117) (lf 3277175) (lf 1153051260133146692) (lf 90117)) (node (lf 59926672416805) (lf 9298077846437966217268) (lf 59926672416805) (lf 59926672416805)) (node (lf 128106595147913) (lf 140754334285892) (lf 128106595147913) (lf 128106595147913)) (node (lf 8389501029) (lf 747680005273993238) (lf 8389501029) (lf 8389501029))) (node (node (lf 109961364447364) (lf 138550008840236) (lf 109961364447364) (lf 109961364447364)) (node (lf 105564995961004) (lf 1130494775330652172) (lf 105564995961004) (lf 105564995961004)) (node (lf 15034097868) (lf 891787497707929608) (lf 15034097868) (lf 15034097868)) (node (lf 16443662517) (lf 891820483057057824) (lf 16443662517) (lf 16443662517))) (node (node (lf 117110136348821) (lf 123155503644696) (lf 117110136348821) (lf 117110136348821)) (node (lf 3825639449) (lf 792718756635082774) (lf 3825639449) (lf 3825639449)) (node (lf 1549291054145536024) (lf 9003056017858387312648) (lf 1549291054145536024) (lf 1549291054145536024)) (node (lf 115457101795695841518534718) (lf 9076689887159191650340) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 990878240020267148) (lf 138550545711156) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 11806208975238511067168) (lf 936839992360697894) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 140752589652176) (lf 8560181040999756775438) (lf 140752589652176) (lf 140752589652176)) (node (lf 3260711) (lf 8781532981377116962864) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1409392645) (lf 3441023) (lf 9076870049835984470086) (lf 1409392645)) (node (lf 103915728511117) (lf 9298113881832055013440) (lf 103915728511117) (lf 103915728511117)) (node (lf 128656552321162) (lf 1130533262801600592) (lf 128656552321162) (lf 128656552321162)) (node (lf 9298226494919463764140) (lf 8560172038198548529174) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 112711552835723) (lf 109963377180726) (lf 112711552835723) (lf 112711552835723)) (node (lf 64325255864357) (lf 1098963530625744908) (lf 64325255864357) (lf 64325255864357)) (node (lf 5704818709) (lf 1153011673687425032) (lf 5704818709) (lf 5704818709)) (node (lf 13798700558169410289718) (lf 140751447654432) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 100615582834835) (lf 98966515908636) (lf 100615582834835) (lf 100615582834835)) (node (lf 2056383) (lf 137999715434528) (lf 2056383) (lf 2056383)) (node (lf 1826971) (lf 7231862344203410636812) (lf 1826971) (lf 1826971)) (node (lf 17249050849) (lf 792724797640802342) (lf 17249050849) (lf 17249050849))) (node (node (lf 125356406571173) (lf 139651399532616) (lf 125356406571173) (lf 125356406571173)) (node (lf 11953940565911115702276) (lf 891809493645049904) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 7315693637) (lf 7674584206371291693076) (lf 7315693637) (lf 7315693637)) (node (lf 3522881) (lf 1153049059767681072) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1105927) (lf 1277980) (lf 9076897092324469669996) (lf 1105927)) (node (lf 91277957943850287122169894) (lf 137997836353544) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 130306155323533) (lf 1130537662727225452) (lf 130306155323533) (lf 130306155323533)) (node (lf 7449976913) (lf 747687700647411744) (lf 7449976913) (lf 7449976913))) (node (node (lf 95667109314694) (lf 123158724870216) (lf 95667109314694) (lf 95667109314694)) (node (lf 1098977826827436180) (lf 936833944174329870) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1761367) (lf 9002803816279254106120) (lf 1761367) (lf 1761367)) (node (lf 17249001705) (lf 8707610890496253411364) (lf 17249001705) (lf 17249001705))) (node (node (lf 31337759301653) (lf 7822230220953321111580) (lf 31337759301653) (lf 31337759301653)) (node (lf 4094009373) (lf 135250333057056) (lf 4094009373) (lf 4094009373)) (node (lf 6241755165) (lf 8560181039900245147660) (lf 6241755165) (lf 6241755165)) (node (lf 3482023) (lf 7305793449980110340134) (lf 3482023) (lf 3482023))) (node (node (lf 3288653861) (lf 7896017206044386557996) (lf 3288653861) (lf 3288653861)) (node (lf 127008023060679) (lf 140749300785200) (lf 127008023060679) (lf 127008023060679)) (node (lf 7047274567) (lf 891794094777892884) (lf 7047274567) (lf 7047274567)) (node (lf 3359055) (lf 140750776483896) (lf 3359055) (lf 3359055)))) (node (node (node (lf 11208351879) (lf 1638472) (lf 11208351879) (lf 11208351879)) (node (lf 8781442908838841073806) (lf 1130531058946473992) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 12322920488879407054918) (lf 666607513789169672) (lf 12322920488879407054918) (lf 12322920488879407054918)) (node (lf 16577896691) (lf 96760781733920) (lf 16577896691) (lf 16577896691))) (node (node (lf 83418980840614172431630340) (lf 85772107743256) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 135802505322647) (lf 85222083723284) (lf 135802505322647) (lf 135802505322647)) (node (lf 1108007568553853078) (lf 8781532959386884407304) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 14020088513050675347516) (lf 936838887815708708) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 84122707067016) (lf 138550008840236) (lf 84122707067016) (lf 84122707067016)) (node (lf 4362592303) (lf 1044925283906158628) (lf 4362592303) (lf 4362592303)) (node (lf 778327) (lf 7231862345302922264590) (lf 778327) (lf 778327)) (node (lf 3277077) (lf 1153051258119880742) (lf 3277077) (lf 3277077))) (node (node (lf 3825606665) (lf 9298167915131978907694) (lf 3825606665) (lf 3825606665)) (node (lf 4899528713) (lf 17180327963) (lf 4899528713) (lf 4899528713)) (node (lf 16577781927) (lf 1153051256911921172) (lf 16577781927) (lf 16577781927)) (node (lf 3490145) (lf 8560181070686570725444) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 1161938600137375748) (lf 3187075) (lf 8707800060372300988486) (lf 1161938600137375748)) (node (lf 90671650296583557193433100) (lf 9371900851529957670964) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 128107132035209) (lf 1130531063107223622) (lf 128107132035209) (lf 128107132035209)) (node (lf 68726792233005) (lf 792716001547780118) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 13624254603) (lf 105564793733166) (lf 13624254603) (lf 13624254603)) (node (lf 3691421747) (lf 137998104985612) (lf 3691421747) (lf 3691421747)) (node (lf 5839167571) (lf 1071931485487104008) (lf 5839167571) (lf 5839167571)) (node (lf 16980549813) (lf 1107993268392067104) (lf 16980549813) (lf 16980549813))) (node (node (lf 7822230220957885309074) (lf 7084369463003828371480) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 499755) (lf 882790749182656534) (lf 499755) (lf 499755)) (node (lf 761931) (lf 9076861008551869251592) (lf 761931) (lf 761931)) (node (lf 140204310388927) (lf 9002947946860493013028) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 35736342732825) (lf 117659958689846) (lf 35736342732825) (lf 35736342732825)) (node (lf 106115624304816) (lf 1062940781927301158) (lf 106115624304816) (lf 106115624304816)) (node (lf 1594336947366314084) (lf 1153003977911222292) (lf 1594336947366314084) (lf 1594336947366314084)) (node (lf 3457325) (lf 8560181059691454447664) (lf 3457325) (lf 3457325)))) (node (node (node (lf 4630683653) (lf 85772107743256) (lf 1153056757825585222) (lf 4630683653)) (node (lf 130303739076749) (lf 7896161336625625464904) (lf 130303739076749) (lf 130303739076749)) (node (lf 59928820162573) (lf 1130538760359821392) (lf 59928820162573) (lf 59928820162573)) (node (lf 8523735087) (lf 8560181045397803286550) (lf 8523735087) (lf 8523735087))) (node (node (lf 112711552966797) (lf 123157516910646) (lf 112711552966797) (lf 112711552966797)) (node (lf 93091568025198314593337380) (lf 1130485979371716622) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 134704470319301) (lf 7305658325498614562824) (lf 134704470319301) (lf 134704470319301)) (node (lf 16577880247) (lf 1108015258624950304) (lf 16577880247) (lf 16577880247))) (node (node (lf 118209782161559) (lf 116558702215196) (lf 118209782161559) (lf 118209782161559)) (node (lf 1400987) (lf 138000520839200) (lf 1400987) (lf 1400987)) (node (lf 2056395) (lf 1153011673955860492) (lf 2056395) (lf 2056395)) (node (lf 1157564759124213952) (lf 8560081975002093977638) (lf 1157564759124213952) (lf 1157564759124213952))) (node (node (lf 3691372583) (lf 123159530176596) (lf 3691372583) (lf 3691372583)) (node (lf 125908377215173) (lf 1044931880975925296) (lf 125908377215173) (lf 125908377215173)) (node (lf 15906709733) (lf 6494001592850987663380) (lf 15906709733) (lf 15906709733)) (node (lf 3227973) (lf 1153052358302613552) (lf 3227973) (lf 3227973)))) (node (node (node (lf 4764803079) (lf 100066027552796) (lf 4764803079) (lf 4764803079)) (node (lf 105015240155303) (lf 1130494775062216712) (lf 105015240155303) (lf 105015240155303)) (node (lf 8707854109071898132676) (lf 1130538762238869612) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7449747505) (lf 891802890870751264) (lf 7449747505) (lf 7449747505))) (node (node (lf 14161191059) (lf 117661435084876) (lf 14161191059) (lf 14161191059)) (node (lf 31339772796951) (lf 1062934733740933134) (lf 31339772796951) (lf 31339772796951)) (node (lf 7986667543) (lf 891787497708126216) (lf 7986667543) (lf 7986667543)) (node (lf 17181884660) (lf 792723698129174564) (lf 17181884660) (lf 17181884660))) (node (node (lf 31337759301641) (lf 9371756723147742019612) (lf 31337759301641) (lf 31337759301641)) (node (lf 12953559213) (lf 747687708499165220) (lf 12953559213) (lf 12953559213)) (node (lf 16980386013) (lf 1153051256375050252) (lf 16980386013) (lf 16980386013)) (node (lf 3178761) (lf 8560181054193896308774) (lf 3178761) (lf 3178761))) (node (node (lf 3825606695) (lf 7822284272944942678060) (lf 3825606695) (lf 3825606695)) (node (lf 117661167575174) (lf 138001997414456) (lf 117661167575174) (lf 117661167575174)) (node (lf 7449927719) (lf 1071938082557067284) (lf 7449927719) (lf 7449927719)) (node (lf 3424599) (lf 140751447654456) (lf 3424599) (lf 3424599)))) (node (node (node (lf 13356032135) (lf 1835104) (lf 13356032135) (lf 13356032135)) (node (lf 1450033) (lf 1130534357481406472) (lf 1450033) (lf 1450033)) (node (lf 6510223437) (lf 8707529810309797806088) (lf 6510223437) (lf 6510223437)) (node (lf 16309182643) (lf 1044931877552914464) (lf 16309182643) (lf 16309182643))) (node (node (lf 117108257235091) (lf 7822122132363240767512) (lf 117108257235091) (lf 117108257235091)) (node (lf 1107989974220161174) (lf 1044920335634071572) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 5839167513) (lf 8560181037701221892104) (lf 5839167513) (lf 5839167513)) (node (lf 141304224719085) (lf 1098968476816965668) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 10268868744) (lf 112161863598126) (lf 10268868744) (lf 10268868744)) (node (lf 8523341871) (lf 1071946881670430756) (lf 8523341871) (lf 8523341871)) (node (lf 17114603743) (lf 8781388847497343172622) (lf 17114603743) (lf 17114603743)) (node (lf 3326231) (lf 882802288551723056) (lf 3326231) (lf 3326231))) (node (node (lf 1400875) (lf 7896026217641687826484) (lf 1400875) (lf 1400875)) (node (lf 7047028805) (lf 891820488761327684) (lf 7047028805) (lf 7047028805)) (node (lf 860233) (lf 936831191234117654) (lf 860233) (lf 860233)) (node (lf 3195235) (lf 9076689904751377694788) (lf 3195235) (lf 3195235))))) (node (node (node (node (lf 1138823) (lf 3416479) (lf 8707908146763358076998) (lf 1138823)) (node (lf 90673421238059478307602444) (lf 7896071254737473241142) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 1044949476249747592) (lf 1130534361642156102) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 139104127590605) (lf 891795194289520662) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 42333143932939) (lf 100067638165556) (lf 42333143932939) (lf 42333143932939)) (node (lf 12282388627) (lf 936833944040112140) (lf 12282388627) (lf 12282388627)) (node (lf 16309215443) (lf 6493992579054663139336) (lf 16309215443) (lf 16309215443)) (node (lf 139104664461493) (lf 1071965570347876384) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1237015) (lf 7896107267041817853976) (lf 1237015) (lf 1237015)) (node (lf 1564861) (lf 1062934734277804054) (lf 1564861) (lf 1564861)) (node (lf 1827037) (lf 1153055654153191432) (lf 1827037) (lf 1827037)) (node (lf 9445881521099197104318) (lf 8781695104366632828964) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 1297089473536073752) (lf 112163071557696) (lf 1297089473536073752) (lf 1297089473536073752)) (node (lf 140750441922736) (lf 1130537658029604902) (lf 140750441922736) (lf 140750441922736)) (node (lf 1925351) (lf 882786895388737556) (lf 1925351) (lf 1925351)) (node (lf 3277113) (lf 9076689893756261417008) (lf 3277113) (lf 3277113)))) (node (node (node (lf 11074084997) (lf 100065759117336) (lf 9076861048134287851600) (lf 11074084997)) (node (lf 8707709976289488486540) (lf 698134917183275016) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 100344827939109294114947084) (lf 1071984265065775208) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 140203773485231) (lf 9076734915458884042774) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 918828892453707914) (lf 112163071557696) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 134702322573477) (lf 792718756098211854) (lf 134702322573477) (lf 134702322573477)) (node (lf 121510330671253) (lf 9002758780282980319240) (lf 121510330671253) (lf 121510330671253)) (node (lf 16577781975) (lf 1108019656671526944) (lf 16577781975) (lf 16577781975))) (node (node (lf 963853893275631750) (lf 139648446742556) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 1548349) (lf 138001863180320) (lf 1548349) (lf 1548349)) (node (lf 6510321749) (lf 8560081960708442816524) (lf 6510321749) (lf 6510321749)) (node (lf 3219847) (lf 882796790993584166) (lf 3219847) (lf 3219847))) (node (node (lf 100617059360903) (lf 139652339056726) (lf 100617059360903) (lf 100617059360903)) (node (lf 1026937276964864197) (lf 1130533260654116912) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 16443613413) (lf 7231916391796985692180) (lf 16443613413) (lf 16443613413)) (node (lf 3162439) (lf 1044942872669356088) (lf 3162439) (lf 3162439)))) (node (node (node (lf 2617434119) (lf 117658213859356) (lf 2617434119) (lf 2617434119)) (node (lf 131404458762415) (lf 137997836550152) (lf 131404458762415) (lf 131404458762415)) (node (lf 8707854107422429315212) (lf 1108016360619688046) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7047094321) (lf 140748494503968) (lf 7047094321) (lf 7047094321))) (node (node (lf 7748434236364146507923) (lf 123159530176596) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 65424633159703) (lf 1107970730014720014) (lf 65424633159703) (lf 65424633159703)) (node (lf 135804116164807) (lf 1071931485487300616) (lf 135804116164807) (lf 135804116164807)) (node (lf 1024123) (lf 8560081973902582349860) (lf 1024123) (lf 1024123))) (node (node (lf 2214797333) (lf 9298113862040845713436) (lf 2214797333) (lf 2214797333)) (node (lf 12685058205) (lf 90170355810340) (lf 12685058205) (lf 12685058205)) (node (lf 14832803997) (lf 675618013189423118) (lf 14832803997) (lf 14832803997)) (node (lf 3178765) (lf 9076689888258703278118) (lf 3178765) (lf 3178765))) (node (node (lf 7046897703) (lf 7822338316140471222316) (lf 7046897703) (lf 7046897703)) (node (lf 1646665) (lf 138004279394360) (lf 1646665) (lf 1646665)) (node (lf 16040927463) (lf 8560181044298291658772) (lf 16040927463) (lf 16040927463)) (node (lf 3293529) (lf 1071986461069115448) (lf 3293529) (lf 3293529)))) (node (node (node (lf 9740205143286557491204) (lf 98967589650476) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 401455) (lf 1130538755527983112) (lf 401455) (lf 401455)) (node (lf 794705) (lf 7674521149379438624776) (lf 794705) (lf 794705)) (node (lf 68727329415221) (lf 107756703383584) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 86321931657349) (lf 95667712540696) (lf 86321931657349) (lf 86321931657349)) (node (lf 35737953558581) (lf 1071941933398343700) (lf 35737953558581) (lf 35737953558581)) (node (lf 6510256201) (lf 1153030365385375752) (lf 6510256201) (lf 6510256201)) (node (lf 9445872513900345131196) (lf 8560172045895129923620) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 1269899) (lf 139649654702126) (lf 1269899) (lf 1269899)) (node (lf 12819292335) (lf 792724804284579878) (lf 12819292335) (lf 12819292335)) (node (lf 6510223393) (lf 7305658328797149446158) (lf 6510223393) (lf 6510223393)) (node (lf 3490077) (lf 1062946276330897456) (lf 3490077) (lf 3490077))) (node (node (lf 15772000427) (lf 7527136372163099492404) (lf 15772000427) (lf 15772000427)) (node (lf 57729796874249) (lf 1044942876092203076) (lf 57729796874249) (lf 57729796874249)) (node (lf 1925227) (lf 6125057705276382412822) (lf 1925227) (lf 1925227)) (node (lf 3408241) (lf 9076734940747651481668) (lf 3408241) (lf 3408241))))) (node (node (node (node (lf 1089541) (lf 3539325) (lf 8781713137456840015942) (lf 1089541)) (node (lf 95119232770189) (lf 7822338327135587500096) (lf 95119232770189) (lf 95119232770189)) (node (lf 876619) (lf 140754334302278) (lf 876619) (lf 876619)) (node (lf 1135037413930598604) (lf 1098960780235571222) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 81000834017453136196747268) (lf 123157382692916) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 1482805) (lf 1062934733606715404) (lf 1482805) (lf 1482805)) (node (lf 7852433491) (lf 7674584199774221926408) (lf 7852433491) (lf 7852433491)) (node (lf 69826975260759) (lf 1062963868517138464) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 10256777044238889312274) (lf 8265096191712208519192) (lf 10256777044238889312274) (lf 10256777044238889312274)) (node (lf 2056381) (lf 1130537656955863062) (lf 2056381) (lf 2056381)) (node (lf 1810587) (lf 8707529812508821061644) (lf 1810587) (lf 1810587)) (node (lf 141304359002305) (lf 9076861023945032040484) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 10773348927599370608644) (lf 138551351017536) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 11953940565911115726917) (lf 96767425577008) (lf 11953940565911115726917) (lf 11953940565911115726917)) (node (lf 1876069) (lf 140747420729364) (lf 1876069) (lf 1876069)) (node (lf 3375425) (lf 8781587024572645507120) (lf 3375425) (lf 3375425)))) (node (node (node (lf 13221601413) (lf 116558433779736) (lf 1153055660595642472) (lf 13221601413)) (node (lf 26941189316623) (lf 1130484879457419272) (lf 26941189316623) (lf 26941189316623)) (node (lf 130305886871749) (lf 140753058881640) (lf 130305886871749) (lf 130305886871749)) (node (lf 131407344877742) (lf 9076861016248450646038) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 95667109314694) (lf 139650862661696) (lf 95667109314694) (lf 95667109314694)) (node (lf 134702322458773) (lf 882790748645785614) (lf 134702322458773) (lf 134702322458773)) (node (lf 1098999269653364884) (lf 7305703361494888349704) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 140204310192311) (lf 7231871364596804927524) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 963870385950048390) (lf 7822194192156302082076) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 8389140541) (lf 138004279394336) (lf 8389140541) (lf 8389140541)) (node (lf 6241820749) (lf 1062926485121597452) (lf 6241820749) (lf 6241820749)) (node (lf 3318163) (lf 1062940778772758566) (lf 3318163) (lf 3318163))) (node (node (lf 126456052433063) (lf 9371729710346070769708) (lf 126456052433063) (lf 126456052433063)) (node (lf 1026937276964839556) (lf 1098975076504469552) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 16443547813) (lf 8707655917696434176020) (lf 16443547813) (lf 16443547813)) (node (lf 3293511) (lf 1062958370958917688) (lf 3293511) (lf 3293511)))) (node (node (node (lf 10134560903) (lf 1425454) (lf 10134560903) (lf 10134560903)) (node (lf 131403384938639) (lf 1130512367248523272) (lf 131403384938639) (lf 131403384938639)) (node (lf 7449747527) (lf 8559919828922833928200) (lf 7449747527) (lf 7449747527)) (node (lf 1657385142991847472) (lf 936839987327189024) (lf 1657385142991847472) (lf 1657385142991847472))) (node (node (lf 46731190542357) (lf 138552827412566) (lf 46731190542357) (lf 46731190542357)) (node (lf 135801968418983) (lf 747682760227078164) (lf 135801968418983) (lf 135801968418983)) (node (lf 1108007568553951430) (lf 7305793433487435923464) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 2056435) (lf 9076590807967389319204) (lf 2056435) (lf 2056435))) (node (node (lf 2214797321) (lf 109962706092076) (lf 2214797321) (lf 2214797321)) (node (lf 16980091037) (lf 891802896575283236) (lf 16980091037) (lf 16980091037)) (node (lf 1826911) (lf 140747018076174) (lf 1826911) (lf 1826911)) (node (lf 3293453) (lf 8781695105466144456742) (lf 3293453) (lf 3293453))) (node (node (lf 7046832165) (lf 7896026214343152943150) (lf 7046832165) (lf 7046832165)) (node (lf 40136939708425) (lf 138004682096696) (lf 40136939708425) (lf 40136939708425)) (node (lf 16577847527) (lf 9076843000750429503508) (lf 16577847527) (lf 16577847527)) (node (lf 3490139) (lf 1108016358136594488) (lf 3490139) (lf 3490139)))) (node (node (node (lf 900803497552822404) (lf 112161729380396) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 4362477613) (lf 698139315498287116) (lf 4362477613) (lf 4362477613)) (node (lf 123709085556937) (lf 738665108095631368) (lf 123709085556937) (lf 123709085556937)) (node (lf 13724904574675183108148) (lf 130849266139168) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 117108257235077) (lf 109961363914776) (lf 117108257235077) (lf 117108257235077)) (node (lf 35737953558553) (lf 140754333892628) (lf 35737953558553) (lf 35737953558553)) (node (lf 1549291054145634376) (lf 9076734907762302648328) (lf 1549291054145634376) (lf 1549291054145634376)) (node (lf 14093884496544902529118) (lf 8560181053094384680996) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 85837127663781805736280076) (lf 112162266251316) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 35737953509409) (lf 882796796832153638) (lf 35737953509409) (lf 35737953509409)) (node (lf 1153045214564942032) (lf 140747018272782) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3260709) (lf 7305793455477668479024) (lf 3260709) (lf 3260709))) (node (node (lf 1417261) (lf 7822320306140008218676) (lf 1417261) (lf 1417261)) (node (lf 128106595147973) (lf 1071964473856475204) (lf 128106595147973) (lf 128106595147973)) (node (lf 16040943787) (lf 7674584207470803320854) (lf 16040943787) (lf 16040943787)) (node (lf 3277173) (lf 9076843027138708570180) (lf 3277173) (lf 3277173)))))) (node (node (node (node (node (lf 155653) (lf 3309943) (lf 9076870048736472842308) (lf 155653)) (node (lf 33538393350157) (lf 7896161325630509187124) (lf 33538393350157) (lf 33538393350157)) (node (lf 128107132035269) (lf 936857584546742342) (lf 128107132035269) (lf 128107132035269)) (node (lf 8389501005) (lf 7305658333195195957270) (lf 8389501005) (lf 8389501005))) (node (node (lf 1138699) (lf 139649520484396) (lf 1138699) (lf 1138699)) (node (lf 12886352046) (lf 792718755963994124) (lf 12886352046) (lf 12886352046)) (node (lf 15034097864) (lf 936823494652723208) (lf 15034097864) (lf 15034097864)) (node (lf 139104664576181) (lf 936856480001851424) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 117110136283269) (lf 138548666662936) (lf 117110136283269) (lf 117110136283269)) (node (lf 4362543129) (lf 1130500273559961622) (lf 4362543129) (lf 4362543129)) (node (lf 1549291054011318296) (lf 9076842994153359736840) (lf 1549291054011318296) (lf 1549291054011318296)) (node (lf 141304358953199) (lf 1153030367264423972) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 990895282651873428) (lf 139650057355316) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 11806208974138999439392) (lf 1130517866820010022) (lf 11806208974138999439392) (lf 11806208974138999439392)) (node (lf 843877) (lf 9076861011850404134926) (lf 843877) (lf 843877)) (node (lf 3326247) (lf 9076680886557006659632) (lf 3326247) (lf 3326247)))) (node (node (node (lf 2483134469) (lf 3473791) (lf 1153052359779008582) (lf 2483134469)) (node (lf 130304812916909) (lf 9298167925027583557696) (lf 130304812916909) (lf 130304812916909)) (node (lf 1679437) (lf 1071971070926241872) (lf 1679437) (lf 1679437)) (node (lf 1135037413527748780) (lf 9076680872263355498518) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 95118293049477) (lf 112162400469046) (lf 95118293049477) (lf 95118293049477)) (node (lf 64325255864341) (lf 140747891376140) (lf 64325255864341) (lf 64325255864341)) (node (lf 7852433429) (lf 6494001586253917896712) (lf 7852433429) (lf 7852433429)) (node (lf 13798732086115580952630) (lf 1062977062656868384) (lf 13798732086115580952630) (lf 13798732086115580952630))) (node (node (lf 118207768879251) (lf 105563585773596) (lf 118207768879251) (lf 118207768879251)) (node (lf 1466539) (lf 91269867290656) (lf 1466539) (lf 1466539)) (node (lf 1728715) (lf 7305649320498383061004) (lf 1728715) (lf 1728715)) (node (lf 17249050817) (lf 7231916401692590342182) (lf 17249050817) (lf 17249050817))) (node (node (lf 125355869642884) (lf 138552156323916) (lf 125355869642884) (lf 125355869642884)) (node (lf 117111747322053) (lf 1130512369932877872) (lf 117111747322053) (lf 117111747322053)) (node (lf 7852564549) (lf 8560027921910960783380) (lf 7852564549) (lf 7852564549)) (node (lf 3547567) (lf 9003074054247129382960) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1006706695) (lf 94568469331996) (lf 1006706695) (lf 1006706695)) (node (lf 91277957880799342247591950) (lf 738675560167014408) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 130306960629957) (lf 1108015258624950299) (lf 130306960629957) (lf 130306960629957)) (node (lf 7449976881) (lf 792723697592205344) (lf 7449976881) (lf 7449976881))) (node (node (lf 1543675923) (lf 138551887888456) (lf 1543675923) (lf 1543675923)) (node (lf 9002857884217955877012) (lf 1130517865209397262) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 5839151175) (lf 9076590792574226530312) (lf 5839151175) (lf 5839151175)) (node (lf 17248985321) (lf 8781397866791225835556) (lf 17248985321) (lf 17248985321))) (node (node (lf 1677910037) (lf 7896017197248293535772) (lf 1677910037) (lf 1677910037)) (node (lf 8389107757) (lf 138005219033120) (lf 8389107757) (lf 8389107757)) (node (lf 8389369885) (lf 1153049057351761932) (lf 8389369885) (lf 8389369885)) (node (lf 3514795) (lf 8560172046994641551398) (lf 3514795) (lf 3514795))) (node (node (lf 3825524773) (lf 8264952087519248678956) (lf 3825524773) (lf 3825524773)) (node (lf 118210990497927) (lf 107762541953080) (lf 118210990497927) (lf 118210990497927)) (node (lf 7047274535) (lf 936830091722686484) (lf 7047274535) (lf 7047274535)) (node (lf 3457359) (lf 1044949469739221048) (lf 3457359) (lf 3457359)))) (node (node (node (lf 13355835527) (lf 1671244) (lf 13355835527) (lf 13355835527)) (node (lf 8781505959783715651726) (lf 1062934733338279944) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 12322920488879407054862) (lf 666607515399782408) (lf 12322920488879407054862) (lf 12322920488879407054862)) (node (lf 16443662547) (lf 882802288551657504) (lf 16443662547) (lf 16443662547))) (node (node (lf 83418980840616371656237060) (lf 6346382606463792283672) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 135801968320663) (lf 137998641856532) (lf 135801968320663) (lf 135801968320663)) (node (lf 9076798001593970114710) (lf 9002893888271801679880) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 14020088513050675216444) (lf 1044925280483213348) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 10268885140) (lf 139649520484396) (lf 10268885140) (lf 10268885140)) (node (lf 8523358271) (lf 1130531060825522212) (lf 8523358271) (lf 8523358271)) (node (lf 8523604055) (lf 7305649321597894688782) (lf 8523604055) (lf 8523604055)) (node (lf 3162391) (lf 9076870032243798425638) (lf 3162391) (lf 3162391))) (node (node (lf 7046897713) (lf 7084369478396991160372) (lf 7046897713) (lf 7046897713)) (node (lf 5436416069) (lf 17181139000) (lf 5436416069) (lf 5436416069)) (node (lf 15503777959) (lf 82467130441750) (lf 15503777959) (lf 15503777959)) (node (lf 3514795) (lf 8707755023276515573828) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1106053) (lf 3219847) (lf 8781587036667273412678) (lf 1106053)) (node (lf 90673421238059478307651620) (lf 9298122882434240004148) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1044949476249747652) (lf 1062958374113345606) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 139104127639757) (lf 7305703369191469744150) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 13624270987) (lf 109962840309806) (lf 13624270987) (lf 13624270987)) (node (lf 12282405043) (lf 882790748511567884) (lf 12282405043) (lf 12282405043)) (node (lf 14430150867) (lf 1107960283042938888) (lf 14430150867) (lf 14430150867)) (node (lf 16443547861) (lf 936857579513495584) (lf 16443547861) (lf 16443547861))) (node (node (lf 7822230218758660702340) (lf 7822239225953552613400) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 516139) (lf 1130512368188047382) (lf 516139) (lf 516139)) (node (lf 778315) (lf 1153051256106614792) (lf 778315) (lf 778315)) (node (lf 9445881521099734106334) (lf 9076734923155465437220) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 53328528777241) (lf 138550679928886) (lf 53328528777241) (lf 53328528777241)) (node (lf 1153027620231151792) (lf 1130533259983028262) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 1892581) (lf 738671705165398036) (lf 1892581) (lf 1892581)) (node (lf 3457327) (lf 8707755012281399296048) (lf 3457327) (lf 3457327)))) (node (node (node (lf 4630814725) (lf 1245208) (lf 8707908152260916215888) (lf 4630814725)) (node (lf 6936768500368374268044) (lf 8265096220299510841420) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 59928551661581) (lf 140754334384208) (lf 59928551661581) (lf 59928551661581)) (node (lf 909359) (lf 8707754997987748134934) (lf 909359) (lf 909359))) (node (node (lf 774704907278172292) (lf 138550679928886) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 93091568025198314593337364) (lf 738675560569667598) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 117112149942421) (lf 7674593206973476683784) (lf 117112149942421) (lf 117112149942421)) (node (lf 17114783975) (lf 140753326932000) (lf 17114783975) (lf 17114783975))) (node (node (lf 118209782145171) (lf 117658213859356) (lf 118209782145171) (lf 118209782145171)) (node (lf 2056363) (lf 10402332704) (lf 2056363) (lf 2056363)) (node (lf 1663131) (lf 7305658327697637818380) (lf 1663131) (lf 1663131)) (node (lf 3162371) (lf 8707655927592038826022) (lf 3162371) (lf 3162371))) (node (node (lf 6912598055) (lf 138552693194836) (lf 6912598055) (lf 6912598055)) (node (lf 117111478853765) (lf 1130531061630828592) (lf 117111478853765) (lf 117111478853765)) (node (lf 16443580645) (lf 7305658332095684329492) (lf 16443580645) (lf 16443580645)) (node (lf 3260741) (lf 1153055656837546032) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1543626759) (lf 105563585773596) (lf 1543626759) (lf 1543626759)) (node (lf 97318524477583) (lf 792718755695558664) (lf 97318524477583) (lf 97318524477583)) (node (lf 8117504253868195217548) (lf 140754334613612) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7315726417) (lf 936838887815544864) (lf 7315726417) (lf 7315726417))) (node (node (lf 12013723795) (lf 123158993305676) (lf 12013723795) (lf 12013723795)) (node (lf 31339772698647) (lf 1130533258372415502) (lf 31339772698647) (lf 31339772698647)) (node (lf 65426781003847) (lf 936823494652919816) (lf 65426781003847) (lf 65426781003847)) (node (lf 16510779624) (lf 7231916400593078714404) (lf 16510779624) (lf 16510779624))) (node (node (lf 1677910025) (lf 7822239228152575868956) (lf 1677910025) (lf 1677910025)) (node (lf 12953559197) (lf 1130494776941264932) (lf 12953559197) (lf 12953559197)) (node (lf 15101304989) (lf 6051198666989325418510) (lf 15101304989) (lf 15101304989)) (node (lf 3211529) (lf 8707755006783841157158) (lf 3211529) (lf 3211529))) (node (node (lf 3288653833) (lf 8265006130714777223212) (lf 3288653833) (lf 3288653833)) (node (lf 126457260597382) (lf 114359611818040) (lf 126457260597382) (lf 126457260597382)) (node (lf 7986798663) (lf 140747420925972) (lf 7986798663) (lf 7986798663)) (node (lf 3178841) (lf 1062977062656868408) (lf 3178841) (lf 3178841)))) (node (node (node (lf 7305658333200028598407) (lf 2064508) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 35737416622125) (lf 1098963530357309448) (lf 35737416622125) (lf 35737416622125)) (node (lf 663629) (lf 1153002877594271752) (lf 663629) (lf 663629)) (node (lf 9224480056519836713138) (lf 1062946276330831904) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 99516339626131) (lf 7895909108658213191704) (lf 99516339626131) (lf 99516339626131)) (node (lf 1107986125593821334) (lf 1130531059751780372) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 6510272585) (lf 8707754990291166740488) (lf 6510272585) (lf 6510272585)) (node (lf 141304224653533) (lf 140748494667812) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 237595) (lf 116559910174766) (lf 237595) (lf 237595)) (node (lf 12953575607) (lf 1130534359360454692) (lf 12953575607) (lf 12953575607)) (node (lf 17114587351) (lf 9002749776382260445198) (lf 17114587351) (lf 17114587351)) (node (lf 3391773) (lf 891809487940681776) (lf 3391773) (lf 3391773))) (node (node (lf 3154485291) (lf 8264961099116549947444) (lf 3154485291) (lf 3154485291)) (node (lf 4899512329) (lf 1130512371275055172) (lf 4899512329) (lf 4899512329)) (node (lf 15638257865) (lf 1071939182068498454) (lf 15638257865) (lf 15638257865)) (node (lf 3260771) (lf 1153030369411907652) (lf 3260771) (lf 3260771))))) (node (node (node (node (lf 1204359) (lf 3441021) (lf 9003056051943247773766) (lf 1204359)) (node (lf 97318390292645) (lf 7896107283534492270646) (lf 97318390292645) (lf 97318390292645)) (node (lf 1044949476249731208) (lf 1098987171132375110) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 139104127590573) (lf 936831191234314262) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 42334217805837) (lf 105565196386356) (lf 42334217805837) (lf 42334217805837)) (node (lf 16308953267) (lf 1130517865075179532) (lf 16308953267) (lf 16308953267)) (node (lf 14430134419) (lf 738665109437841416) (lf 14430134419) (lf 14430134419)) (node (lf 139104664330421) (lf 1107994367903711264) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 47832447000599) (lf 9371846792941266337816) (lf 47832447000599) (lf 47832447000599)) (node (lf 1548467) (lf 1130533258909286422) (lf 1548467) (lf 1548467)) (node (lf 1810643) (lf 1153056753664835592) (lf 1810643) (lf 1810643)) (node (lf 9408965512754617893054) (lf 9003056033251550101540) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 1351717) (lf 116561118134336) (lf 1351717) (lf 1351717)) (node (lf 140750441906352) (lf 1130538757541249062) (lf 140750441906352) (lf 140750441906352)) (node (lf 1990887) (lf 1062930883167911956) (lf 1990887) (lf 1990887)) (node (lf 3359035) (lf 1153030368069730352) (lf 3359035) (lf 3359035)))) (node (node (node (lf 13221568645) (lf 105563317338136) (lf 1153051260938453072) (lf 13221568645)) (node (lf 8707709974640019669132) (lf 1130480481410842632) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 100344827939109294114897932) (lf 1130534363923857512) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 140203773452463) (lf 1153035863883120662) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 918828892453707908) (lf 116561118134336) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 134702322573461) (lf 1130500273023090702) (lf 134702322573461) (lf 134702322573461)) (node (lf 134704470204565) (lf 1153012773199069192) (lf 134704470204565) (lf 134704470204565)) (node (lf 16577781943) (lf 140753998102560) (lf 16577781943) (lf 16577781943))) (node (node (lf 963870386017198226) (lf 6420241642551826022428) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 4362575925) (lf 108862053597216) (lf 4362575925) (lf 4362575925)) (node (lf 6510321741) (lf 8707655913298387664908) (lf 6510321741) (lf 6510321741)) (node (lf 3227907) (lf 891803990382542886) (lf 3227907) (lf 3227907))) (node (node (lf 127005875364007) (lf 138553498501216) (lf 127005875364007) (lf 127005875364007)) (node (lf 954875284611965060) (lf 1071953478740197424) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 15906676933) (lf 7305703368091958116372) (lf 15906676933) (lf 15906676933)) (node (lf 3211591) (lf 140750642249784) (lf 3211591) (lf 3211591)))) (node (node (node (lf 4764917767) (lf 138548935098396) (lf 4764917767) (lf 4764917767)) (node (lf 131403519221903) (lf 882790748243132424) (lf 131403519221903) (lf 131403519221903)) (node (lf 8707854109071898083468) (lf 1130538762373087342) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1657385143260479568) (lf 792724797103849504) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 1220629) (lf 138552693194836) (lf 1220629) (lf 1220629)) (node (lf 93696104730989123407855654) (lf 85222083526676) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 135804116164759) (lf 1098953083654176776) (lf 135804116164759) (lf 135804116164759)) (node (lf 1040507) (lf 8707655926492527198244) (lf 1040507) (lf 1040507))) (node (node (lf 31337759285257) (lf 95669054717996) (lf 31337759285257) (lf 31337759285257)) (node (lf 16980091061) (lf 137999715598372) (lf 16980091061) (lf 16980091061)) (node (lf 16980353229) (lf 738668406630514702) (lf 16980353229) (lf 16980353229)) (node (lf 3195149) (lf 1153030367398641702) (lf 3195149) (lf 3195149))) (node (node (lf 7046750217) (lf 8265060173910305767468) (lf 7046750217) (lf 7046750217)) (node (lf 44535120453701) (lf 129752774836280) (lf 44535120453701) (lf 44535120453701)) (node (lf 16577798375) (lf 8707754996888236507156) (lf 16577798375) (lf 16577798375)) (node (lf 3342681) (lf 1099008059235991608) (lf 3342681) (lf 3342681)))) (node (node (node (lf 110511187370119) (lf 100067101294636) (lf 110511187370119) (lf 110511187370119)) (node (lf 4362477615) (lf 140747891343368) (lf 4362477615) (lf 4362477615)) (node (lf 5436448841) (lf 8559964864919107715080) (lf 5436448841) (lf 5436448841)) (node (lf 68727329169461) (lf 108856349229088) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 99516339658901) (lf 98966247473176) (lf 99516339658901) (lf 99516339658901)) (node (lf 3825655861) (lf 1130534358286712852) (lf 3825655861) (lf 3825655861)) (node (lf 6510256153) (lf 8560226073697495678984) (lf 6510256153) (lf 6510256153)) (node (lf 9445872513900345000124) (lf 8707745998485074772004) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1286173) (lf 100067638165556) (lf 1286173) (lf 1286173)) (node (lf 17114325175) (lf 1130500274633703462) (lf 17114325175) (lf 17114325175)) (node (lf 12986944728738600452128) (lf 792711603501269006) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3522845) (lf 1071953475719856176) (lf 3522845) (lf 3522845))) (node (node (lf 11745452171) (lf 7822284277342989189172) (lf 11745452171) (lf 11745452171)) (node (lf 7047028745) (lf 1130531062973005892) (lf 7047028745) (lf 7047028745)) (node (lf 7449976939) (lf 6493992586751244533782) (lf 7449976939) (lf 7449976939)) (node (lf 3457393) (lf 1153035866970128452) (lf 3457393) (lf 3457393))))) (node (node (node (node (lf 872488965) (lf 3359103) (lf 9003074066341757288518) (lf 872488965)) (node (lf 103915728511141) (lf 8265060184905422045248) (lf 103915728511141) (lf 103915728511141)) (node (lf 15772262603) (lf 1044949473161969744) (lf 15772262603) (lf 15772262603)) (node (lf 1135037413930598572) (lf 1107967979624529942) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 9887797121271134789636) (lf 138550545711156) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 31339638579237) (lf 1130533258238197772) (lf 31339638579237) (lf 31339638579237)) (node (lf 7852499029) (lf 8560027915313891016712) (lf 7852499029) (lf 7852499029)) (node (lf 69826975162455) (lf 1071971067906097184) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 84023517546404981246148614) (lf 9371909843336049639448) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1564851) (lf 140747891458070) (lf 1564851) (lf 1564851)) (node (lf 1827027) (lf 8707538819708075819020) (lf 1827027) (lf 1827027)) (node (lf 17249067233) (lf 1153051257985663012) (lf 17249067233) (lf 17249067233))) (node (node (lf 99517413499013) (lf 139650862661696) (lf 99517413499013) (lf 99517413499013)) (node (lf 11953868503918762827780) (lf 138000520904752) (lf 11953868503918762827780) (lf 11953868503918762827780)) (node (lf 7852597349) (lf 6493992585651732906004) (lf 7852597349) (lf 7852597349)) (node (lf 3408193) (lf 9002947953457562779696) (lf 3408193) (lf 3408193)))) (node (node (node (lf 11074183301) (lf 117657945423896) (lf 1153056760107286632) (lf 11074183301)) (node (lf 61026184060967) (lf 698140414741495816) (lf 61026184060967) (lf 61026184060967)) (node (lf 112713566560397) (lf 140754334580840) (lf 112713566560397) (lf 112713566560397)) (node (lf 139654017663150) (lf 9076897045045469675542) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 9597698182) (lf 112163608428616) (lf 9597698182) (lf 9597698182)) (node (lf 846776247694688404) (lf 1130511268139532302) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 1098995421161226388) (lf 7674638242969750470664) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 9372058511608756486326) (lf 7305658340891777351716) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 1253401) (lf 7084360458003596869660) (lf 1253401) (lf 1253401)) (node (lf 4094074925) (lf 129752774836256) (lf 4094074925) (lf 4094074925)) (node (lf 8389369941) (lf 140746884055052) (lf 8389369941) (lf 8389369941)) (node (lf 3350935) (lf 1071947978161717286) (lf 3350935) (lf 3350935))) (node (node (lf 126455515504774) (lf 7379508371979579588652) (lf 126455515504774) (lf 126455515504774)) (node (lf 1630279) (lf 1130537658700693552) (lf 1630279) (lf 1630279)) (node (lf 15369543845) (lf 8781442893991406600212) (lf 15369543845) (lf 15369543845)) (node (lf 3342663) (lf 1071965570347876408) (lf 3342663) (lf 3342663)))) (node (node (node (lf 11208302727) (lf 1474612) (lf 11208302727) (lf 11208302727)) (node (lf 131404458745999) (lf 936833943771676680) (lf 131404458745999) (lf 131404458745999)) (node (lf 5436399631) (lf 8707493781512778776584) (lf 5436399631) (lf 5436399631)) (node (lf 1657384043480219696) (lf 1044926379994693664) (lf 1657384043480219696) (lf 1657384043480219696))) (node (node (lf 46732801155093) (lf 138553498501216) (lf 46732801155093) (lf 46732801155093)) (node (lf 135801968418967) (lf 1130494775867523092) (lf 135801968418967) (lf 135801968418967)) (node (lf 999917328870719638) (lf 7674728314962298044424) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 2056427) (lf 1153018272636338212) (lf 2056427) (lf 2056427))) (node (node (lf 3825475609) (lf 112161729380396) (lf 3825475609) (lf 3825475609)) (node (lf 9298023808193998979228) (lf 1130512369127571492) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 6510338135) (lf 6125057700878335901710) (lf 6510338135) (lf 6510338135)) (node (lf 3162383) (lf 9003056034351061729318) (lf 3162383) (lf 3162383))) (node (node (lf 3825508361) (lf 7822320302841473335342) (lf 3825508361) (lf 3825508361)) (node (lf 5436416071) (lf 138005084799032) (lf 5436416071) (lf 5436416071)) (node (lf 16040911047) (lf 1153049057888632852) (lf 16040911047) (lf 16040911047)) (node (lf 3318163) (lf 140753461166136) (lf 3318163) (lf 3318163)))) (node (node (node (lf 109960357789828) (lf 116559775957036) (lf 109960357789828) (lf 109960357789828)) (node (lf 532529) (lf 738675560435449868) (lf 532529) (lf 532529)) (node (lf 123159329734856) (lf 747672307484590088) (lf 123159329734856) (lf 123159329734856)) (node (lf 13724936101521842143284) (lf 134148203675680) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 117110136316053) (lf 112160387203096) (lf 117110136316053) (lf 117110136316053)) (node (lf 3825655833) (lf 85222217744406) (lf 3825655833) (lf 3825655833)) (node (lf 12691792315561036808216) (lf 1153035862943596552) (lf 12691792315561036808216) (lf 12691792315561036808216)) (node (lf 14093884496544902529086) (lf 8707755005684329529380) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 85837127663780156267462668) (lf 116560312827956) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 11806208975238779568176) (lf 1130511269750145062) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 123709958095056) (lf 7305793436785970806798) (lf 123709958095056) (lf 123709958095056)) (node (lf 3309861) (lf 7674728336952530599984) (lf 3309861) (lf 3309861))) (node (node (lf 26941055131661) (lf 8265042163909842763828) (lf 26941055131661) (lf 26941055131661)) (node (lf 110514274869385) (lf 1130534361507938372) (lf 110514274869385) (lf 110514274869385)) (node (lf 9224444023324234301610) (lf 8560027923010472411158) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3309941) (lf 1153049061109858372) (lf 3309941) (lf 3309941)))))) (node (node (node (node (node (lf 155655) (lf 3342711) (lf 1153052359644790852) (lf 155655)) (node (lf 59926672416781) (lf 8265096207105371308084) (lf 59926672416781) (lf 59926672416781)) (node (lf 114912455598217) (lf 1130517868967493702) (lf 114912455598217) (lf 114912455598217)) (node (lf 8389500973) (lf 8560036930209727168534) (lf 8389500973) (lf 8389500973))) (node (node (lf 1006739467) (lf 98967723868206) (lf 1006739467) (lf 1006739467)) (node (lf 12886352044) (lf 1130500272888872972) (lf 12886352044) (lf 12886352044)) (node (lf 123159329734856) (lf 1044909887320227848) (lf 123159329734856) (lf 123159329734856)) (node (lf 16980549861) (lf 1044942872669356064) (lf 16980549861) (lf 16980549861))) (node (node (lf 6641530511650192507012) (lf 139648178307096) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 11511056563710617616408) (lf 85222217941014) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 778333) (lf 1153049057083326472) (lf 778333) (lf 778333)) (node (lf 141304358887647) (lf 8560226089090658467876) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 990895282651873420) (lf 105565330604086) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 141300197744817) (lf 1044926383417786406) (lf 141300197744817) (lf 141300197744817)) (node (lf 942181) (lf 675621310113693716) (lf 942181) (lf 942181)) (node (lf 3375405) (lf 1153029268558086192) (lf 3375405) (lf 3375405)))) (node (node (node (lf 4630618117) (lf 3506559) (lf 9076897071433748742214) (lf 4630618117)) (node (lf 130304007577741) (lf 9372081002112122585152) (lf 130304007577741) (lf 130304007577741)) (node (lf 59928820162629) (lf 1130534362313244752) (lf 59928820162629) (lf 59928820162629)) (node (lf 1957999) (lf 1153029266813255702) (lf 1957999) (lf 1957999))) (node (node (lf 112710479093893) (lf 116560447045686) (lf 112710479093893) (lf 112710479093893)) (node (lf 64324987297813) (lf 140754333827084) (lf 64324987297813) (lf 64324987297813)) (node (lf 64327135043605) (lf 747672308692598792) (lf 64327135043605) (lf 64327135043605)) (node (lf 17114783987) (lf 1108013059601661984) (lf 17114783987) (lf 17114783987))) (node (node (lf 100615582834823) (lf 109961632350236) (lf 100615582834823) (lf 100615582834823)) (node (lf 1466523) (lf 137999849668640) (lf 1466523) (lf 1466523)) (node (lf 2056403) (lf 8560027917512914272268) (lf 2056403) (lf 2056403)) (node (lf 141304224555201) (lf 7305703377987562766374) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 125356406513796) (lf 139651667968076) (lf 125356406513796) (lf 125356406513796)) (node (lf 125907840344261) (lf 936845489918836784) (lf 125907840344261) (lf 125907840344261)) (node (lf 7852564517) (lf 8707601874500905631764) (lf 7852564517) (lf 7852564517)) (node (lf 3178821) (lf 9076861030542101807152) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1543577607) (lf 95667980976156) (lf 1543577607) (lf 1543577607)) (node (lf 91277957943850287122137102) (lf 1130493675550572552) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 121509793800333) (lf 1108015261108060268) (lf 121509793800333) (lf 121509793800333)) (node (lf 7449944145) (lf 90163711868960) (lf 7449944145) (lf 7449944145))) (node (node (lf 10134659219) (lf 139651399532616) (lf 10134659219) (lf 10134659219)) (node (lf 1098981675319459988) (lf 1044920335231418382) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 7986667591) (lf 1153018270757289992) (lf 7986667591) (lf 7986667591)) (node (lf 140753999134952) (lf 9002758795676143108132) (lf 140753999134952) (lf 140753999134952))) (node (node (lf 31338296188951) (lf 8264952078723155656732) (lf 31338296188951) (lf 31338296188951)) (node (lf 8389107741) (lf 17181138976) (lf 8389107741) (lf 8389107741)) (node (lf 15101305045) (lf 8781713105571002810380) (lf 15101305045) (lf 15101305045)) (node (lf 3547567) (lf 8707745999584586399782) (lf 3547567) (lf 3547567))) (node (node (lf 2617548809) (lf 9297969755648862617644) (lf 2617548809) (lf 2617548809)) (node (lf 127007083520135) (lf 138001863180344) (lf 127007083520135) (lf 127007083520135)) (node (lf 7986864231) (lf 1044916484390191124) (lf 7986864231) (lf 7986864231)) (node (lf 3490127) (lf 1062963868517138488) (lf 3490127) (lf 3490127)))) (node (node (node (lf 11208417415) (lf 1736788) (lf 11208417415) (lf 11208417415)) (node (lf 8781505959783715618958) (lf 1130533257969762312) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1712209) (lf 7305577260705321746440) (lf 1712209) (lf 1712209)) (node (lf 16443662515) (lf 891809487940616224) (lf 16443662515) (lf 16443662515))) (node (node (lf 86321931657363) (lf 6641530511643681980440) (lf 86321931657363) (lf 86321931657363)) (node (lf 855784546461073558) (lf 891797948303196180) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 6510272597) (lf 1153029265873731592) (lf 6510272597) (lf 6510272597)) (node (lf 14020088513050138345532) (lf 1062939679261130788) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 84122707067016) (lf 100067235512366) (lf 84122707067016) (lf 84122707067016)) (node (lf 4228309039) (lf 1062939682415673380) (lf 4228309039) (lf 4228309039)) (node (lf 1040479) (lf 7674584203072756809742) (lf 1040479) (lf 1040479)) (node (lf 3227927) (lf 1153055656166457382) (lf 3227927) (lf 3227927))) (node (node (lf 7046832137) (lf 7379517383576880857140) (lf 7046832137) (lf 7046832137)) (node (lf 57729796874309) (lf 17180876856) (lf 57729796874309) (lf 57729796874309)) (node (lf 9076870068535266164902) (lf 882787994900365334) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3539297) (lf 8781541999571487998020) (lf 3539297) (lf 3539297))))) (node (node (node (node (lf 1138821) (lf 3375485) (lf 9076734941847163109446) (lf 1138821)) (node (lf 90673421184014633310388236) (lf 7379562420672666271798) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 936859236700815496) (lf 1130533262130511942) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 139104127639725) (lf 9076590800270807924758) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 7453250302387237781643) (lf 112161863598126) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 12148170899) (lf 891797947766325260) (lf 12148170899) (lf 12148170899)) (node (lf 16309199059) (lf 140746615422984) (lf 16309199059) (lf 16309199059)) (node (lf 16443547829) (lf 1044943972181000224) (lf 16443547829) (lf 16443547829))) (node (node (lf 7822230220957683957892) (lf 7896026202248525037592) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 417835) (lf 1130517865746268182) (lf 417835) (lf 417835)) (node (lf 680011) (lf 9076870015751124008968) (lf 680011) (lf 680011)) (node (lf 9445881521099734106302) (lf 1153035864822644772) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 53330676293661) (lf 139650191573046) (lf 53330676293661) (lf 53330676293661)) (node (lf 140750441922748) (lf 1071947981182058534) (lf 140750441922748) (lf 140750441922748)) (node (lf 1925349) (lf 792714901499150356) (lf 1925349) (lf 1925349)) (node (lf 3424565) (lf 8781541988576371720240) (lf 3424565) (lf 3424565)))) (node (node (node (lf 9463472261) (lf 94568200896536) (lf 1153049061915164752) (lf 9463472261)) (node (lf 8707709976289488486564) (lf 9298113888429124780108) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 100344827939109294114947140) (lf 1062977065811017832) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 8523735143) (lf 9002902903167637831702) (lf 8523735143) (lf 8523735143))) (node (node (lf 918820095354028164) (lf 139650191573046) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 93091568025196665124454420) (lf 747682759824424974) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 134704470319253) (lf 8560036922513145774088) (lf 134704470319253) (lf 134704470319253)) (node (lf 17114783959) (lf 1108016358136594464) (lf 17114783959) (lf 17114783959))) (node (node (lf 118209782145159) (lf 123155772080156) (lf 118209782145159) (lf 118209782145159)) (node (lf 2056347) (lf 16844783648) (lf 2056347) (lf 2056347)) (node (lf 9224371956932425629850) (lf 7231916387398939181068) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3187075) (lf 9076590809066900946982) (lf 3187075) (lf 3187075))) (node (node (lf 6912663591) (lf 139652204838996) (lf 6912663591) (lf 6912663591)) (node (lf 125908377247941) (lf 1062946276330831899) (lf 125908377247941) (lf 125908377247941)) (node (lf 15638241477) (lf 8560036929110215540756) (lf 15638241477) (lf 15638241477)) (node (lf 3293509) (lf 891820483057057848) (lf 3293509) (lf 3293509)))) (node (node (node (lf 2617368583) (lf 112160655638556) (lf 2617368583) (lf 2617368583)) (node (lf 131403519221927) (lf 1130500272620437512) (lf 131403519221927) (lf 131403519221927)) (node (lf 8707800064226900869260) (lf 1099009161364930670) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7315726385) (lf 1044925280483049504) (lf 7315726385) (lf 7315726385))) (node (node (lf 14161207443) (lf 138552156323916) (lf 14161207443) (lf 14161207443)) (node (lf 65424767508519) (lf 1071941932995690510) (lf 65424767508519) (lf 65424767508519)) (node (lf 65426780905495) (lf 1044909887320424456) (lf 65426780905495) (lf 65426780905495)) (node (lf 17181884648) (lf 7305703376888051138596) (lf 17181884648) (lf 17181884648))) (node (node (lf 3825410071) (lf 7822338307344378200092) (lf 3825410071) (lf 3825410071)) (node (lf 16980123837) (lf 792723704772952100) (lf 16980123837) (lf 16980123837)) (node (lf 14832804045) (lf 6493920524759159963662) (lf 14832804045) (lf 14832804045)) (node (lf 3260681) (lf 8781541983078813581350) (lf 3260681) (lf 3260681))) (node (node (lf 7046832167) (lf 7527172396562072010796) (lf 7046832167) (lf 7046832167)) (node (lf 1035945575462789254) (lf 138002668585016) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 7986798631) (lf 7305793440084505690132) (lf 7986798631) (lf 7986798631)) (node (lf 3211609) (lf 1071984262045827128) (lf 3211609) (lf 3211609)))) (node (node (node (lf 1122313) (lf 2080894) (lf 1122313) (lf 1122313)) (node (lf 3288719405) (lf 1130537656016338952) (lf 3288719405) (lf 3288719405)) (node (lf 6510223433) (lf 675614713043927048) (lf 6510223433) (lf 6510223433)) (node (lf 2007157) (lf 1107982273275625504) (lf 2007157) (lf 2007157))) (node (node (lf 117108525670547) (lf 9297861658262689251352) (lf 117108525670547) (lf 117108525670547)) (node (lf 1107989974220062870) (lf 1062934734143586324) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 6510272537) (lf 8781541966586139164680) (lf 6510272537) (lf 6510272537)) (node (lf 139104664527069) (lf 7305793448880598712356) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 1286299) (lf 123156980039726) (lf 1286299) (lf 1286299)) (node (lf 12953575599) (lf 1130537657895387172) (lf 12953575599) (lf 12953575599)) (node (lf 1843297) (lf 9076536752677232869390) (lf 1843297) (lf 1843297)) (node (lf 3440925) (lf 936845484885475376) (lf 3440925) (lf 3440925))) (node (node (lf 11745468587) (lf 9297978767246163886132) (lf 11745468587) (lf 11745468587)) (node (lf 7047094345) (lf 936856485035114564) (lf 7047094345) (lf 7047094345)) (node (lf 15638241481) (lf 1107967979624333334) (lf 15638241481) (lf 15638241481)) (node (lf 3285391) (lf 8560226106682844512324) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1204363) (lf 3473789) (lf 9076843028238220197958) (lf 1204363)) (node (lf 97318390292621) (lf 9298167919530025418806) (lf 97318390292621) (lf 97318390292621)) (node (lf 1663051) (lf 1130537660177088582) (lf 1663051) (lf 1663051)) (node (lf 130307497500845) (lf 1044917583901818902) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 9887797112474035109892) (lf 112162266251316) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 16308920467) (lf 1044920335097200652) (lf 16308920467) (lf 16308920467)) (node (lf 1089988771796639890) (lf 7231862342004387381256) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 9298262528114529304756) (lf 140750776483872) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 10256632912558071889926) (lf 7822338305145354944536) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 1548459) (lf 1130534358420930582) (lf 1548459) (lf 1548459)) (node (lf 1810635) (lf 6051171644292049518604) (lf 1810635) (lf 1810635)) (node (lf 17249067261) (lf 9076843009546522525732) (lf 17249067261) (lf 17249067261))) (node (node (lf 3557138469) (lf 117660629778496) (lf 3557138469) (lf 3557138469)) (node (lf 1613893) (lf 140748629696550) (lf 1613893) (lf 1613893)) (node (lf 1990891) (lf 1098959680723746836) (lf 1990891) (lf 1990891)) (node (lf 3522875) (lf 8560226095687728234544) (lf 3522875) (lf 3522875)))) (node (node (node (lf 10000375941) (lf 109961363914776) (lf 1153055658985029712) (lf 10000375941)) (node (lf 8707709976289488437388) (lf 698136016694919176) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 114912724082885) (lf 1130537662458789992) (lf 114912724082885) (lf 114912724082885)) (node (lf 139654017663206) (lf 9076843001849941131286) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 1171471) (lf 117660629778496) (lf 1171471) (lf 1171471)) (node (lf 103915996881045) (lf 85221681070094) (lf 103915996881045) (lf 103915996881045)) (node (lf 1098999269653364932) (lf 792708304966385672) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 16577650871) (lf 6494001601647080685604) (lf 16577650871) (lf 16577650871))) (node (node (lf 7896026202252887867526) (lf 6641602571436743295004) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 4362575917) (lf 138001997414432) (lf 4362575917) (lf 4362575917)) (node (lf 8389402717) (lf 9002803818478277361676) (lf 8389402717) (lf 8389402717)) (node (lf 3260675) (lf 936839987327336486) (lf 3260675) (lf 3260675))) (node (node (lf 127005338427527) (lf 139653010145376) (lf 127005338427527) (lf 127005338427527)) (node (lf 1026932878649892996) (lf 1130534360165761072) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 15906676901) (lf 7674638249566820237332) (lf 15906676901) (lf 15906676901)) (node (lf 3227975) (lf 936857579513495608) (lf 3227975) (lf 3227975)))) (node (node (node (lf 4765048839) (lf 139648446742556) (lf 4765048839) (lf 4765048839)) (node (lf 96218744414351) (lf 1130511267736879112) (lf 96218744414351) (lf 96218744414351)) (node (lf 5436432455) (lf 1108019659154571380) (lf 5436432455) (lf 5436432455)) (node (lf 1657385143260479536) (lf 91263223513120) (lf 1657385143260479536) (lf 1657385143260479536))) (node (node (lf 46731190509587) (lf 139652204838996) (lf 46731190509587) (lf 46731190509587)) (node (lf 93696104730989123407855638) (lf 738675560972320788) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 135804653068487) (lf 1107960283043135496) (lf 135804653068487) (lf 135804653068487)) (node (lf 2072827) (lf 8781442902787499622436) (lf 2072827) (lf 2072827))) (node (node (lf 1677893641) (lf 100067101294636) (lf 1677893641) (lf 1677893641)) (node (lf 12684992669) (lf 882795697320525860) (lf 12684992669) (lf 12684992669)) (node (lf 14832738461) (lf 891790796242812942) (lf 14832738461) (lf 14832738461)) (node (lf 3244301) (lf 8560226090190170095654) (lf 3244301) (lf 3244301))) (node (node (lf 3825606693) (lf 8265096202707324796972) (lf 3825606693) (lf 3825606693)) (node (lf 4899528773) (lf 138004547862584) (lf 4899528773) (lf 4899528773)) (node (lf 15638257863) (lf 8781541973183208931348) (lf 15638257863) (lf 15638257863)) (node (lf 3359067) (lf 1108015258624950328) (lf 3359067) (lf 3359067)))) (node (node (node (lf 110511187370117) (lf 105564659515436) (lf 110511187370117) (lf 110511187370117)) (node (lf 4362477613) (lf 140754333794312) (lf 4362477613) (lf 4362477613)) (node (lf 6510223437) (lf 8707538817509052563464) (lf 6510223437) (lf 6510223437)) (node (lf 13724936101522781798484) (lf 114354578456608) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 117108525703317) (lf 100065759117336) (lf 117108525703317) (lf 117108525703317)) (node (lf 31339772813337) (lf 1130537656821645332) (lf 31339772813337) (lf 31339772813337)) (node (lf 5704851481) (lf 8707800026287440527368) (lf 5704851481) (lf 5704851481)) (node (lf 9445872513899808129212) (lf 1153029267752779812) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 18143888187405) (lf 105565196386356) (lf 18143888187405) (lf 18143888187405)) (node (lf 17114325167) (lf 91269867438118) (lf 17114325167) (lf 17114325167)) (node (lf 141302345490641) (lf 7231916388498450808846) (lf 141302345490641) (lf 141302345490641)) (node (lf 3244321) (lf 1107982273275691056) (lf 3244321) (lf 3244321))) (node (node (lf 15772016811) (lf 7896071253637961613364) (lf 15772016811) (lf 15772016811)) (node (lf 99135754491495030974873608) (lf 1062957274601717828) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 16040960235) (lf 738672806019235862) (lf 16040960235) (lf 16040960235)) (node (lf 3482023) (lf 8707908145663846449220) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1409359877) (lf 3383707) (lf 9076861042636729712710) (lf 1409359877)) (node (lf 97318390243469) (lf 9298077853035035983936) (lf 97318390243469) (lf 97318390243469)) (node (lf 13758980235) (lf 1130531063778312272) (lf 13758980235) (lf 13758980235)) (node (lf 1067481769849749676) (lf 140747555143702) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 95118293049483) (lf 139650057355316) (lf 95118293049483) (lf 95118293049483)) (node (lf 64325255864371) (lf 1071941932861472780) (lf 64325255864371) (lf 64325255864371)) (node (lf 6241820693) (lf 8707601867903835865096) (lf 6241820693) (lf 6241820693)) (node (lf 69826975031351) (lf 1098992666072973344) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 10256777044238889312262) (lf 94568469331996) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 1564843) (lf 140754333909014) (lf 1564843) (lf 1564843)) (node (lf 1827019) (lf 1107962482066194444) (lf 1827019) (lf 1827019)) (node (lf 17249067201) (lf 1153052357497307172) (lf 17249067201) (lf 17249067201))) (node (node (lf 125906229502117) (lf 117661166649416) (lf 125906229502117) (lf 125906229502117)) (node (lf 11953940561512800755716) (lf 882802294390292528) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 7047258181) (lf 7231862348601457147924) (lf 7047258181) (lf 7047258181)) (node (lf 3473729) (lf 9076734929752535203888) (lf 3473729) (lf 3473729)))) (node (node (node (lf 13221666949) (lf 138548666662936) (lf 9003083094431732973676) (lf 13221666949)) (node (lf 61026184060943) (lf 1130485978969063432) (lf 61026184060943) (lf 61026184060943)) (node (lf 130306155323589) (lf 1130534364192292972) (lf 130306155323589) (lf 130306155323589)) (node (lf 139654017630382) (lf 1153055655092715542) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 11678113930) (lf 116561655005256) (lf 11678113930) (lf 11678113930)) (node (lf 1098981675319574692) (lf 891797947900542990) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 9003002017000365523092) (lf 8560081958509419560968) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 17249001717) (lf 7674593222366639472676) (lf 17249001717) (lf 17249001717))) (node (node (lf 18143619768341) (lf 7379508363183486566428) (lf 18143619768341) (lf 18143619768341)) (node (lf 4094074909) (lf 130852286480416) (lf 4094074909) (lf 4094074909)) (node (lf 6241820701) (lf 7305793435686459179020) (lf 6241820701) (lf 6241820701)) (node (lf 3416479) (lf 1098969576328593446) (lf 3416479) (lf 3416479))) (node (node (lf 126456052375686) (lf 7527082324569524437036) (lf 126456052375686) (lf 126456052375686)) (node (lf 5839069255) (lf 1107982275759226928) (lf 5839069255) (lf 5839069255)) (node (lf 9003074085041038983332) (lf 9076590799171296296980) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3424585) (lf 1098987168514752568) (lf 3424585) (lf 3424585)))) (node (node (node (lf 13355786375) (lf 1490998) (lf 13355786375) (lf 13355786375)) (node (lf 7010555477762724118670) (lf 1130517864806744072) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 7449747471) (lf 1152998479547695112) (lf 7449747471) (lf 7449747471)) (node (lf 1990771) (lf 1107976775717404704) (lf 1990771) (lf 1990771))) (node (node (lf 46732801187861) (lf 139653010145376) (lf 46732801187861) (lf 46732801187861)) (node (lf 105015642742935) (lf 792718756500865044) (lf 105015642742935) (lf 105015642742935)) (node (lf 1108007568553951382) (lf 8560172030501967134728) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2072701) (lf 882795691481956388) (lf 2072701) (lf 2072701))) (node (node (lf 3825410057) (lf 116559775957036) (lf 3825410057) (lf 3825410057)) (node (lf 1564735) (lf 936838892849070116) (lf 1564735) (lf 1564735)) (node (lf 794719) (lf 6493992582353198022670) (lf 794719) (lf 794719)) (node (lf 3244303) (lf 1153049059096592422) (lf 3244303) (lf 3244303))) (node (node (lf 7046897701) (lf 9371846805035894243374) (lf 7046897701) (lf 7046897701)) (node (lf 57729796874311) (lf 135250333057080) (lf 57729796874311) (lf 57729796874311)) (node (lf 16040911015) (lf 9003074038853966594068) (lf 16040911015) (lf 16040911015)) (node (lf 3375457) (lf 140753863868472) (lf 3375457) (lf 3375457)))) (node (node (node (lf 900803497552822404) (lf 117659287601196) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 106114751783085) (lf 1130493675819008012) (lf 106114751783085) (lf 106114751783085)) (node (lf 123159329734856) (lf 74770549047304) (lf 123159329734856) (lf 123159329734856)) (node (lf 16980549875) (lf 135247849521184) (lf 16980549875) (lf 16980549875))) (node (node (lf 99516339626117) (lf 116558433779736) (lf 99516339626117) (lf 99516339626117)) (node (lf 4362543157) (lf 1130493676490096662) (lf 4362543157) (lf 4362543157)) (node (lf 1549291054145634328) (lf 8707908112678497615880) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 14093884496544902398014) (lf 8781541981979301953572) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 103914386137229) (lf 117659824472116) (lf 103914386137229) (lf 103914386137229)) (node (lf 11806208975238779568160) (lf 891803996086911014) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 140752589668572) (lf 8560172033800502018062) (lf 140752589668572) (lf 140752589668572)) (node (lf 3326245) (lf 8560172052492199690288) (lf 3326245) (lf 3326245))) (node (node (lf 24741897609229) (lf 7822338320538517733428) (lf 24741897609229) (lf 24741897609229)) (node (lf 128107132035271) (lf 1130537660042870852) (lf 128107132035271) (lf 128107132035271)) (node (lf 1941613) (lf 9076536757075279380502) (lf 1941613) (lf 1941613)) (node (lf 3342709) (lf 8781713136357328388164) (lf 3342709) (lf 3342709)))))))
set_option maxRecDepth 524288 in
private def p31205 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x147c225519d88c23c22271c5a509420e82270c4e10a3a138a8cdc06b21c9466624684dea32f198c2dc8598a327128c1d042ef85de464c08e5195828e393208cc3c10232464e8c587b885df173426783c085db0bb418e82eea323013408c475f90021d7a8c7c011001a04c28c6c00d0265462e3f78768858f01941e642c3858e0c5416151898a8e461e2b4857ca18701ac861518581ee154c25d4d9188f645f209cc15f02ae364209ac139002a04d2887c6b1221d460e01c81a092170c0c17a82ff121546068c08d91029e361a8c0c159028a37928bfc0c7020d45f62a3857c8c4b005c050906c8c4318942c78620a2f711ec2a48454a2f3205c3c5c7f70f1545de35f84baa2eb16f40d45173895a14ba8b8c6d50c5244a282ec6d50c52417247bc8f911ea0bcc47b516f86e60b9a8b0c0c702653f1e7e28fc90c823f1a6e2c15d02a637123c4d1610f1145b62da90aea2d717dc392861ca2d3031c086516782060b028b2c0890175458e04480b0a2c3204c410515981de45628afc7290b01160e2a38549077516062c185130b014576414879786221e943cb42d785ae456e411879190121e428acc5530705061e0b78186a2af02240575155891e19b28a9c7b50ff320343fc5151811202f28a7c7050c6d45360f88018a2970dbc1c5470984a61c2431c514980ae0f023bdc77b0ff71fbc3fd5147851a0cc28a2c5df0b31450e406874c95ef2f741508af68f93205440487c8a2831b4c82e513f8b321b6c334852ea17742ec0cd513d86c60df268cc025005a346289dc80b0f65395672a913b1cba070c727513b83b6073c7214e559c8a39ac0e48e54a273146c296844c8dc71b4c371513780b601ea370c6d30dc144d636983410dc5199636d86649237054c251891aa26718ec0f783308ccb199429751318d2a1bd205ac0c7021102ce059800f016944be2a783a508991f461b187d0a25b0d1430586e68def15d41c084358fc61f943d041118db20dc42b587210e22176c1a7854b0dee17dc08843958ad60e52218c4310a1610d2895c6d70aa21a2437c51298a82181482e43958db21c841b887128727155437b41118dae1bd437b86630b661662085c10b00220442041c39506260e4a040c083001a0202893c03f07691cce00b801501791cc600587330e6144962fc84228873022c21c80b0a23b01a488e51238db21a9c388851d0cd944862ba87010fbf41543ef511f84fe425a000c00121dd447626c90d6a2370ddc38a51198b5e0eca88bc5b10be1445612d80c0a2270934888c5e50379443e1ba870e896312ac258852ea21b17640df510b8bb206f2884c2950661441e2a78450a20b1a443665103851a0ba23e8c33b07011ce639c87d10a0143a60b790e88e2b1b6438a47938fde1e4a880c5030ade120a87fc041003143f6246852e8ffb0fec87b40e3800e00040714761901a1d8239dc73b0ff92b3e5688acf0a5d43ee2de8041076d42d63ee87ae81c7038c85a85008ef31f3c4068778a1f30ffc87bc5d7079943d625189108eff0324198473d8e7a1dfa879c173011d43c61258249066143be28090b7074143b63f787d0a1d7023405e50e98a5e0c6c0c450698bba179413047c5a0d21f12873c5f70c6d43962f283cca1c7178c0df50e1818e04c27c7c6411f1d437e23d857c8ee715343b950dd86ae061286dc0eb01f600620c2c553030943662a784b8a1af17841e850d58f9615d2869c5e507a142fe0b790bea1a317940e050cf8a9211ec22650cd86960e3a865c7ab0eaf20043ab50bd82de42f23e1c81f0f851d8e3f78762a193152422650b5a16a1d82863c6d70ded431640687a8a18717940df50c18eda1f823a1c7430f891f2e82c87e08e831d043e550b182de42c285fc557217b0d340c350bb8f5e1f743be50b98a0242de3d490b5901a1f3a824c557209142c62ac90b08e1f1b6438750b382e602f2858c35b030d42be2fb861ca15b207432c50ab8f1e202440a50a98bb618da853c1ef04c142962ca85970c6d428e2c6858f0c6d20463a288188e7f02442ff908e8cbb2044303873f0fe61972850c6292132427e32d881d903a207c3f8509d820a0ec426047f58e861fd283cc34320f1426e82a880ea1331b542b386290df5425e1a5838aa12b0bc4849c32504d142460538186a11f07bc119504f8daa18a482747818f02202c3d3508d862e09a2845c41f0a5d422636b83590c321be2835c6d320d5421e02c807d001e02f2842c0610179420e3ce876d90261db2840d07106f941fe054819d0469416e82d865ca0fb035433784baa0f7181c10850798a8a181c3735077851a41d60f78351066141ce0b6854502f141c682c879ca0df0d4c07a8382a0db061c0c18353021941ae2a286e48fd303f40b5463f8b720ee231ec63d0b2618fa05fc0bf002603023d1c82906fa1d1e3a387a28e5f1cbc3f4858aa0d31fdc4125067824e05a2832c8250f1b1fdc3c6506381fa0592830c0c70031417e24684baa0bb1964373905b8fe641664098810a0af016405e5055903e20723a4c81d104a1d243a1880f0f8a1b9c2858464a0a70d241c5505186a208ba827c3650ace1c04826c3812097207440f879aa09305bc055877386ae061a3a2c7450ee50e16239855f0ae906160b780f703090e0e0b7818486130e141848382a08f05b429c8339031e05e2822c41d0895) (ReplayFast.packedGroup 6 0x470c06042ef85de04f43b586a100b647a403c42ef85de1dac350805b21ca0e226fdc6890e550bbe3b582ef0d42368e02d80310f53058403c42ef8ed60bbc75f85e509820ff477883d30d42016c6d184a323961ea440687cf2379326e02d80788d4337ec35080551df21dac771804d1ace179411b8ed100ba326c8d581bc846f017412681bc846308c418b8236a3a303540b251c3849a096c8f98ed09e1b138c85b85049e13017c1e84ee39bf63afc02986a189823b8c90191d1011e17943b5805f037a093c78490c3059237ec771814f23863c3426586a0a387023c2f2876b00be470c86151d189823b8c0f28ed0a37b46f428051cb805647f28d6c017015941de02f8f0f8bba0f32785c5f70c35023e04791e71e1637ec3b5803100b6023c09e80789e1747940474b618b6a4742402c37320ed1e162ef86368ed31e643c2408f89823b8c901876b00ba130477c85c307c2023c40281611bf613241e087b90fde1da45b085e3037e0b2408f4b618ed6130477c83e1011e20140b08dfb0992170c1e087b90fde1da47718f0d05a2047a5afc51509b520161778ebf0ed60174489808e8f77107c22847b38ada446a047c08f07133afc177c4c103a63b8a047cef909823b8c1f08da30b861dac02e808f1bf6031426482ef07823c343dc85e32395023e3b5805d1df247bc2608ee307c2368c2e18b6116be07948718ed11e1a131c8d487bb0f661f7440588050f9a140424c84a509463c3c7858ef10b7200d41dd91ad05920b7c16c81230d46006432f808f050a0a041c4914d0661023e20f81b5049e09241268599011e11242fe51ad8ed613040f28ed100ba46b477c51ef9dc613048f7920383a63afa8f7c4c107c2368c2e1876b00ba480c78685e3240a37ec26483c10f72472e3f78769239647ba902cda324063c343b5805d21c5480e26083e1098e46a43d9880b0f9a14042518ef10ed600d4900c05d00f144862b09120a1c70b9487151ed8e621ed264dc64909811dae2608c9b03d23b8a350c11f0d421daa403d1ed02391a863cc8629100e1a828ffc24d017d18962ab8624a3fb167c8c951fb8cca14bc8fcc0cf092d47de1138286a2e701ac86940cb819614ba259c4b322e546b60dc824d049e46b28fac4c9078147ce3248f08a3e301941e8514f8bee453a8f7c0c5028a04728e7c4d7239d46fe03484d9079d46762a784ba9e0f175c8f144c1a33a3c1c2eb84c107a646fc8f1c05f079946fe8f191bf1d7d478e783919d0bae13041e9806b0799469e2e985f0a33b3be48f191ef193601646b38f07233a469c77c51ef9df20f8c26051e39df213041e983e307ae326c77891d7806a01f28cec5d32339469e26083d71de23c1c1e985af0be11d76405875c8f2b005c0614311903e1e5418844c18982469c0358ebf00be46fe8df8c9aa34f3c1c8d384c0a35f02ac08451a79df2010c77191a700b601746fd8ebf059a17440a791f0a34f3b8c64d91d71dc6019c6fd8ef9193646bc8d351bb8b5646da8dcc5970c750bbe26782d105dd46be16891ba8f5f05643e944c18f5e326c78384c1232b175c20183cc9c9b1adc176491182c201fa260c7af19363c1c77c9195122217b42048ef11c9a3afc8dc8ee2897b12f428a84c09c9b3b8c8f181bf05ca3c3426385cd059239343e98da3122700c403c47d3894600ac28087cf0fa620343ee87a9100a0e842c386a292233be48ca8e4d1dc6244475f807f0062368c0ac91ef0d8246bc78649119df217640df807f05ca00d40188f0d1de2368c26384a302b22444489848d0972144c26d4e4d9dc6393475f91b9a34e46be2e88057098e0b3c8dc91a89c9b393477185d9037e06f417282df02563c3426391af23e63b428dcc7bb0fba201435186612371465677c8dfb232a1324771814f08123bc402a91f51d7e17441e087b310161f3428084a1237147d68ca8ef91bf613242f681bf23d621a28f9c37b04f222dc88f887ea3db1dac3cc87d4a32b37ec77191951bf63be48f68ebf1dc60b342e8805523e313241e087b90fde1da408f51ef9b463b8c78582c3054a24228f6c5d9037e3be48f58dfb0992267a8f5c6b709c147a601891e79b46054c72651e5829239328f1c15d1c991ede3af87b6a3c3154c0c151df8b1e18ea8eec32504bd476e18b825ea3b300ac25180c5074204743d3876590161d928ebc1d11d7d474601d91d0a3ab1ea4251880d0f9e14128e9c24d2215474622483b6888f111c21e852ea39f134c29751cd825605a28e5c2c9037d47262fb91c78c6e4716353859885c3012c8d442db85b60b8419847af8f5e3c1a8e0c3fb0be146ee0a685cd237546f626183d08fd720343f5858a8f5f46f48e046778042128427186770e771cec3d751bda37a3b8c2eb81bd03c6057c768824d1ace01148e287fd1de1471601080730e9a20343d484e32371470e35b83d0a287450c03951bd9df246f42ec91c19d7e46fe0e88ee2a37b3b8c0e881e31d7e3b448d781bca377012c26483c10f661ee440587ef0e961da40398005023946e678586c51e1d46de2fb861ea36b17dc31d51b383ee0cc28a1d1430f511a960bf810e8d431a942c486a0a363008427151afa34a09348d6cf0908c2359a8d5c25b1e11469e8d38f0ca353173426383c0a34f1b0c78751a5849e442a8d1c255017d085e11182170661468686287b4a33f)) (q (ReplayFast.packedGroup 6 0xf4c1cb8403081616c480f9033034a069c10f829b1a92113c2148d611bc2058471d84e10992232a6b0c027027a128c08b8d610f59425e02c807d00663c6c7eb907983be071481c8d671ec137fe1f5903907ca0f5c81990f9203d35863b18d6101c935be01a840900f917162e085c5046e3d826b2c40100f935860bb8eaa9aab03d41a985570705354602c91509a2f09548b2445583a63f5a227c44f0a2e115208bc02b022d22de2648dfe8faf01548fa46a38cfe1662260c66109c61a8c3eb87ac800713046aa8d511a2e3594001805d011e132483c85df242606f46af825904f209f443f9097116d35562608d551a2e3594001808f1da235846b78573098e236483c85810e52484c45b837b1abd44b62648df6a1970db41c64f138ca6191c76b4f01851a0af26fcc5e3037935b614a906a9ad707dc2cc4d698d221a3c1dd44c1a45613026b1c4b50775357636185808983358c260808f225a357468b8d691c960dec7704d699e2621aa6b1c08f0ca613026a6d2111bf11306001805d1a9a13026aed2070ae6100c7274d4d811e000c02e881f240a345e001805d21a513068698ece800713046ae80031abe072c6b047778d2212da3b3c5d323691d7e2d18087004e081c04c90cb073d1d7628e84b88983023c22e912d000641b420191ca801313246f94003a25a35a420180031aba359426085d1225a100c6b283d3011e35543ae8d510992002491f83c08ebb023c8968d550ae610246b184031aca0f4c02d875d0fee345c01384292476016c3af84a324411d7e28290b707391d7609e81611a9a00ac25185050f9e1f34862913b09c646a46b686c11add000e8968d690806000c9158ebc832748fc0044003a456000a08bc4a3073900262b981490a05000e8968d690806102477783d3011e35ac7259207000647bc3fb40039c96013c09e8f0102c23b846fc82cd2416000c91e87a70f561d743b28777022e064c0048379246e02e2001c003000a045c3b3875f0eee02e40c9823906f20a12780cda10056128c28287cf218a138c1d0839d1e02168c2128efd044e0a1c0598621069a1bbc1c14d6ba25a35a420184091dde0f4c0478d250852021c7258d6b248200c403c91ef80b647ba920cd25010e10a46b58027009e05847708df9059a482c91e87a70f561d743ab80b9013208e40fd8280a47b138c3608f00a4170bb490888a89ad734940138da12416128c04b90cb073935a66b58d5d247a35a291fd0ed0f7148f60e98d60a477054c910d1611a99487e8d484c7243d3b1685286bc9ad735ac0478ec5244148e62a586f0a46f08e414251ef9bf205244164ec59ad6023c8f78d6b011e11740e98ee09ad7023c02f8d6b1d8a3572789d15f10c135ae02f808f1e2635a432392351ad547568ea87a4a46b17741e84f1380be023c22f8f1307a217740e98ee8a467032417852318a8e12e2917c54908953b1622f83d10bba3b12789c45f07a21774789522d81e2034a915c45d011d48a62d283a0a44f132c76d5225806a488e2d783b6a443117475e4dff898e37fa90fc7b921da140a896d12d10c548762ef81bf0032486e14980d2a0db41b47728eb9039e3b2a90cc5570305485e25c85250899485628f857ca427017440f52118992132c781520f876e0ed42dc84baa41b09ec827520b9a4a392c0bb8da0a413017403e52078ae6392a902c45f08ba3bfa901c4b50c7d47f602f83ca901b017c40651f38bb217c28f7c45d1df547a620f90f296b72d6c5ae852e8017462c005509586e642528f3c2cd059e37fa8f2d0c507394786214839ea3b316ac2f851d380b604ca8e5cebd1dc2072c76751c3811610f489251bf8ca6192c78946638da2198c36751bd8b6a0eda8d5c5d30be21c74851515580b601f2898d0a3234d44b6238808ea2531ca4041511f8ba6439a84ec71d0b0142463268efca0f715340c1507988ba116c6b5506da0da3b4c0e58ec0a0db074c0f28eb6903f093c2ef81bc902717941e7480d8bae0f3a405c14523b11d26369874881830184060411980aa046233bc3ed0ced20263699128900705bc8364801868a41ea3fbc02f00f11fbe02c80788fdb1b4c89647e58dae44c2088c11107291f8e2a7909c82f305b40bc47dd8aae4242374c6d30dd105ee0b6817a82fb05b40be46fd8daa1bf2381c6d50e051bfe36a86fe8df71b5437d47db8da641e2372c6d30dc91b9e36986e68e031b5438047a587d6472a3bac7a50ee91f663f287d88f8f1f943f147998fca1f1a3a8c7990ea11d6e3ee875a8f831fdc3e047bf90121efa3c7c8090f1d1cde40987368a23207c28847d78fde200a3bbc8010eed1d5640687548e5b202c396458b8fda162a288c7d70a211f663ed85108e6f1f64288400b8e6e002a39ac73500151cb6396800aa1c7165c30e50d182de4782844c5dd07910b861f182e0a0d71b6c8aa4d19805234621c9c6d707253be61b7911e9de3176488b477382de1dca069c17101a519b636d866c8e1b1b6438647118db21c42389c6d90e2506060b78180830705bc0c1418982de06222fec6dd0bf91bd636b86f48de71b5c37946f18dae1bc237cc6d70df13b8e1a3906a9da3019c8714ebf8bc246fa6b3c06323a51dae03590d08d43155484444c180a2015c6ae438988820eda177c48d09b5023e1778ef9011e015c75f86a10ed613040288d6700b6) (ReplayFast.packedGroup 6 0x5f2927c5470afd49362f091e2a497205c3e08432a49312dc01f91bc9a5300f40d04c5d98ba34a40ee8d3aa48f16c40d150bd8a9a42f2922c54d030d490e03483caa4830db41c7523d82c24582877c159094600ac877523b8b6248de01981a4a4572034201812b00fd2036201880ca0c30184830479580c21e5409d5229806e02c2905c56b0e21481e0328f0ea407129c91451b9898604ea88ac06322293f5e166885e9ec30c443c382109a1716548dc401f803e0fb48c943878b76068a08cc3870661002e0058d0b1fae04640e88f60a38316bc8e04fa78b7a480a08ccfd70016342c08c81e31f4d199e33382988d4b00dc35246fd8b7a010437e5125807a16ec15d81a69e3700ec1da4c4b8b7a01041dd408b8116449208cc119049e177c8ef8119049e177c0de800d0376002c68581191896311c7eb81dd1e3606940d3821d042a0a3419883750c7948161268280a40701041dc51ff87f20e228fac5af080a0e228f7c0410e69478601f9202871300ec1c451d18b5e47d2820c06b0ff940e603490f6a06716a41cf4d498bae352280fc5a923c138ee20285f09b0b10742fe45c5851a0baa08cd0410b8a002c68581191f4e078c7eb4119a06640e4006800b1a1604648ff4d4987fe0b1a08ccd671b0a118408c901e8b8b41040058d0b23a235242e2920b1c763c6c2d883d30016342c1f1901f2003175c2f84e3b8016342c1e981e1038e40e47b08e3b203e01ac87b4e3b80160f8c68545c58016342c8009033207247bc0058d0b1896311c2e28e3b23fe444e0338734a067002c9038d0aa003002c685801d240a407c8898d85008a01cc3a687552416002c685808720023c6c0e38f6100d6046622f8118a003175c0058d0b003a16c40d281fb013210948fa9001085240cc910c3ff0be147d61fd83b6a227002c685911323ea40e2889c0650016342c0ea81e71ec2444c7d352058016342c2308d85240a482e81c920783d23f5a902c00b1a1647d68fa8fa71ace47fe7b081d11fad47d60058d0b1896311c0e681d91ec23c6c0318734a3a3002c68591d123df3c6c0ee8fd6a3db0f4c2f851d19fae002c68581e303d23e9c81c821f1889440602e807ea0f30d4c0c04eab8b76069a6ffc51309bd378607e905e9acb04940694d618066017439a4c458b620692465c51d0af9046687c90328017002c08c47a982ee2112005c05b00163e9c6258c4711963c6c0198fd703ca072c3d448cb83ae3f5a08cc8cb203e017c08c8d49005e3112465c8cb023235240178d611aca48247b04d6580163e9c0e58fd69ac3002c7d38d61207235940e78f609acb01746224d619b0a102c6b048cb823241e2165c4c907ba0f0208cc1191b0a0b2c4654c49806608c2465c0590122002c7d3807d006a00cc8008f1b046208046ff88788597002c7d388cb203e100c20082cb2071232e71d81191b0a0ef426484e11196312481c48cb8122102420590012066113c21488ca989301640058fa7039e3d8488a864920810b2e329903282330464165807700ea31160058fa71896311c7eb81d703ca072c78d87a9a0723d8439ac5d90b621bf60df81bd034e20140d242cb823238ec165901f09c2132441e85c582923aaa22ac5bd034d0b2e04883fd08024004819844f0852219208cc00b1f4e024471d8119040a138402f807b006600c478d82311bc208040a2882e840b218c41684f110d104660058fa7012247446f080311d563f5c1bd8861023207f61a5838b063e08ca08cc00b1f4e38ec755837b10c2046478d8c451892216410281fd0596414c0d042cb86be0dbc1b6837110b6217c437823f0596457437e411981220654100823110b103063ab8734801704647b09213208203046c2800b0f51064e01a840700f904762de81a4801704647b09213208201740058d49005e01f420184012072191c819400b82323d8486182c900ba17146f080c11b0a021c01181930802204c04084c3027a04ac71d804d018a002c08e4193818236148198193023303046c284552072046420584032201236610f81a48233046402d807d00663f5c0e28f1a8233115481c8e3b11b217146f08145018a35942e884c90231472e0a291b58fae132439cc7390f7145960628087004647b43eb51019ac2407a821c033034135961e98d6520720f841f5901f2002017c8eb4d6587a617146f08d6520020f5c251901f00be175c03e85f1006616b478d9043097a0a9c16188989acb0f4c0608d850b5e35bc8d3805f20821ea6230901e8b8b00c42e28e3b00b61ea26b0c45d206517167558113006217148198d61203e13842648d652072102c9048f611fae0bb4166898a9acb358480f84c9022613842e2903302920f842e187d702321ed43dc8005218a43b44cf84072002167c1cf8425220135862e290330062017c6b245c58b8a358481c509780be100c03e4d618182361422e88d9a03e214e02f91948b8b03046c2845503273d84909845f2081030602c8d61200200d46b7807d00f240e41e9840707fa1714819901f018237840b08eab1c7613240c987d6818301646b090011aa2352401a807d07fa407c2039033018238ec27084c91d5603542b9817711b241ec42940c180b235848008d6f20723f5c0e98f61049a03026b0cd611fad41e66a88d489ac341e478d8d612072074c8ff8f609ac301640198079212e))) (q (q (ReplayFast.packedGroup 6 0x4d0a162c2c50b560ea420283fb174e2e8c22d91b717690b1601a8a4d007e146c29482c5087e4464310868909750b165d3804987e2218a00fd339058a007c5cf8035149a01045a781dd1735007e1628a8517624ce400d852d0a3614a41cb85a3085a114c3d48209169e00cc01e8a4d15be12e41f68157003e128c48b87b114521d44039804b0092011c5d18b731606434c1e1812b037d1ea628d852d072e114c1628a8517620c64195823326951d7e1cb83d3127242ec1cf42c5a6720c641958233058a2a6c3af8a6500664cdc3d449d3885221ea3d4c03115de05bc3d48b3c8ebf0b140f18bd4858b4ce418c832b046614b428d875f058a081c4e9803508a62a7c5518a7b08164cea551c20726952a7e28d80350a5a114c1628035040e120453dd34110f5274e18c832b04664ce43af82c5040e29ec54f842d269a295401f8aa5084a146c294911913a612ea54fc75f153e4ce418c832b04660b1453d8f0f14b2081c55184bf26994d260438098954714b428d839707ae114c4e74a7ba6721d7c18c832b04660b1453d852d0a364d241cb842d08a62a8a9a4ca55080a2a963278a6095474ce43af8319065608cc162820712b929ee1038319065608cc296851b08a22974215887a897f075c52842c5946600d40198031266e193c54b82c50d8a2a92162ca7b14fa2a3418c851b064e14a455182c5097e4d223afc75f03c62a223afca9f26724d449aa935726b2193c3af8bf3008207645b1475f87b61d7a9abd3570c9e30229abc5dd079a0f4c1fc935726b342cc3278ac6a6af1d7c99d5355a6a24d54215864f18394d56296851b08a2081c18c832b046621ea9a8c1d926a12be61f183f11809274e212911906321b14348912b26aa2f941508af8927305bc49c851b0a52037c25c89d2a6ab18144e35351a6a24d4e0f181cd16ed4d460f18a9f02e205cc88a8b5321fe3bc41e98ab7178a1d7e216875e953f2a7c0f1864517b14d3e0bb8b38953f0c6419582332672191454f5349894e0a9c4e04a9f8a5a05bc28d8a9f14d2081c01a803108a62fec579842d26914d369a68041006a29129a6ca5500662d5a9a5c42d12b94d2649c8177167d4cde9a4933715354d26100820716cd4d1e9a3823f04762e3a9a3c52d0a46146c2948aaf047a2b3a9a2c17301854d0e0618ab2a6834d04215842715194d06549842d17dd4cfe99f81db039e2d2a99fcb6303862e1a99ec6c50e214cee3278bf2a67305c40b98018a66f080c53e47e58aa20d543f24739898e1ce48d453358bca01ac37e5333812a05ea998c53924cd4cbe858803725f54cb60c7819110554cae2b086d502da14e439b5329891a12e2993c2bb26251a4e0fa82648d0b1a143498598a64b105420785d707a14c8e86085748617029c0c442138a4a147c26f420f84260c2c10753218ac2267298fcf6b07da32da98ec5530e461a2498dc35b0de91ba62a0924b0dd14b262ac92c8a5f7156497d531981ea0b0a986c33704da4c3298bcc9f1e22075476153158b6618742cbc5970d2d4c4e2dd81a8a5fb156497e5311861e0aba987c37704cf1abc2b6871084c7099c18f8262a1a303dc86852e186a64b82986c1ed04214c2e07b84b8a613181c13d92bca60f04a40b4530584f61824981c46d25794c062b5871d06ee1c4a97fc54d20dd4bf607a92fb86b60e0a97cc35b2162110c1c952f7a0961bfa96fc54b25bd4bd62f181baa5e7020c978c36f05014bbe392838ea5db00c403e52eb869e1c9c92052e986de0d34973c729071d4b961a790c6a5c7145426f47498c521d22970c0f503011dd62db81a48a770d0c29d86750eea206c37452df8e4e431a96ec5410dcd3d860f68f60a5b719a424b52d984de49da3c3c349071d0c46188878704194b5e2db81a2a5ab1ac438852d38a8e49423edc7db101e4154968c36925114b3e1a6838ea59b16ec2db86f88e370d3c1b8871b071d4b2e0f6826f04211ba630585410dd14b261ad90c6a58f15ac38e857e8fdb15043f652c588fa023a219c41908654b0e2b5857ea5831c8c92f52bf8b6646da95ec3650c52159c85652bb8ad61c528b7c1b322dd4ae61b286fea56f0bfc89e52b58bee16cc30d52898ace4a22959c3410cea1b92941c34b2506020a958c62b10114abe0b2802f22a94ab63928082a5570bfc95152a9851a0b02953c51f08a14a96228844d0b6a0ee2951c27d06f942ae14590aaa5430df494fd0710dcd4a7631490aca53718143715299883210ba855c67521554a5e07e84ba903b207432a52958a9a4a5238cc56b0e3215fa94ac773070600dc04f80e700314a4e14590ab868242ac37252918b720eda947c54d07054a362b5857c81a71244069528b838e3caa944c6290e014a1e2db81a6a50b0dc438f90cca0b7416c3705283a162156411390c6a4b30d2c13f9258a503123426e42d583560b5293fc54b24a1119620c8464a4fb4854228527b81fa0b0293cc063003149de31590aca4eb1ca4939c4810b011d263a48700a4e301a487050ada15a1c02762c5db1d8949be1b6838aa4db45e4106526b8bc20f22934c6310e01499e06c8178a15742ac15647c58e021f142325265891a12da931c31f045d49860818382a4bf1a2c37a525d8fb2209a92dc6890de949661b78390a4af1a7c37f52558e52493a929c51d096d49462b4857e8a770cf429d809501be) (ReplayFast.packedGroup 6 0x30404e82c50a3629e42268731150a08044e94a7982e205cc53c4a8588ba2ab253cc035003129b626082c514da4cfc00f831906561304116809d0b562a148dd9139081217c2536c32b06422c2a427c653152d1cc622e8aba8b0b117453c44c182e605c404e814180660062060cb83058a072c5e6409d86560c840b984c1018202746028141184a161413080c308c22b0a2c2c2c5153e4c9c2ec814106560c849a14141803e17dc1628a9f264e174c31d832b06420504859825e8283007c1628a9f09820304993832b06320504552822c828317dc2d5884f0c390276236801f058a2a7c26080c1264e14b40b8851b02e602742c28a4521fe11340a085d30b5617dc30d83270a5229d4375914f17851616162809d097d050652c845b14d1027626080c115f2030404e8a8f08ba42cc53c409d858a0764060852d0a46146c2948a6d058a130454f80c1264e02740b9817121fe07342c28b7e813b05cc0b890ff0e620074162804b02821ed43de90c50eaa1d449a4809d00e607340f1813d08b62fbc1ce849901b62a8c56d4bef97f62fbc55d4adb97b22b6c88a8aa882831cc416281e302812fbe88a8b7a954b05cc0b890ff0b0b103c7784141809600740e68b7718661d3403981410f561d5c5f74141827a05cc0b890ff178a0e7c1ce858509322a9455184c315c604cc0a08b0698671d545f7d349156e445422d8bd894db2d6c22e90b31559213e18c851b064e14a453691448e6309e416240d7a18a1cc406b839c8183130454f82c517de3074060864b1865030616284c1153e2fbc5308c1d152e05cc0b880190a5a05bc28d80c1089a2fcc21481d916c600f4575934f109d300633f86f48183007c2fb8a9f17de2a5c0b9817100320b1419583190b6a43fc1168b630402187c01f8aeb14c22a5c00d816f084a0ea41d89207158e21f44228045010e4d2406b80c097df2fbc260801f180216ac2fb91450bca14b428d83270a52430c8e086ab089a19b433f861a9803300426082c5189e078c5e64c4f98020b143258c1583c62f62600c4c114ba0b143258a6897df2fbc5248bbb05892fbe9a982c4955f078c5bb4a8d8c962fba536c67f0cda1b0c37a49e197062dec5a584290402273a4a8c5d72381130654f933712a20b1400f832b063216ac9aa822d151a28cc4f0922114b229a42e4817302e243fc52a802706560c842308a37268a09840df82c909822efc53844c18be20f4c26384c114da449452887af14712786534817302e243fc19583210bb2175c2ea93391492098401e823d147229c452c8a550a46146c29484db0972128c26389e0951b0b145468951180217642eb8aae98030b14546832b12a20c84132801f0b5648840de8aaf839a2e3c5bf8461155d10d621a8384951b0c641959355045a25441908a8d07a63bc4585c26126892a366a4817302e20c641959355045a43fc5468951058a0c849ad934504c24d7c585804b1633078c5e44b0ba6ba1d2c89d8b1917f62fac2e491a90fae30047688b0a96334d743a5913b0e9a43148d88c15236246a46278c570b923b443eb8b18a6bf17640df81710a460c8419385290d82449417584db02d604ca546c01d00422a329aec15b00e54d6e16281e316594d662518738a6ab25448599354a6a34d449abc27504de21da9a8d35110e14d56162832b064209949aa910b268d4d5613c8870a6a309ec445534b83b2078c5a95343a16609940de533b86320c9c923933b26714cf618c8327248e4ce4345933b807a0b024a8c01f0bee254499e933aa5ab18dc38b92d4a67b16ac99e861ca6831c5c31b533d8ba60c6429183210a3618dc38b86f50d821c4299dca9f266f0b14993d1c714c12e7e01e932692a32a7c1628951173e471e0f18bd09763174c31b4b9f8ba6007c2fb852306422ec45cf85290ba60c64195822d003e16dc2fb83270d8a2f0e33685989763007c2fb8319065608b42db85d3238d254654f801f0bee0c64195822d0b6e2ec40b9817121fe146c2948a5514c2174c87c8a590032166401e819d147212e42518bc31492015c5df8a5902de148c2948a7109b625425e1ca5902de148c29481bf222a1aac51b8a7109b601444a8c4c70e72281406c8950977f1b0c53a4bbb839629425d8c17302e243fc1e98f0f176229641eb8a5497630fb41f18bea974f02544384b9f8e2218da581c1db14892b7e01f917e953f2a7c1624aa580960f0254fc1e7153d2a8e0b8816f007a042254fc1e514a12a6e2fb9144858b0b145d58b9b153607a45264a9b858a2eac5cd817102e6006401981df169d29ee03b8018922f16d433b47a98b26187a33bc43f076d0b160b881730032007c16285ab0a460c8419385290f5217c41ff8ba3216619dc2fb86370b321a9c99e866c8cef2acc2308bb4858b0b145cf8a7b149a0fb400d801f0b5644e448b8a9b0bee166430d865f0dbe19fc5dd85a50ced2a6e5cf85ab064e14a45da8bc30d8a1b0c5dd866d177e169427186610b32171c3d385f30e5d245e2eb8a85122e2e8a542c32b064205cc2e985d904c2030a53dc2c5003e2e7c0188adf150a146c29484a3097229ec5d391390852232253dc5ab0a4614a420585f10bae17545d18bbf09b60f5c2638a2a9273102c2f842c5803e0cac18c8041045a0b1248bcba708ba2aca3d4c32b064205cc2e985d90bae2ed41308ba308c2)) (q (ReplayFast.packedGroup 6 0x1cc454288630a5a146c29481c516b60f741eb808f01822d5a398c0bb0e6205740b88173105a246603a8a7a81771f4c39889191376246c05d886292372f4402e8a7907d62f1205dc05d14f22f14291851b0176434c2008a9f0afa2f3401880770ae62b8c994891a8177484c5ec8bc90176093453e40bb80ba484c5ec8173017629f62308ab69377484c2d585d91ace17c455b840b080626ec5e6491982e6246482b8ab692331f4c5518aef17a22ddc398832b02e205bc1908173016e246402d8acb044e2a2453e826917b209044238177003200c45714a7d8b56148c28d91a708161d9c2be8ef914f92b2e2d5832b06320c84140828704d245ac1c74919960e0c9c19082e7016e1f4c5518aef17a216ac5bb832b0642217c0d582d310b62f7c13485d523911f4e19583210fa6016402e825f12322e6c55b8b770476216a48cc7d3064e0c8448c805d05ce0c641c5886105f2217a54bc5b70456069248cc05b0fa7027401793388e631cc456b891900b605c45658ed10bb2484c53c8b43037e476459f8b310b8e0b241e98403152e2cd4099923d098e04f43e98ad492332b5c398891915fa2b2e5658b2495fb2a8c0188171063205bc190851b064e14a402e85d914f206fc17586c1057e12dc087491995ae2bf45658b2500ba176453c91d90806059448c473195962c9402e8b2915261cc2565cb2d039607145654b0b96c607145c34aef95de077c0e98b4a95df2d4c0e48b7695b7103403e4ad7965a2ce40ef81e515972c845948aa380661dd254bc5230a522a3620184da950b16ac80049198a4614a408984dd0a3612e459a8b3112322b52532c5db0c751dd611087749233132425181451231007e5468c2115ae007c5b38a8514ca102c61781df17a92a1654b801f95b62fdc56b83d3151a3084542800d003600e4019803d003e29945778aa3181a0ffc61781570f4a1ec43a881d500e62e2c0229111049a2b2a551ca8500662994025803d15de006c56b83d302ae01cc5428ad700660ef456d841117ee00f457784a314ca055c025801b07a61d34862920316163102542caa3224a2b5c1e98a85185e2a3461083ff181a102c532804b15462bbc0ab8adb17ee128c585c6c10e72002a551ca85185e16c418c832717862b5c5468c2107fe30342058a6507a62b6c5fb8c4123621e9c89d82e1188e1eb487684a10a52146c25b8aa317aa04f40e88501171613245854a8595b62b5c0b8851b0a5205cc5428a65167a12dc5898aa300ea0062589ca8d18422b5c5428a6515b62fdc2008c0d0b86167c1e9817102e62bbc01591930f4e44ec3eb8b1300b600625e1c2c1034d2cf656b8a8d18422a145328401181a2b6c5fb859f07a62f548928aef21de074c26384c91716311c585ced116252a162f48b0b181a2a7c5424b0b95b601bc2f48ad7077a104256dca8d18422b5c2038a65080a30bc0f48bd495af218c56b8b0b1626016c0348ada9617044c5858b8b06420c9c5ea82e71fad2c2e4318ad700d6017456dcc0d07c6299256bcad7185e2b6c5fb8af987d6218a56dc17102e600640b9817121fe2d9c56b8c2f006a07845324ad7951a308487c8c0d10c60f8c5328d6f07ae2fda561c26905012a96017807c953f05c40b9806b00312a5e5b381dd17a92a3e117852d02de146c0b980b3015a00ec22540c3849a030a546c4670a46146c59e857d0ae621aa542cb8b03aa30ba061c17300c6030a53ec16f109f213c43049e18a8a0d1c37349d380d644423cfc78b0f3d26ee22f845d1821213e421818f10d51d7e04e875f146e018451e806314922944166832706420b9c42f475f813a1d7c52c8a4d00d6292411d8321016e0cac12f885a8ebf293404e875f00ce2eec524475f877a148c2948a3d09ba132443446778bee0c8419385ab228a1aac17542c58cee0fac162467797d60f845f942c587ae3022060c5b5006a101c33b409d813a4ce4018803301820b140ed8a7d15ae2c840bb875e8183030404e82c515262d8c0eb8bd08ebf0274162832b02e20c640b7817304f20064422803304590306060809d058a007c19583190a460c842d5840b0be2174c2ec85d52672098438a8033268a08b49a3832b0642098413c89bb0c522dac0e18b8e82831c941c840c1813a007c296851b018229e422681410bbe1d7c4278c1d13a606fa427c75f058a07945e6475f858a194c00f80c10a5a146c04e8a79089a05042ef81bf13a60b14427832b02e20c640b98bf30852009c00c8033006208b45b18aeb040216a43af83e5139d274e2ef85f70a460c844e9484f818205042ef801f0bee14b428d809d14f211342918321037e213c54b89d38b564b5430d484f8ca60b120a0c9e1058a050461286491839050604e817102e60504162809d13c22a14296851b14f211341958319045a213c4e98a8d17f52a165498a8f15092a4e0199338951f213c10091be950b2a4c100808e950317648ec4a6d82561adc17549e186560c8406085d926851cc659081d716591306018816481830b1406084c1013a29e439883d3267e14b4291851b0a5243dc5364731858a1cc419580c106321304116809d0a5a148c28d8529089a4cfc4f0840314db29b45bf49e1a67e14b4291851b0a5243dc4f08a6d83862d6a398c4c1058a2a040e18a7c8b0b1c5c37a40c1818229b42c2832b14da14b418c84c1045a) (ReplayFast.packedGroup 6 0x2d6a5f9c0ed00312fbe1c19229030d2fae6b5833097bf00e46224bd980ca10425eac187070600dc8b14bd1a1060c225e6c291066107ce19881f30b312f2601d83ba978b155c7518443030d2f0e20a8f0908192efe02e81b8976b0a0c7384bab874a112a5c7c10303112e2e19d8b6a970f18d42cc4b8383e636125bfc74706fd2dee0f985fc91b300e446c4af386a62bca5bbc52508952dce1a88103015606225b5c60525b92d9e07e84bc96c707bc8284b5b874a12f25abc30506112d4e2cc8b4b036a0ba25a7c231046a07bc1424b4b8d561ad42cc4b3f86a60e0a59ec36b25b12ce636a9120966b102c8f9467787da19da598c3eb23a918960078624957f1a4455f4b2d86d649a2594c34f25dd2c96246930a964306349984b19867e499a589c5af1c750b2e02a82ca804b009480f4ad386862b4a55bc369156d29f61aa8a7c94e30d1c5384a5580be2952585c02d20652c1e29e92b296070fb48d84afd80b648f2579c55324c11c662a5871895df420489a47dd82de1f7252cc34d0309199e2db8a58856b0ad43334a518b72294208ec04102392bae1a792de95cf156498d4ae388124892409c06b10252b5e020917495ab14d423b857495a7150c9994acb8ac211cc94e4ac7830e4cbc05841018202062255fc28d22cd2aee1aa80fd0d2a0b0255bc56524ad2ace2b583750e212abe34884ba955b0d5c94a47df85f20c2237fc7df0dfd2aa61b2862b04ea42b254bc5130a3a2a26348929694fb1a2c3794a7984c20994044927894e315140bd4a698d5e1b2a530c6190725297635691c494b300e411581a8888b10ec222852e8ccf03243334a5588022a92528c03f1ac529162048f06947b00b42d483a09473016c0638161026d1bf602e85e30df928de2ee8636946700341e64917874a1052486c43f0c351ebe09d81648ebf018c8a84731880a245a33bc15721e9037606e883101b6212206ec0df01ba20aa2e3c59f073d14a61fc8916864f0fe40614117a1aa1b9a061c43f21f5027600f80c3013a045c04e80bb0ebe293453082c51605045e08b81e903ce2e6a08bd1c7175502762d583270baa472408b82c501761d7c04e8c151769027605d8117058a1d7c04e84bf00d6171c03184610a51171e58c8ba28a532adc0f18ab2864f0c9c05d8117058a1d7c04e8067097d0c9e1938117058a02ec3af85d9097d0c9e2d58117058a027400681a701761d7c1958321064e14a417584bf00c606ec13285f70b321a0c33644bf897e2abc5b944bf839a07445cd42c580722a5a08bc0bb022e293452280bb097d045e08b934b169d045e0ee81d91735030e00f811701860b1405d8a7a8a372c840e38b24858b0b1431380c304421dd4006832b064242cc56142c5818602ec1628a7b0ba617dc2d58319064e1dd4110803d0346187434282c0858b030c1628b8f03a22f62061c2c50a5a146c54085c70cee1cc4061806b07f60ffc54f8bd903ba2dac01c844d15111cc633b85c7058a1b0448687750442003499d40c38b8e19dc16280c3121919de2ec881f049e019c33b81ba81872a041e980c30a5a148c28d85290eea00f42e7800d234a2b3c6088c5315e62fec5ec804502be4d622e3ca370bb22a041e980c3058a05c42918321064e14a43988775044200f401c85cf001a006c0df8a89084a44e499d83ff0d82136c1758133027a28cc55b8ad3157e2aec55485c7098e1eba519c04508c201cc5738beb0e9a128c8f247319502030c29685230a3614a43988aad14662ab41ff845f011d1cc654080c3058a077439883ff156e117c5e64731858a07740618730946f0b142ec82c90376093c0df800d0eea243429185292186030c296851b0e6207745568a3388c22d6a486cb6b03ba2f62398ca7d17910b161628a810176030c51b85230a521cc451e80671da24694534890d09b60ffc22f8a5c921b28dc2ec83d1234a29a42308a588e630b142ec80bb018628dc39890c3037629e452c47318176044c1908327177e0baa162c0bb0642146c193852914920b1451e8731147205145288a7b05ce059c0e282cd0eea173c9a684b909462432398c0bb0e610b1605d82c50e6329ec01e8774858b02ec1628a7b0b9f01043ba42c5817628e452a82c50e6229ec3ba800d0d822944524817106420c9c1748a7102760b3c2e784c30f5d1cc605d8319064e29ec1608221248d0b1605d83d307ae2a1452c4117803e02ec08b8731058a2b2a398ca510e62298208bc0bb123606542db8775044200f401c801b0082068c14d9205022e4d345288a39146629840ac87a509461eb43b180e502ee290208bcac7008a2b5c5e88bf315d60fb40af80730ea21ec408b842515aa188256bc04507ea07a45718bc502ae450c3d24ad586320c9c34582c09237246c5308a4903a62942563cac703d22ada544c221267a188253dcad5148a29240e28a5093772a244dd8a6094f3093c53c491b923629ea56acad503ba07445a54ad596ee071c5a94acb97a207845a942c583d20b12544ca89170e071c5b14a8983aa07845a54a7b97a207545bb4a7988c229a24ddca490392291248dc1e903a22e1a398c1df03d22912162ca6103ba2d8a05dc73110c602ec540805d14f2439416247d38256059205dc73110c602ec3e98aa315de2c2c542891b16fe0f741eb8b8301822dea48dc5230fa62a8c05d8aef1616)))) (q (q (q (ReplayFast.packedGroup 6 0x49c0d982eca7ef16ac2d986c8a7eb03dc0c44b258aa62c929f9c553030d4fc603081328383019c0e04ad795ae06a42db844aa7df02940798180a19b0dc4866535b80b24d6c05e53ed801e003405e51e5a72a47929f5c03300f14fa60e28e5aa2b7185434386f282370da434f811b22b60b529f3c5b30d2d4f5e2ab80f327ad44f63d18ab6a0cb0cec1798b0720e244f2122d06504894f96348927aa7c704a402c816897f70d5c5fd4f3183aa3cc2080c55306ae029408053e1a2a24d7a9efc1c919e94f761b4811aa5e30d2c9204e53832e394a371d2f1071d07fe19e81ff05460a7437152d7870e4b5c37953db832e39129ecc34f24b50ab619a82aca7af029c0c153d5844e0a0a9e9c79b27a341549c653cf86761b9a349d0b1265e2b1c8b18692a79b1aa424984daa797178489f53c985ee0ab29e3c00f002e04329e2d2fb265e04329e1c6b70d953c2e8518f0aa783199434b4a6186b22982600c35918014eee1ac8330a73b02349dd5073a73a41ca9ddc54f08a64eec22853bf8b6e186a9dec6af23314eee1d28484a77300dc08353b7852a0ba2155c28b05552dfe1b28b7ea76b100403d4703890a3a8a08fc017002202ba08dc5650e05001e08f800702354ece34486a08f2f41cc77180d50f2d4ec61a08b6aa6374e6c4088b0696330c0498d8b18a75f442c367525b8aa2496a9d6c02f015d4eae08a82d6a7530a4c17546bb8aaa184c34386f08d470dd435d43938aaa0e4c37a860d0c261a8a9d3c5d70b3146b634486f08d4b00dc8d686a48f2f19bc82f42d786d21a7c16b8ab68dc71e5c40d86e2a74b00e49d1c5b1034d41ae14a868120d54e8601981a6848f18ac7ee4245848e0c34122539f8d6e04ac72689d309c14e761538ee28d1b1a34368539b867e14fc06f81788e7f0d841bf4545868e15143b6905914e21cfc37353998d5a17c29cbc5d50d7911560208454a72b004400a8078a7271a342cc5391880213729c4c28d0d164e22998d3311cf14bbe28f844ca4bf0d5492f467d86de19e61aa92ee8b0f19f42c38678a71f0dbc594538d86ca4a229c5c33704192e1e3198b8684230cdc1084109801a04229c4c355269a1be29c3c2c1007a0afa3afc2650ebe09829c2c013001a02c29c1c3550d2a154437c5381805e48229bfc05f00f94df622e8d7aa6f70f0c209537983ea02848f453778b6216b41615375891a4dce1d290d8a6e3019c1314b7f96fe1c029b7d1790dc54db615e935503494dae2db861c8e071a7c3814683851a1a3c3418b52a3671b748d95369891a4d9e2a783a5096d4d962c9861ca6c74d7c033825ea6c3153c82f4bcd8db62f329afc26504be4d762ef81bea1fb15542c2c3550d16161263ec54f21f931ee6438c7d039231ea9adc00f00f14d663fb802f002602b25f9c68b0e2e2b9a185c55706a60c2a3eec4950a5d0e0619b83808c4b2bcc1a9816f0aae35543ee862517e62cfa9a7c6910aa64d3a9aac2bd0b760b029a9c2bf066206540f5820ca69f040c82f534d857e16dc61047718ee20842283c5070dcd4d2e1b28380841707b4105534786e21c7c3c353458a9e112a283c5070e014d0e3a28826a67f203c82a91a4a67b077c795533b994e32440ef8caea66f149c28c84b8a47b48f463f8e5703aa39e298dd08306fd036e29f80daa5174c6c769928b197d4c6e98d81d503c23ada3e2c5670f894cce29f833901b7036c0bc53318392395a994c05900ba097a8b7c12722dd4c9e931838ca637324c0e48ca4a61b0d440ce91dea617177c31c46e18a7a1b8296fc1e303ce073479c52dd839632a296cc34720e5309624986a90d06309296ac6c102c20b02663ccb5198e073c683520581224812959c14518d94a9e1a880ff014a060294ec0790fee00c40c05297901e415455b47c98f921b8294ad27914a607945315279949e2e740f48baca4d3016c0985267973a2dd40e88a4e96e7154c5b9526197d230f40ef8b709937463c64d5257964e2cbc0e98b3aa48f491c0ee81d11c85491e63e81c518f548f691e81d303a2321a91ece5d03d231f2914c2b1066148967a08cb503ba3b22910c1df1c8548163a28a70a4070a3435882e8a3cb016c09b51df805e08b28eac067103d471e02e8df8a38b01740df4c0986ee30228e0c4a50dc946c62508fb4971f154c5c75193a5ea1dac0dc806709c1285e14690f5100a1b6c8c949e393c6285a8d7c33b0dc91aee35d8714a34b15945965193851a20141b986dd16a545d634880fd058545ae2ed86bca2cf46ec3684c098c6a18cc604431f863e08d24f1c1ab13c5455628a84dca29f159c9344b7f96fe20a2072c129078a1382070c0e5000a038289ac5150a4a114a890c81114e1444628992a6a1eb0d440cf868f057d439602c807ca1ab181c0f6820c97f702ac5fd50d3833e1a3c16150b382d645540b250ad891a4612819c171051e41d2784c545068e3c240bc501f833a03e4161430b81fe0c2a784c8111dc538ee98687718f161dc26b1d08307012eae2a78baa98af0d4c8b34c538b1a477a627c037235d311e03381bc988302f41344c33864a0c5c15f4c2f864a0c5c0fa82c1057e00f40748018984b0a443364c158bde3052610c2bf058200f40d247b38d5e1eca60ec28f0031305634786cc981b0be47404c09a0ea0a442cc4c058a9e0e945bb84b697f7155c0c44bf781fa) (ReplayFast.packedGroup 6 0x20fc8ba86b7113a0bd445644c19da213040b4532786de4b3a818c3d71f7e370c2509030a5eb3d541eb8f48a177071465650b599920f5c6655031854e28227b3c4851f952686a3389a0996b10b410489be922b33941518cc8918751c4673487990f2328c0e28cd890f34894673881307ae33ca3c9c34d27e51cbe2928517096d1a962b492808ce714742bd4601a06212847f84487a7264bb2183d43f1549091e1238c9f19a207146584247848e07740e88ec2848f3b9c0e38f3a837b057464441af83c6077476a41ad8b5616c42f786c3035a51e468680810d86020c36185b10b5606b4a3c8d0d090e51d47b141ad8d8616c42d585d50d82166c2c885ef0b5e121c2f4858f048e181c352932704fe04f4212837910f206b465a81bd1dda33640168b0b038e1ec40d78f40837b06f44448b0b03ba4bd43d68d1305921e4c1518306837b328c7908b03004207443d88ec9035f1d440de804300e506b624385e90d861754360859b0b22163c2f785b10b5616bc12386070d4a4c9c43c827f06961804212946f28ea06bc4448ec91e4212840d6839b07463c1400d9096835b04f41bc87a70f5a1e4c461867305ea06b439748c3910e06ac1834889805a07144618f670efa128485a83a2835f3bb47ef8f41005a12841d187a70f621cf40cd86730e5e06bc0d6c1ad24822222461c19b038a0a8c7b3487f9e0a3d540e28fc290f316bc2d886c31dee3ed40e281dd1e9251d467346a58c0e1a9443f88788dff158437f487f8c0e220427684f310fa51a443f438d8a9e12da123c6070102091c1c69473105d22fe01684a1054651fa1c6c60710f1091e04086070d324c9ca3d8247118622fca3488c0848f4c9c135827f084a51b41c6863b08ce245485d815f111a091c4634915a1422452a3dc27f010232d665a83ed28e33bdc0ee8fb4890f16bc2d885ef0b361b04361848728e142ee6738ca319b2344c01684a107360c0c85d4cb599ce328c66c83d7038a33cc4e98cb4890f181c3029273090e233445e9037811e3fd481b947b005a1284a3fd0bb074522f623c88bca8f7023c81b82a31f9551c636185b10bde16aca3d8f630d8616c42d585ef28f251c4686547d80ba06f27b1cfd91e3a07147b1547ba8f2020468654799e3a07747ec54778d6e430a786c4a11e1951d62ea805d1bf216bc2d585b10bde164436086c3270209fc22786a5090951c676884c189824822084c01502111a962a49129050251aca3792510afe0dbca38851f259e114ca1f86a5154a05aa993c34b264d0e361a58371072a0e3413f863aa8e751cc0af83ed1f6951ce6738cd907ae053c6798ebf18f151c696392410d7951bea188786a8d7151ca35546d8a92467c2bd546b896e14742bf54698a9e4992782cf0507ae3bdaa33c34f0de52bbe19a827b0c0e2bbaa32c7270de9518e2a3905ea7ff003c006807727fd4eae14593aaa8c309ec1c0527b851a49ea94fc33b04f6181c94f8380a5cb1c9497254338d1650caa2fc27b06f9517629c8842a8b70bcc1be53d98e4a4f62387c3770e1d51662eb83c8a8af18346c2515d8daa07b48ae8b2ca8ab0cfc0bc515b86b2456a8a7c36b229d2afe1a98abe96430cfc590516580a2459208bc537022d514e0ed81c31ead514635b84daa89f04ac8f5544d8d7a1b326b2c0e91ac94b7696e8f33039a332296ec1e325b9512e65c8f2503a23daa4d9c5610aba26caa24c5b90775511e2b0886e902320443f6544580ce4582a21c7e10ae9510603483cea87f004c00680aca87b17942cc5429932e509e2738994979311245e448c1a84e20dc27788c0917f50a445f543b9da2136a2fec1e1038e3d5a0fcc1f90bf950e619c86f6a86f149428b84baa86b0d0c0bc543386aa1be2a05d40b104d1bfe37f8574a8630c7418982bea85f15841b286f6a85b005c00880b0a857156437c527986ca2ce2795cf2b24f1509e27c9426a2970d248a54b8f86a62e3a916c491245922fe45f8836a52b08ac98c4f2ba52a078c0f38bd2999f333c795417b867205ea9a5c33b269550a627c84f31075509e276883c9acb12546b254258a6a14cc464436786ce2162563c5592162022456354238b5a16c415f54218b5e0ee2a0fc82d031a210a342c3550d0a1be2a0ec82d25bf13d44334ccfa5be333c0e781e5194d333e96f8caf0396333aa0dc85910862b4c432522d851e48b291bc5b7246d35961478d64a833216413b8860a6634cc4723541785860b041a881a483e70d440f949538a6e14e42998952a82b1db456953b78b6a0eca5e4c5b517911ae61ba86b9276d504e02f9411806601f299dc03321c93b967729413282207240f0933aa8273b940f481d32675504664a81d51d713b967729411038a077499d54119e72071c6674ee59dca3b040e88c9ca65b4cb4426818d10693caea088f231e5607a46525411a82232fc0e98cb6a82307540e88f70a81f21840c78842a81b14dc29a89a4a8171f1c2ba5409a0e20c22a03c06100b2059aa02c85b04e22182a01c85904da216a1b3c7ed10d90b561b382d4945f14dc29a8533145d5006416819110c122fe27a88be8dd3182c1a286e8a7270054006810ea5971a049c9508395a6420c1c04789a5961e2459651ad8aa246b295fcae7257e4b2230fc5b30c3d4ffe86d816aa7fb2cb49fdd09b16d5165e2d985970c3527e60cb89f8a7f3)) (q (ReplayFast.packedGroup 6 0x11147e184c9029a06b43608fdf03321d2c3a7913b21da161c3eb85011e82172422c8fdd080a3f2c88a937c893b1b0c2228fc3035a47d47e5937d0d8606b48fa8fcb093a3d046b391151ef2192c7ee449d838e3bb40e683a31ef1111636181ad0d8201bc22b8e1f029a0fec24e91d1084a011c0cc85d5088a3f2c8ff85291a9234f47ec8d7b003a021c039874d0eaa026410491171dd9111636185d50d8206640d6845707f601bc70f814d093a474423384d307722f945f48445087a1bc42594445835a06641fd86c30d8201bc22b8e1f029a12741dc85d523a2134c256854f17ca2fa433884450de3135c1e4467183321754228926b083a17ce354859889a701bc70f814d093a0ee42a7905f079112767ef803f00820b0c0b38dcd1dda0a9c4844459893212941dc803f1b99115e0d686c308ae3f0c1fd8ebe88af06b436086c31fbe06642f48ed11e82134c24c84a51b9a00fc1dd83b9080a1bc47e58d3d093a126c2e8804b17ce2f8c740858102b615cc1cd845b0e9a3f7422c845d08ae35ec28887f1039a3de432b82550bfe168431e8a650d6217cc2fc87eb08a219c42aa89e289a71b0c0258ed11e8206b426987d50ea23a040ad839b1a7a47d4378cfcb08ba116c6bd8fdd00c2345c0e68f7889a706b43618e8102b614142b785731f96101424243a3843e04721cdc01d00e50b8e0a684c90a0106b636182e31ef23ed43608fdf0736336458187b10ea200840d681cd1e82134c02383a289a7134c03942e38d863ed43608fdf0736336458187b10ea200840d682e31c3e053402380728cbf087c5ef42e385c60e6c0cc85cb223a103a2e5c5d50be10b8e0cc85d50be21b0c7da86c11fbe0e6c66c8b030f5a43b43d3913b035a33540cc83ff1f860b8c2c385011e82134e0a683a39da2387a171ccd900962c0c3d887510f5a1fec2d28be517d2175426184c91c3e3b447a081c71dda134c01e81a7034a0a6c15b82b1042a19ec198865f05c61af41bb870b1fba1e541d144d399b200846e6815700e50e6e0d686c30d8233547da8fdf033217542698f79073624e47e5439b8736130c4068fc308ba116c6bd91a31fb90e6e1cd85cb09f50e6e2d287cf218a0e6c2718427085200b47ec8d3d058a3bb22e5c5731d01161e2e8914889a71b0c23e8fcb03321754328864b1fb247247ee447d8332175449c43a388c235ea0d6c6c31f6a17541e988da83334d2c2d785b10bde175436181ad0332230c1f683d710f2328c35b81c5244a33cc03581be833306b42d785b10baa1b0c0cc8ef703ae07147c38f491ace484c8e28d81200e1adc40684611fd906660cc847d0c0e18140d6934b0b5e16c42f7859b0d82175436183e507ae40dc26986b7238a21fc4448ec91d7e017c52a8d491e1e272c6958d711c02014c78f8027059a09042e583a30f0206c2269c3d70b36203448a88bf205111f69a585af0b5616c42ea86c320063d8c1eb805d037e408435b880c835b4d2c2d786c31f6a0fb466c934b0d8616bc7da83d70bde17542694199833211f40d688b883331b0c36085ef0b6216bc9a5847d0332161c3bd8cd513960bfc17c81c50de200c490492f48de34d2c9bb89ef0d6e13a4506458799aa272c0ee86f083331b0c36085b10b5e4d2c0cc859b138a161a4eac14918e127367238e57038e31fa4e2c6c30d8217bc9a5847d0ef616bc2d88f05138a00c4904887f25ea0f5c0e28fb4938b16c42d78f0526ee12f450482ff20623ed23bdc5ef1e0d1cee016819a8b0f230c1f68ca319b2344c01682ff0b0e1dec0cd419984fa06b42d886c303f627144e68287269616bc2d585b10bde166c36086c303323e047b981af07ae07146608f8d1e5a51dc40641998332065c304820913ae275439d83e51f0d1cee7ce873b1ef9275e98f81dd1972330c39dc3a30e76161a4eac9d51ed634bc0e2802f24123c924eac3d707461eb43fd85871f22295469b49cd84fa0a1c76e49cb9dee128479049c584fa06b42d786c10d8627147d684a11f0d27160fd82868de3230c2508d1288fb4d2c0d685af0b5616c42f786c10d864b2453e91ad22b61aec378854b139609f423e89c509e6273417f940a939b28041cc8609050e3e024e2c27d138a27fc30482871f51271617f81971dd911f623e893b13ae27040c782ff1d0111f623e84f313a911f623e82ff09e6271223ec39908ea11f47d849cb93f2272c27989cc93f327e44fa8a1b032e182478e49f993f218244f98a1d032e11e496249f993f20e642798a1c93f33bd427989f8a817065c775ceeb09423b7a9a5c5ef10c5358e823818f1ac54bde14690f4a3631db43f08384a16b0d942b292f726953d9e2a4925099ab46c47ef48db87ae0fb446d49a1a8164ae248ac5af0b623bdc78283ed101a328a46dccd909a7478c7e144c19992128466a41ada8d21b0c36085ef0b5616bc0d689a128ce1304040883f00e213e427884f7216a237446d88d509a6151c25b44c1a8d21b0c36085ef0b5616bc0d689a128ce51b446d84c111ba11e47b344c1a8d21b0c36085ef0b6216ac2d781ad1342519ca35946f0982494446a889d0a9a152442a88cf01be0e646e08f331dbe121c0e38914a8db13b427488dd28d62352a34c6c30d8217bc2d885ab0b5e06b44d0946728d22374a35946f11aa227427482f511b61adc456546989e613b427c88d511b6) (ReplayFast.packedGroup 6 0x1af42ed894f03a6073c5ed8b371739253e5bc8b7d09422aba271c1210a4e146425b803306360ca427189db00b6253c5bc81e516ea01e4593816105820e0c56e81a1054a087c4a181771505253e02d80330a560c6c28c832903a6073c5e38b9d14022f5c03c8b2f02c20b0457283830342087c2298a8b085a05dc4a749db9602074c58444e3894228aa000c4c700021ce2090c121046f08fc36641218b86001c2f18ed102421f5c58481e5160a484c11b89da8243178c8e282c9000e1ed43dc90c523162ac402a8ab5141a138c0028120941b2f1c5fc81e514192ad62e186410c9e2ad42508bfd24262e8255ad1b5155e05245974ab19da22c240f28ab1160a19049098b16824313240904ab1960a280458a4aaf829e46d2555c5e3148707445c44a2b96fa074c5e3492f8dba1b64446c24f26151d8e5338a01149d0c9e5eb81e914cd08fe487823f0ec616c48d38007065a0c8c7788261111a1b6431588c6847f08fc2d891a7064e2edc3b1c76309010c9e36e86db039a16642ec8b90847f08fc1938a01125e243e2d886dd0db6243a497ca4f1de2292c0e58a52864f08fc1938a66847f00cc205933b010201f4021805b027a14841de85b1234e001c19683230a4e172c77882690902121427287630ade08fc90f8bc0864f295c2d18327198629bc52b85b1077a001c36e86db0a4214642938699096e136c25084c71456243e2f68598864f295c003912514761b045298a73098e43ba178c6dd0dae186a003c2f1125e236c2ea85d908aa0f4c7d38007064e148419183290a4e1d6407e82e909b62aac48783e314e5243e1f18a4314a6292c263815d059e243a555ca5b170207445e5492f800e0c9c4f747638a561464500865f08a511362958519089a0b1422547598a32149c55742f185e2001c1938a6307c6302a1efc7630eb10bc6193800707ea0f8452d423ba83e21aa003c3270066001c9d184550476278c605423b800e115401993a31c02017417883d704762fd2178c327000e115401993a3034e16dc0d0852b0a32087c22982f107b230c454c842d10c90bc64f18bf4800f380402c832707a6001c178892f13160f7c2d891a715560f545628461184d2aae55e846117f9262e6bd90fa87bf0f7c721492f800e0c9c49785b10b7a0f7c605492f864e0bc45518c0f000e301c01983d30a5614640d2821f08a243ec1ef8c0b234e190c60942f1864e38040038323065a016402e825f0db218f41788c071582117c60942f186460cb412f86d90c7a0bc4562863988b62b42178c6d90c7a118422e8c26800f0f4c003808084772df40e78ba0800f0c8c700805900b6017419386dd065a1b6c194800715822e045868639181616c4558859904be2e942ea823b05e2306416989668c733804193805d1702074c31c400787c2001a31cc327125d001e700805900b60174021832715562ac45c48b110c7208e45e985d1027a0b340d887832316001a31ccb1117120c8c29086dd0db20ca42938ab50c72176c1788c3909ca2f4c26782cf13152ad6564846118692ac6700805d00b20f4c196831b064616c48d38269090a4b9c1424aab9c020c8c02c852100b60174193832d0a4e097c7238e570baa174c272823f176e118455a423f86460ca4178823f13b72c5c2308aaa847f08fc55881cb157108fe77b8b79172a2e4426782d1047e276a77bc46103962f6a72bcbad1712072c5e94e4786460cb4700805900ba097c36e86db0b3216c40cf8bad20a64d42721cbf507aa307a700c3d3282136065448fa69a930fbc1ee8c0a864f0f4c6a49413064d08ae69b822b023935ee29585190b9e0e8c2284d4987ea34dc6a48bf50b7a34ac6b8cb8903a22f4a506ca0117410c9e6a48a5711b6177453583d31a6e298c3238a5f11b61774535811d0b7a34dc531832d06360c9c1c48a0d046535261f58d3707da298c1e994129a7b0f9460f4d378b623022697c653174934ae36e86db2879345e36c863699ab30e435f8c3c9397194c3238bb6921b1b7436b86530c9e297c4868a668457236c5d685dd186a335454c822b1395335646d85dd186a2eb4196831b012208cc193864b183d330e53986c314ed302636e86db274d2f9e12a863c97cb28345354be38c82002a4efc62913bd2cde3208a0117ad2cce3208bda94cb10b41cf4a018dba1b5c5004a558dba287636c8a36941b1b7436b864114ce2806110936a93f30b4c58449ef93de295c1f18bec93df0f5c1f68a5a925f0f845e54903a65a240c4cc818b125d0f9e1bd8b3287bf27bc1ef83e717d927be60383d917e1278e1f083eb17d9275e1bd8b369397191461849c59796015c5bc4915970a015c60349098802218a46dc6dd0db616f42cc48c38c92304a45fcfa708f6312a444c34f28c921fe02e941090f316e4a3147f988ee181408b47958c12181c4674181869a06023c0c4a10b4a19ea3bdcc7b03c20754721474b8c562ce2385c3450c0e045a378c6d91811172e9a585ca8ce30d542a592c0800f132400345898b5251fa014c0290b4e066a280d1b509921624280867b0ff21f3a294c05b0062244226bc4d724d5134e1e9849d8332172a22cc15f02b231b222bd22503a2071465141ad883a114200ec1990baa47b436181ad003a33640cc84090b95111609e8080803b1b0c22b8e1f029a011c24e8d3d003a01cc36184571c3e))) (q (q (ReplayFast.packedGroup 6 0x15f4197812108aa0e8c2338d7b18962e3c4c5804106360ca420993e5240208ec92b4677a20a1152197c12108ce35ec62584550b7a1b74295832f0a4214649e591048c472edc0e68b9089c7048446d864d09c619443218bad0ba62eda271c06f08ce048446d898b0c86188c20985dd09c5188e2e985d9141916de0378f2a89c719343218c34889b116c61a42f188b62eda11bc6411825048609082f11a6e16dc5d2823708ce113432884e3181d16de17881211a6e08dc233844d0dba1b643118c0f0c861e9a178c23702420bc460587ad0c9a303a178c2f10b6e19dc3d686dd143a30fa3d6c23708ce113427146778c8e08da2dbc2f1046e119c22686dd065a1b6c1918c3117ea0b142db8623153234ac2cc8bad08522e242ee8c3504c208f444742f1846e119c22686dd0db6146429382f10cee2fd461a84270bba16642dd8c37096e128423385210a322cec2be8573145919de32682368b93193453142f18c8608de09082370cee0bc43d685c918151eb62d88d3714b6102c8d385c718250bc633b812105e2302c090890f222e1e165e585d903a22e02178c6771a6e2fd41788bd303a22e2469b89d3049a2b240228d2b0b7630dc5e98021000e057c8a18b0285e334dc33b8a55186a08dc1788645175919de33b82370f0a1eb40908c13179607940e987d68f5b1eb452a8a6a8f5b001c48447858cee08dc09087850f5a304a3ebcba5125e2e023d6c2f10242193c5d2892f03aa2e023c2c67714aa07a45ed4677846e190417845c78066189c003832d064621fc8728b81158209a4120896885e304841788bed181e28045d286771816230c3c28a5b246e07ec1628a91004e19dc6058a01174a001c27184250b8e1eac3ab9349158244540e78b808f0b19dc6058a01174a1b7436c864918261e140e68b808cef28045d285b70dba1b6c33b8a5b039a2e042ec85988f4f2ec46094677974a2cd45c081cb17950bc669b82f1186216dc5008d2b175a2e240e685c98a02298a178c2f114020c9c280c40128250bc61788d2b0b6e466c200850085e3001c1788b7503aa24243b142f1800e073c0f38909149508de36e86d7089a19dc0908c071a6e307c3d38bcf0242301c69b8c1f03ca07a40e98ba914be484c5c241218242113411b82f10b92307a3d3c641184d172636e86d90b922ea43118c230c82309c4468b8503a62f3a2e4c1e5179d0bc6090844d0b620bc42d882370f5a048422683bd000e1b7436d8c230596309c2cc85d50bb230ac5c289150b922a545ef93a5043e2ea40e68a5f0fae118456245c98b4617243d3913b23510b2e36e85d31a2d08de36e86d905962ec41658121089a138c11b8c31129e19445d6494f8db22f9c51042378596253c4978121089a138c1de864d171a075453389db046d253e090844d09c60b2c196831b0db228a44a78091046628ac01990a3034928ae326850094531b7419683230db218dc31e85df04bd253e09083bd222a28a401c8a2b16ea079c4a78a4a945700e409083bd03aa073c4a78a4e94532a1c0e78a829443117456447d780b200cc28c915720de4faa165c45b02421eb422684e3187e1f5c61a82cb0ca22eda165c5b109c630fc21385a3000e236455080270b921e9c3d5913b0eae0b2c535845d15a2359c506cb9103a22f6a165c5b111b22a8429585210a32149c91d81fb05964d2456742cb80664e8c003831b0652359c02c8b9127d6174402b91a90596315496a8b168faf116c090844d09c6193461f47ad8242113436e86d70fae2fd42d887ad0fae2fd40908bf10dba1b643218bb117f9188e36e86d70b6e088431149db8066253e02c8ada8faf04845f8845b08ba2ff455e911516fa073c8d18ba08f5b186c5fc4677a77e308a2e4c02714c9138e36e86d7277d08fe22d8c3e846f11745664121847e0ef40038121082208dc5fa8a630096138c892933715da19dc0ab84a302ce1ce45e98c3903a23b445c444e3847e08dc5fa812114c6001c61b84a116061e9c3d6913b21da0b841718c3916223b446b84237846e08fc09084e28a03299c0f38bb289c73cac5298a0103aa0c9c5bc8641125e2f6a11bc5c3047e0ef40908411000e14ac28c81e903a607947958a5714961d8c50082370b76449446c93371476114c51a84a3085a28a211bca5714de12845578a3f1da21b32090c23f000e00cc09091251d560a6c11b850109c62b940e981e515ba2b84500921315e2190457a4501800e08fc0198121224a3aac14d8237178e28340e981e516fa2e84909864117f9138e003823f0066048489285bb1d560a6c11b93370f4a128c3d3913b09c6140435f8be88a030ef436e86db0a421b6429384db17c2131c8d48a31138a45143148bda89c7001c11f8033024244942dd8eab053608dc2e187a50f4e44ec3eb84a3034a14ac28c81e502b2038c598856f09c62f04500821f08a6120a271c1d315621afc5cc423797ea2bb45e984a319aa038e0ac84c701c61ce2090c23f000e0c6c28c83290a4e12dc0908bf5186e12845e982371622138c1608aed054a2262271c05b02c24faa11bcbd3094216941de831b0a420c8c293811309922abc0a784dd0ba217242808b89186a0bfc909838b144104860908bdd03a607945c98bbd1402484c621864118a10486090823709c6001c2e18527077a148408984dd0db60c8c36c832905ce) (ReplayFast.packedGroup 6 0xd1c0be45c586da171250ec56116591d2e1b5874a942b03540bc40db8686036a506c72514f906be0d78ed51dce078c64f41af835e33440ec8f72835f06bc0eb8cc092d341b44b481d703b6070c79c496992d2071499e46e38dc6020a500c16d06860dac8ae49db96521c9497949cd8c122cf24e5c00716b212845b7490f865a243a4e2c1d90386076c657498b9d723b2c0e68c9492d33c8c0e48f70929f0d24865491586d22ce2487c007045d243613f81a492131c9492048db9d1a13246f548c386e2230a45ec4771179230e38f92ce911b1c5c53042e1a82a1f8211fc2e1047d2226964835b178921fe345872515cd20463488b6684ef065c13b8eca8fd70244219c46d08651ed614687b48faf0d6c0c447d186924aa2218cb6b0c0a205c3e084308f6b1a2c1aa82c08f5b0d048408b068f530a341b682e68f4f491c4e6478586ea480a3b1c4730ae91d662b484da8e731a5c36846778ad2137231cc54d0afd188e1f183f507da3f8a2fac3d707c2337a2c4c02d0b1117261f58cea8b8f110c11380b08b83116c75745a190222b4a226c2750fa10fe633780d51e110e8e048912113c1054696e944a81c305dc0a880e0873716343d44389868a181c29b86e6865f0cbc6f484cb1d290cbe26484c71bdd0c9e1938d930942365a193c4a509463a22170c1db047e077c7b7423f9f8a075c7cb422b881216bc8d3412184e649da071c54b1111030e0208007153e4cd2003c1210456030c5e780070932312c6bd8ba901c6079460f40e3818608ac09080070932312c6bd8ba9179e236c2ec81cb1709001e061822b179e048446d85c108aa0a6c003852106460ca4293823f183e34dc2ea85d9180e30ac26d82e9122a2abc39c80e3161e057c5748a3914bd08fe061822b179e048446d8007047e4494574815905c2309c2ee85df0bb6301c48a873918550b8611580c3179e0b840f28ba885c308ac06181210b9e1904611423f818608ac5e7812111b6115414d8007185216741708c270c82079411f8c2285c317742ef85db180e24541d18c2a81870b840908455018610fc3488c4a85c30cbc170832702421154061811d0b7a1b7419686db06361a446258441046607a40e98a4b228a2f92197c12108aa1464293832e85c3048422a85190a4e0b84197c4071b020202170c3270242236c2de82e1065e34dc6958388865f296c3c28c0a85c30c9c09080c3224a236c003832f1f4e312c202844115da298c54c815900960fe45c485e318720b843de875107350fe60e88a62865f048422a869101850c9e09080c3224a236c0038ae5065e294c193815717a634dc2ea85d9080a1e145f089c51f4e126439c432f8242236c2e08041000e101c040941300fa3e9c09e8bcb00b612648da8b08864f048422a80c3064e2f2c1fc86911f4d0c9e061912502422b9452981570b7a001c36e86db00960cbc5f087390932312c0ea843f16f20c9c8a28b32865f048422688da8187048446d80c31f4e101c202832f17a6298c2e38a42865f048408e80c318961104196831b087e08cc1358fa7080a101c46d832f0b421d8a2e3c5e30d99168636685db0b910cbe09088db01863e9c2028c4b087e07a45eb85a10d99030e09088db08aa0a6c00384990186101c20283f9065e294c5e98bdd1796167402583a317c211362f181d516f10cbe09080c3080a101c46d832f0bc611340f481d31495113609088db0bc60e265218a62865f048406184050ced030e090845506360ca416080fd11b6030c040844d065e171c882808103d2048446d85db023a030c196831b0b7a0e245f282328b93190453545c786360ca416080fd01020cbc5eb91050b43176c599444d8242115418d8329058203f406180810932236c2e080071a6e174c2ea844d14a62f2c5eb8bdb17c217d417087b517ba168433087ea889b0ca419185d50bb20ba422685210a4e136c5258a7314b60b3c2638a14889b17642ea878503a2012c5ca815f0e710cbe5e98a631556441211fc5cf175108ae1158121089a236c2ed85e1065e08fc2e789ca847f08fc607444d889a08ac2f48677024116de1fe91fc889b08ac23381210b7a1b7436d8c4b1af611348a289ca89c72e942638bc0889b04842338c4b1af608ac3298b9d03a62dd21d1c6612352454c33d422b845604841d18409065e30c42e78bad0f4e302c2de86dd0db62f4c0e58b89228a11321d1c22b0f4e119c09088db08aa01047d3898b0b8e1d6407e807f00b228a431c422b89c60e8c09088db0b6e08ac2e3cc0b174a174c3258c128b6f138c1d18d2f0242236c2ee89ca89c70e8c19781210b9e303c5338bd71a6e07a461843a3865e119c09088db077a0e8c4c585cf047e174c20943a38dba048436d85bd0746451446d85d9139611321d1c12111b616f41d18a4f121a192c53185d314d50e8e1d186530c96188c09088db0ba607345c443a38242236c2db85d305e10cbe27183a30b92048408e85ff065a0c6c19782330b8e354451445c7824204742ff832d06360cbc11985c71aa218e22e3c7a70b8e304a3d3c12107fa504a2e3c32f0bfe048408e832d063608cc09085c707fa117c6a88ac08b8f504c2e343a38242138c46d84551a6e174c1d184091f4e020407e87588c73117431c432f89c6119c09088db13160cbc2048d370ba60e8e52d845b14d50cbe23385210a32)) (q (ReplayFast.packedGroup 6 0xa191c0350456001c196831b064647d4872823515850b4629083230a4e136c19482e90a3215f416843e78a420c8c28c86c50a4e16bc01a83b9097614a4361895109b60ca416582e9000e0c6c15f87310afa439400182d185a227b44f384ed13d50b461688b7913f22f82168c1c5172a0b4458042f18652081c4e7802d04061b0c19186c505960ba4003831b057e1b7429085190dae1b6429384b7090e27ec50589e906d20bc42ff85ab150a187426d83e7140a27d434f82f917c10f9e3948a0708f21584090827f13b10bc62938519096e001c194831b057e14ac36b83e705e1121e4e5848709422f740e28b92890f2f1c0e28b7c87cf2824302860713fe27042298081154a02ac243805b02c90bc60038bd716d207145c642cb800e0ca418d82bf065a14ac29083230a321b5c29385d92702471454085f1046a0bac2d78529096e114c4ba90e905962fe454e82f10942310a178c9c1128602544ff42cb8596181c30289be8597280c30489c68407081c4e780070636146436b83290a4e080c5298a47093a1b1453982bf14de0a8c16585d9150217c453385af096e295c25085a714110b2e0038a4714a607145254203840e001c101886307da0f8c5ac895116b9080e10185af0be217640ee81c716f1080e0ee82cb10c500b6103802d04050b4e5e782a3185108f65e382a317fd080e4e782030d8a1464293823d0b5e12dc1698bbd13fa293c5d084a107da27ea169c00705a6294c0eb8a46847b1b6c36e91a70dae30242cc85d9047a243c4a392670ffe0b4e00381d903c62d5211ec32d0646469c13086d704061b1400386dd06361b644f7823d0c361874116844305e21e045ed81d716d908f6196832304c2001c18d822f05a627f44e8823d0cc10b4e4de827924cd0b2e5e383ed14a5080e003831b0652080a016c207139e001c18d8329005a080e36282be805b273c103820300b61b1428c8527005a16bc01a83b9122212ea016c32306360e2c361805b0dae1b1416986d90e56149c28c84b7059600b41f384e317ba0dec5a043e787ce2f1a271c4a113f60f5c87b89d7179500b62b78007173a2d445de8b2b174205740168f0d038a0f5c4ef8b748597149c28c84b706460c6c1c589f506460c6c1c589f10a42149c87b84db09d227da101c6d7139e1b14169832306360e2c29085190db2149c36184df0e5615f410184b7110e0b2c4f889f709d227d2165c80d09c60b2a443c5270a42137c194832305d62e74582898117810b2e003832d06360b2c13d8887045e270a271c5270d8a146425b8007065a0c6c27182cb110e08bc13d89bd09d22702443c6dd0dae16ac30d42cb800e1b74196831b0dae0b2c44385ab088608b430e4887865a14ac191851908a609d43af8886840747d448780c1040621ca169c6c512ea00c43618a650d8a0c8c29083290a4e0bac26f880d126e149c29084df06520c8c17589fd06360e2c00382d314ee2c8c57f8b4d24220dec8f38a1285a7149c29084df06520c8c1758b0916f22f8416984cb115129de293852109be0a8c5a08b1b172631641bd82cd0996284a4fec007173a2d441518bbc85e30bc45d2498185a2132c4f54975800e25d45aa8b6f054a2b624bacaf705460a9c57249478b561872101c00704062d445438209176524de2ec91c4857b050c47a4207800e2d945e9820703ba298a103c081040e307c0038b6517a60c6c29083230a320ca459d893702c20af457683830afa0a842b989fd128e35240bb8ebf153230e49c08b8905d20b3c4f64937967614844318207183e001c5b28bd3063614641948d3d17ea15f40b2857323c20afc61b82a31301081e003831b065224dc52a805f186a25d410382bd01f201f24bac05f000e2d945e982a125da2bb2103cb3b0636146436c852712ea05845768383040e2fd425c84a30c52282a4bacbd306460ca45888165006248241738b89059a25d249bcc0b1676001c5b28bd306361464194852714ee058415e8aed07060a841038bf509720f5c25189fa840f2bb40038b65065a0c6c01a80c1040e30c42208a99046a05dc104893694ef302c0038b6517a60c6c29083230652149c58884dd02ca218c264803107ae48245fa82e71712478416682bf186e0a8c4f54a6b80960f8c90f4a5f836a18da4efd19b1749277600381d503c22d32103c5190a4e483a101c0070406081c5b442038406080454e490f800e0cb418d822d16c2243a103c20714fd1ffe535864514cd08f63ff85270a3212dc0038b4d139608f44ee49d18a4e146425b89d113961ffe0e181d914951e0631689de85e30bc45d44661800e2db41018c3e8b4f19842d387810ffe1cf4303873a939f001c5b88be9139e077453b49cf939e2fa40038b71065a14ac18d85190652297c93081c515f60af45cc82a1270201745408aa70326313411a8453196a300a532c05b1221273e003926114ca2fa40038b71139e07145cc49cfa7022a044e74a65985a29941f28c0294cb30b4532803507ba425c60d4a6587de30f252fc00716e22fa40ee81c514ee2e64521c0312411273e6268c2d000e2dc4196852b063614642288aa7046a10ac10489ce947f0c9418b82bc947706642f8420f832e083a51cc01123191ae635c8b86946b247c0c688f08fbf09f43ef4a318d164c62516c335255528ae19a830106fd28a62b5870c9443) (q (ReplayFast.packedGroup 6 0x39bc55180350b7a069c46c8fa721f6153c2288691286d2a1e2e08ea70b8616f43fe8e6f11b2347c01a8d99080e439403e8d5900b645946f747fd8ffa17047538a95080e2a1a54ac5c1152a39442de80411f4e44140d347fd8ffa323254ac5c103b63a9a3fec5c103ce3a9a2e0c7fd1cde170474a8a45191a410454a45c18b822a746ac47fd8b8235642d787fd191a291420491a715412a2e6ac8a451d2a16bc2048a988ffb17045458d590b5e1ff420291a712a22a867578a9f88c23a523fecd591d4211743fe4a8b8b8235645458def00d23a5454ec83d0b5e101454cd1a708c23aba545cd9902ae1704037811302c601fc7288a8b038e397a545cd590bb201ac5898e95107b1174750407f801a01fc270832f107901fe32f8775077a175c1fd91d116263e9c03f91068b83170402c8063191a2a6472f4a538c8a002a2e0cb430b8239445298e5f1516323454cc1d11cfd2a560e68e5e9517010420490e48b832a2c72f8d671cde1704750840503b2323401a90e48b832a2c72f8d671cde17040ec91d7191917061fd91150b823a523fec7fd1d292a2e5458a9180b235ba545c1c719192a1e3298ea0950719047574a7f94fe397c9098eaf1cfe077c7288aa317c529fe0e98e7e8d1b066434644d38d96134c3684a7788f64d12539c35b285504de008800d026d29be019910094cb0d1413d94090dcd296e091921c847f08fc0474a57a3624e6a388c56d0d5e1c5c1bb871085a3001c16845f587c617d217bc2f7275527ee13789fa8dfb001c37e4a53800e47ba527c0072225270e2a389c28f6315443d84a4b83164cca523c36d2205284e2a392648e7716a439d4029854e00a2505c0071ac1117e38e845e941316c49d04a078c222e0a502c40120ed280e0038a4683ff08240ff49ff86e62d4a06bc02b01ad1d262b3874893fb0cfc839468386e61a0a4fdc34521a90a5614a866c93f30d6c350861901562fec8928b4e93ef1c5c92d49f581ee2fea4f8c68906b603dc8958b5b097a2d843eb426786e21c7c13349efa2ea047440849ed8dae4eea4f5c3770661262e4c581c303b2329a4f4c68b0d41279e19c8d6293c715ac38949df99560724675437f868e063c17c837e93b34b8c2bd49d78e3a099a4e8c4350611273e0e48a4a939745f42a39252938f090476b49c38ad215ea3ebc5590fad27061a287f8937f262c65b81c71e4526f66e48ddf0546369a4c0c2f305160b5a4bac15302b60574632443182a6056c0a48c608423205c40d878b0e8e0844186837c87330e642184947866a0d949e992aa9287152493e477b8ef631ec72e81c71c9d24be2638e96922311c4984490f8a8e4b1a45bc47b0af522a613e904e910f22dc6a6487b825639323ffc72324fd1ec6344905e8f2f0cfc0c58b188f2b15b49de473d88f6160239bc14f18dd1cd618982e688cb11b423247318d2a3782384c79510f61814441470788d62192378c5f519b502be009800d015d1ae62a383a5219e149425c466b8da614f439b466583ee515a330c0c70705187e38e822a8a5715a4391857e8a4f15ac39083710e2114663b690590f2d0fce25d8adf096d0af62ac92c915ce138c30f42978eda416496c907d0dc908ae2a692c2843315ac31e40018456174c2d589390a4e174c2fb93410ba617dc31b85d30b5624e42fb861b0456251c1139139044a086438486c50d860fcc20183d31546484c36c871f0e3a1c1c19882850b321ae412a86f1052e19ac9e68519057a145c2a790f300010af636c83d3096e14bc20f8001923247940fd84252092213c08591811a320af42d48b0b0f621cf40cd890b1cea39fc1938000857b364c6f38e7305420af2293c5f70ba618dc3b383770b5614ac29385a70cfe2e1a2d3c6f50a262974388452b8c3618741138a5d0e22144c9774527844a0d3c14345198ba616ac49c800307e6100c2e985ab0bee1d9c31b856d279a2e1a01bc089006e4182271c3591802456c86384878c1e166222fc6b1156510ee0f790a7062608ba1f9c5d323b10f9e03283ca865b17dc2ee8598864719942588696857315a41774229807208a415c9312807700ec5e483bb0b721be2178c3cd0b26108a169c56d0d5e1c3203fcfa708aa01fc3f482d3064601fc64182f121f610dc74683f1106d0bc60af8e7485a701fc87d8437065a14b40039335247901fe87d841f086e10ec7d3845500820bc4169807f003248b46b292431d1a3a443268e8e85a70174169805f1cb2074c74742f1a1f614947d3854f008211541788a45086e3a3402c8d5708be08ac749432d9d1a320c74783f310c50c8e87d841d08aa16f42eb8599184a0f22178ca8900fd0b4e02f8e7485a300f439a4237806a0ed2101cdf905d606e2016c863040600b4168802d04060fd41f083ef2336296c60380c1181e08dc497864f17490b468cd89e28407080c01642cb8ac2203c40c90550f8e1c0432385748407001c165820316a90b2e00381df03a62d3211ec2f30e7d081e92684dc8407077c0e48b78805b273c2908527040e00b410186c50d860b2c16889750a52137c4068323065a218c1ee83d7047a0bc4169432d982e0a8c5e54323800e2d7443183dd07ae023c5ac82f181820c8a168c207005a273c10186c50d860b2c003832906360afc29085190a4e0bc42d7803512a20ee426d84bb0a520f9c19182d121ca) (ReplayFast.packedGroup 6 0x181c1a28473022d06860d0838703b12b7e077937285c30b8456a48a9867222a256ec27f22952b6e394924095b30cec13a880895a31a449b447d18d221f422f9c6b30be52b3e30a86f8959b049c0534ac989963faa529d3d314a517de2399442857b1c5c16992c90bba0d6c38b82d3072617dc15e4ac7825242c4053c0a1014e0062562c30114cb181c5324ac392324c1c00c4ac188de15d2081c559091a1a5408184ba80770d6c2ac803b0fae00fc52883bb0b6a29ca55ec72104552ae63948638956b10742cc4ab3a1b600641d884b895631a543504aaf805a14ba555c72314c12a9e1e483cb0b1a00341db4aa5876e284a03dc03500be01ea550c46d08c52a7e5b593d1101d29e613a833b08da29e254ec62916fd29e631688088e5f15341ab8773006e0e0a1d1c3a514f219bc602872f0bfe0e8c89747c588da1f1254cc66f0dce17fc6024a958a9a15f245bc549116d2a2e2a490de9507189c3d94a818e4215fa53fc347022d29e62a78f091dc6035440c9205242d1a4e1ad85590d2528f602b83d72352468451e4a6f887e4eda529c33728bd290e2b089ae94170d6c56349e3866e50ba49ccd0f1fb607447b249018996131c709483d83ea43ca409c019020e043404f93f2901700f49d147fd86ae061a3f8c1ef04d11eae18e90928f4717b443147579996072c65547558e3a28a2283c7f10fe6415482c85068e9b384c2638e1c8e5b072c0eb8c908b8315348c34589a62e16247ac81c719fd16260f081c91961115e30384568a0311cc37b44a786b627da22bc4730a6e4502216cee919a6071c79e43e9812a38ec56943d588ae3d0477681c719b10e7e0e28f5e85c73f447a081c91dd90b7e1a287ed0c1649b216ccc5f04123432168c60722810a3e1a592e684af11ec8af420186ee278a0ecc11d007a12f20aad0c32875052e2aa86f881af0d94944827d0f4503163919238812f0b7c16c8330809b0314026872c80ff50b49e2402580fe32340128ea7012e39440ed8a7f1cdd025e04b800b004a3a9c55180d6812f0094753809701af39bc0f28e7e812f009475380971cbe075453f8c8c812f00947538097103e2a0a04bc0251d4e01743fe8c8c80ff2a54012c0251cbe01fc72881c51cfd01fe04b8c8d10a601fc6cc814b1b46138203fc901012e32344298e9501ae01fc74584a3004a397c2e891cb1bde39fc02d80d5247628241a88eb305821694147828d237243ba0a5ce7f004a397c04b8c8d10a63a542e880d700fe3a2c8928eb309422abc57e8dee81af025c646807f1d160f4c1eb8f071d29025e73f883d004b025c0aa8025191a01fc745814b1b3200ac2ec80d71ace356402281d90e9e43b473f81dd1ca2445c1e983ff1d2a128c17184611bde475475741d980fe3a2c1f6807281af39bc0128c8d03c639fa04bc0251cfe323454c814b1b3201fc7458025191a3a841f48e7f03ba39440aa802b1ace197c6ac8d1f008a021c21480730e9a1d5406b809682ab0094646814b1b32055473f402580fe3a2c0a58d99005617645a18a0b1ca2076468f82571ab2021c1688ea10852080473792131d5e009404c820900162a042018a9e804b1d5c3d58643004a002c1e98a808403356468f8ea100fe3a2c214820126921d5c3d583e500490b4603f8e8b08164764005842d041201fc74589390b5a39fc75982a1094e162212bc05d0bb2359c88a8e6f1d5e095c750840b23b2294a12bc45b07a9076603f8e8b1686282c72885a900ba442c2ec91c506e60b240a58d99005e0e7c0ec8d67222a095c53c9097241201e474a83d3024637bc02a82d0873f102c55241d99ab2017475081d9073e0f568ca8e94873f37bc026807f1d162d0c5058e510b5217648e282c9029636641de83d505a30cbc40541d9805e2d0c5058e510bb2471402e8e7f24563a540eb8e6f08c2484c757414b83b2130c0a58c8d101a2bf4197414b8a023a8403f8e8b00420fa41688def008e170472891251cfe3acc0a585a500e61d34862839f084e10a400582c51a3d17060ee8e7e85a339fc2ec82d1188d14060ec85d90b82323440983ff0a01204e2e08c8d03b2130c40985d90a030cbc2808c468b830764261840b101a14a419741d983b2323473f85c11d2a0b444e949018d8a3ad22e0c1d9191a39fc2ec83bd0b82311c6f7814b02d2138448045c183b23234280ce7f05a32d0c5a281dd03c63944737803d188a4e8c12582b120e907665a18a0b1ca239fc521840b08063a8474a845d1ab2359c0eb8e6e80ff0764753807f191a2a4454541d980fe323453784071d42194c73781d91cbe484c2e041d983b2072472841d994de01fc64684071d421934329800b0b9e39ba03fc5010ffa3a9c0ec8e511cfe2d0c01f807f1bde293c41e407f8a021ff475381d91ca239fc0af806f1686044c0b481d11cbe0b4403f8a9983c639ba41ec1d11cbd07663fe8ea703b2254474a41d98ffa3a9c0ec81c71cde397c6b385d91ab22c4c41e4a6f9cfe140401f81e903be074c6468e511cbe29bc2de8fa701fa069a2e0c6471d5d14062808c8d0b822a5675387fd83d239fa280c5011ca2170475387fd1cde072472f92131d5e191c3208ea10182002a543c03507fa4dfa280c5c11d4e2a1c1f083ef1d2a14047504a87950e3a5428083fd15292a1e3fe8e6f1546002c2e08ea7150e19347504a958ffa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x136c03491988f0b453400c90e102e6025c3c246a1984a1f949c186a10aa2121c37c86b322091a161b28361131d14662aa868488df040c090846f28ba2df444a884d14ae22d41c287e10eda515406a93751166225406a88b50abe0cfc3d887f9117111fea2e838487f34da41fc937488df040c090856f28ba2df44588895109a11bc2af85750fc21db49cd88b528aa035482c833f0d4222e44fe86e50a3219bc2a784bd08fe43ec0474b7d88e6040c090885d108651742af85750fc21f9c3b68747208e2c8411e80d5105a1f4c42f46a1891a15441ac86890f6244ac350924896f314e4299892a96eb137c26d81291e1d26862b089a096d34e4c0b34b59821603746cd4acf959e235a5a1c03523792b3e42b889f26362382554c33b067221523eec1710fb927b601a803f02c5204e189822c8d0f0d643438ace8df30d642f686c5090e1be230dc9ed0146006206ec0dd10a220ec06c889882070d5c08188130c36154c08080f70312027c335879493d71b640f789ea90730d5c00c865b01e6062230dc8130206186ca27812b10f62d640d989d28c37204c554881302061abc2b686d906ae05bc5b280e516b220e4092865b20922c6c8a6866b168602fc1bb911b0c662da412a861b211d224e17f82f911252dc634b86cc9027040c409941c96df103c20985ef07752da62c685910b1e0a6489948138f2a1abc2b6848d09b601a42a9934f02020d5c5b080ef10252d861ab838296a32d444ca4b598d5e15b45aa84df092a2d6244bce7727d2023a41cc129024a2dba081c86f20922d844308b69020615840908689215a0e1c29a889710720cd4314830116fd2dbe32d90b096db50941c34b6990c24124a128121070d2d865b0886e96cf513c8cd887a96cb218c279886696c34124090886110da158419d87f910c92d7645a88b9160e22525acc65b0ff92c5e58b8b2496ab14546ff4b17a52242b2589c6170c2216624f6c9ed00312c4629b853311a92b9e9438b1294570d945154a89a746115420842c18d7e0b02539c007245129862f685ef0b31287e70f814d19b1286e24984de93e7115475584b693db45348f4478da336481c853423d866a08f2335c1291621196e04f8ae689370a4c4f642ad86ae145424a87fd07060294086424580be4ed2121ca1f14362c1c4f9423b89ea26b20fec4f5132907ae33c868b141a4ab41109430824315bc156884f04ce21bca23856f055a213c1a58ef910b60dac0f5886d0e4a298492088652326217c23b81ab02423d042ff82f5141a21720f5c86f0ade0ab4427823b10863be442d8a1d104a1fd441090590eda18ac36f83471dc627845b5866f0bfe21940fe8867162e359480f886f10b628744108843104a1e34315836b0ade08eca23945d273e217c13981ab048a090c05b81eb20b23b8c1a3876d02da13cc24d84a510c619ac0be8ac3082f105c04890f283fb15bc156884f108651742469369233a218c06a847902fa02440fe826b0bd6196a217c48d0a9e2a22156c2ad14e63be4a0042ad94e63be458d8357030a218443382ad10da4bec85880e7013e2b0c2798862855b2aa442e83352092219423b8357030a219ca128a7303de05bc3028675160e205440b878f0f822d5436c83770f660cc43138289101210641bd842f09460ab25aac80f20aa2d4e9c6886e96a313cc4c84b4582d2017c2704b11824a0062539cb1114e62bcca0e4a7390b62174824886514e6099c4378b41168a21b2588ca7316222d445398a5904ce2d0458b4b4d824a039c0b24b1790ce216c42e886f162e21b2554d2a716a129cea008b1b16a20d5ca008185209229cc2b68aa910c2219c432885b10ba21b413a847715b2419431386a310bd2aa658d8b4c94e7500458d8357030a4124a23886110ce2194437885b10ba0cd413a847715524ac42ff886d259229cc97d90b109e61afc073809f10c6039400c4b5181ea3594970809f003204a40b24b4da5f642c4073809f003204a415ec6af057a13825a2c34127f628725a1c09f21e6145c3fe424584e61584596862b04892d063929282967b0054006810c856b156415a41d98bda076259dc47b074a103a59cd15b14b91c3e52e870e95cf029400c46ad8ab203d43459433252a1f5a15acb3906ee0d6c0b786d717e61c5c3568ae7259219fc343839b170e2fac88782b5053250b43eb46ad86b61c5c57386bb072619fc3564b398e2e456c2718c010d5b2e1c356870e8d4f1a9c5c34adf89222b7a334c66923f12cde29a8386890f18542434b338bc61af2597c34925cd2cae2c890e2955f15242bb847b155d2c9e02d813a8b9700d40b544d38d96134c2e586d0964717fc89a4b1b86ae4fba58cd17910012c5e50e8b15a1362c1a3e5c5370aea1f2c3f64b1388aa114a10ec215043a0cc2588c0f3014a06023fdc53d279d19ee2b38b7e8b1719ec3fd858a961f1b6c8844b0d8a9211ec9464b0b829a37c2317c40d0bc22f0a2e6c62f0df6173423142d585160b5222bc34508ad2c261a087f895332a643724b058e3e4962580c0d516b52bfe0cb82f51dd92bee2e29445148d2bde1808af586ca294a3c4c6070f112bc633a8aee95db0d9413a904d16592ba61b2929e95cb29846fd86a095c30cdc90642cb8a0e0b2c32b4a7f84ea0d8c37b43c7868e29fca17864524f10e1e239862924f107661e38410822f) (ReplayFast.packedGroup 6 0x12161a887170d1629f48ad860f09092e260fa8ad28c2f185c0864b7d89de169a08ac11510bd2dde27788688b8b17145238a3900ce45849b64909869e24225acc4ef16af00f4434420f84f2083a59cd32f22d24bea3b8c539070d1c46392925e807b00f4432460984f24f6a1b3c60904f60cdc841830d0ee100f601e882c80ff09e40cb8ed4807b01fc01e8267280100f6239807f009e00f42b7871109062ce203fc04f0a6a00f41b3886f2802507c42c836f08ee182413c807f10da0d1482e407fa7b219e403f436788ee21bc02785350ac215d43f387470fc2416442c836716ae21841b2946096af4f6496f4b398c421c2474d4ad386e6451a2d0c5a110d90256421809510b12b1e19b891e94e7065c6d4403d807a099c53941f98c5a07e2539c86514e6216a53bc7dd003129ce4378561009e216423b89cc947f02440c0477195a602543b84a2ba182036a1e1c53507851fb64dc87ed12c9268e48384f91345274e5798932922b0c749a6489789ea26ba423cba7108d1f2e42b80951109161e31489728383161c0e0413992ea04e23c0c35716ed11be19f846e856f0adc539473f8e2e2ce208bc55f022d1be60928ac68c2b0e9453b460b832228aa2d3c04f10d101ee1fe807a8a1b01643fb43238b720c8a242c7170b4d07fe36981fe84230cdc108437f86c20dfa120c2fb0481115e13e8b56807b013c01e44218e2e0b4a1e1c7cb0fda182c286924a84ab0d8c136838084830ce439f41f984de115a0d4cc250d1e1662090c42103f100f62b78483050650049a884731cd100e60d4803d00721f5a03fc07f2161013e0278ef90241072e3148914825b00cc0188a3f261904865ca804f069604b49208121017e18f442d8d5b1d6209048c98e60825b2e64090804f025a2e5405f856f173a072c2178b8908e6121437c889714122df20e5d39f232504b60e5812d009e048413389d30c7a1e044fe83c30c29072e096804f0696099c920863d232604840e589fd078641245ac8c25162609524e9c9d3232647ac35b8067275d2e365c6808e846b14d411a412d809e04841338b99091a1e045c989d323261adc2c391eb09b62e8405f812d0a260e945a2841097270484027826717321e0431e83c30c2a2e721e1c3c30bda2e4a3c0c63d0ade020423984851d3a32143c083e307ea0fb47468e9912a23a125d0c04f04ce04845ce4b998242013c133872516222e625cecb9d173311cc5cc4b9da84a4f64a064b9990b61d2c4374b9584ce013a5c9c6b30bcd079e0f381cd1ebd2e469d183d4971b514c79481c91f2d2e269ba80fb01d62b0c009861a970b144c8cf4b838a2a144c26e4b8183a63ca2351c56d0d452dde8ac865a96cb07c48794b45806a00c425c4ad980b6017c940425584aa3ab252bc16b14a2104251dc40d073e104a3f1c08f0fc633340e38f368fc7077485d44c189821f8c51d81c5195212846594a3b9942128464b47e383ba074476384a11d75130677587e3038e13023f1cf3f09423cca3dec6b314751e5699887858f0a074c91047859c9e071472e477f89463eca1cfc03528910b8e171839f03a6077c7644769811e1da40ef876b838a3d5a3b4cfc503923cda30ad369140e4b2a22cc4590c2a33621cfc39f1e311ce681c84da827304e4631815918fd1cc636685910b2a17c2381c1ef265201f401991de8df339dc64281d11cb51bb680084e08d4344d426d46639cee057c642461782e21dfa30ac1571b991846331873887570eac20842ad8a2a2d5493884da842b12341564119800e0d2c10a81188b0f274c2ec8c4723d507063b586c30bb20704270446f851603649e4430987ea0fac66e4239891a1dda11ac4770e9505ee1a3880882071544398404f809e2182078c40d006a104a027c0f1020611bc612812103de05ec02781cb04722b441a88233046a028ca0e8d651585013e078810302f611bc61281210396013c11cc6110c2e29842f986ce809f04841e98c25169207bc11c84c31d5a08d412a91a304a6093c6ad90331cc2013c30d83c51d2e17442c387bd0ed230340d842559d62281c53086411d5108d61a8907e82f7295c081c17b020611bc090856f0e5630944f4868b0d42120c239941d203e08d430786ed0c2a17cc36686f916c908d62b7872b0d165174a1982350d32268443742358a26145474f86cd09b64744742819f8942219a0bdc6d901e211bc1bb90330ada040c61287b30d5e1c5c5c392f70d1e0484012856f033e30543668b7502f612142d785ab045b14545bb419f833e048401281ef06a205ec30b823520a202a412a861b0fca313c869417b8abe067ca2e856f090611cc2ba87e10fce1db482c874702f617fc9e7886c82f707bc1a8823520a20244135824f02f60c2472d812f859e212a096c12f025a186a0e5c56f08e61c0a078cad908de04842b780f1045a27a43958e81050a4e7c8c98e7103963982116cad908de20b427c886315a25072078cad908de1abc0788d65017e08b40948b44845b0d4430d819d015203e451f8285045903c623786af0ada1b6456c8351283a123434887950fca46743f180f10f092dfe8c780b496fb39dc74c81d31cb52b6656c939f024215bc24184731cee0a148c98e690396396a56cd41d08de1a84239885b10ca21b43168ad894af04844fec56f090611cc75148b18bc2175420947e5891a)) (q (ReplayFast.packedGroup 6 0x13bc4d4892d0746267a332c4ef136114d606d842f15a2158429a891f12c613d44af86910a9e4da4246829712b61f8456045358ac2036c29a8bed01aa11cc21785750e161f84498876d286914d621789d307d3045c49840db87d219f406d866517e62d6447e88f911e2241c29a847704f6278a332c3e90cfa036c5ac88fd11f2238c1b388f081b743f433f80db11f223c4570890681b719fc87e80db15e607f43328965181e257a332cae1112d036e5bb855f0aaa4e2433f90fd01b6090433284730aea13e429c892684832de41c240db8fce1d1c06d895712b2090448f40db8fce1d1c3f0876d1802249406d853914293006342946097ff430c8e285e309c1171614683490b8914662c6858f0a3129a6822863694571ccc9f846f1945623c2311c28d15a617d600382be8b931bc431185f50b91273638b8a7c926b41a48f848fb8776103a477d1b30d05079e66381e71e623e8a3fcd17304c6097c85290a30bba35aa39ac1f523d11af6081885b07d21af439a941e8d7b50045ac8935283e21b48248a688b2316442c686bc87d3216c08183e90ff24d1c4e687350de623bc482890711c608d43a588fd08ce11e41d188fa939b4f6437948ef8a6e14e447747f989de040a226c38912bd0fa6081885b07d213bc47c87350aba238c21789050de60ce42268a7f0ff21e74276846711fa416454c88fa87d3216c08183e90e6a23e460288e28e6b2bcc37943e987d227a45ac43e98206216c1f484ef11f223c45ff890487d3040c42d83e9139a157427788e3120e1cd447c49cd82062bcc47fc4ef0de7139c47f43e986aa216c5f990fd0d161c5c5ac86f30bfe23f447c88f107d2238a06dc99501b62492081c8690206216c600804f04ce11dca238859139a21ba600c1031802216a32ec65d07113006432867f17df013c43681f910b12c6606a8bec95a300f448389a309ea2b444d74a6990b242fc04887ec831b24140c689309457045c48249d3822e0e1451589ac8fdb07b41378b1907111c3647886c989ea257a217c5370a7224c2081c86910b62184217810284db1fb44d34103820611cc13a856f009e0a0c24186210e123e62081c473007a09d42b7868b02061c34a12855f0d92213c13a83630e9609b449946c9807a1a2c386863d0ade1ab4141848308e618b47cd442f94d21b2421789d31622169c5f749d384ea0d8c1aa868b13d243f40a5855f0bfe301c4d7896508e63002364c9d3182e157c36484730e9629fc19d89b88d9314e45888af30d91305e4fb941c97df10d412a844d12c5274e1aa868b21fa052c2ff8c0717de30144e94bef935e13d44834a69a8023554a0749f78ada1abc568848d0fca136c87b91048e1b1c5c53446c997de24c2336c92b135e290c39a44858d161c5c2c2848514fa456c289831d0c1e19b452e86c90ba61c324f8c7a30d990a463488c5705224d3c55f835322ea204402089f7270627c41cd8c45289928561a18a1517d924d633f8b588f530634490420384061ea2318c27b126911ae8a78631083211ac410882526561d0c60b4b2392d2410c6674a7194e227840488b22983311e438548b191621af2475c4e711d5305e2628462982b2eac113912e93431a7c23b89a098270cec4044c0f8a660e1a606c539236109b60c7943884170cdc136820a980b0ce40c78c04980f0d8c13a8aca83e307c48f44c058a722ff2601c28326a239c25fec55f17f9300619b85330ded2ffe1c4907104a92ff62398a7e97eb1aac8354bf18d224f9493d86d10d960a449cb4aed866e2bb25f7c537086a11325f6c69126c12ace6dd82a1054a3b549898fa4922b4fdc85743758a9e2aca188c3750d620a7e09193a8853b07b430386d3053e0a740ff8914853f1b4c188829f17d34dbc1064ab5889e441c1d78ab497cb2f946508f1503aa3b1a5f3c011001a04ea5f2cbe5039207846594be59eba071c6814be397c62f940ef81c51eb12f9678881d31d852f8e7e68ee703923cea5eecbdd17c6074c0f48cb097c73d640e88cfe974f2e9c5f181dd03be33fa5f1ccd103c23f325d3cee71e2207a464f430997c60c245d34be387ca0fbc1f88cde97bf32240ab8d9497bb3f3466881d51e752f6e6c3814d18c52f5e67a83e119d12f4e01f83b6826701a40994bc79a16314c34b4a0d9aa61184709473586722bb209bc13722fd0a4e033816881d70c5439a40d3852603ac0694679869e19e248ac26f1ec11c3e13c8bc68d2b12341f946798d16283448a86788cff155438846658d2a4da20fbc1f72151184e0b4911d0d9901ce1e9807287270ddc38b86bb0c260e4c18a867f170e19942cc467f8e2e19fc89146138b2618d438745198c2614625e7c1ed04aa1e7c9c5403986b615649668038978f065c76b4bc58daa122c92e93dc97830d9489e4bbd8c5609d47d5473f85fe1eb2377cd29208605aa07cc0e901f20062336c5150c1e121c377873f0cd92ae62b48ab8976f152c3939250833b067400c47c5883218a43e2443388661f0440b89e09767099c43444bb8a8e12ea14bc347052d2ec618b81f517dd23a617988e8975b09ec4174ba984fa4c0a5d3cfef07da33d224dc1ef06e6126a378c6230de11c8639090cc97431c749874b9d8d5e1d5232dc65b0ee52a7e19d8a9e97330244107c607071245e41074b95a85a4e140994b93869249024cbc03d132d) (ReplayFast.packedGroup 6 0x7b40ff93d910da0e2440b878b085e0cf4303819704f2083418789fb02961bbc40a878f06aa4ffc154885f01a60abc155885a855f24648338018855721b41c488170f1610bc19e8607032e09e4106830d055e02442b7847306d21cd405b874910dd0aa617a82ab1dce0aa43378b010c410d5613c886d10c615cc1aa41ff90b207fc433434581221fb442d41ff886a07fc0f68345085d0da6241842a868b230c1a6886d288e21bc33a8b070c0e203c40a90550f1e2cb442d838b01aa28fc10741ff829607b421a81fe855f083c43641ff8a6621b4421885d068a19d4303838902da037c40a881909ce1e3c3a2886902fa099c4378bef10b60dbc1c5831514da217c1b4828b252607fc157438b86de0d141c5826b032e4c445f4443593b607b2031c06311f110be0a5885c883f0d8c4b8433786c2516a192c11711c107b60f68858853b110425c41ed90c20c940a5833710ba09ec217828310b60d8c0f6841f10da14dc1c486070fda205c95080910f160a74868938b175e0a8c98a8bb8885f107c436853704f60c942399309041621bc3138377085e06148688317050e1d7a217c86709ce1ecc434442b832e023a20fc325029600e442e828704ed0f0e4c2873f135d0e3e58a938c870318b42c34325864a21821aac5eb0cb90c96421832506a90d9e2d0886486ab063c1b3432590b2210c0c78539064a0d94421818f06aa21ba069c12301a50d9e29c855f0e0e4c8ca0d4355822e3014436839310b50d4e093816685a305cc16843438d620a7a192c27b086a0e02185c97909da25fa13bc2ff04ed032e087817101950a7e9fc8373053e0062170d13521b10b7e43b811711710b462a7852f083e0dd2165c7cb11a10a4671984c9201d0a2607d83b10979046e17a811a83530cd40d4426f84f62742136c76d0bed072e55b904b047906a61798bc0832b09d4318414b82960654a00826d15e609bc0d48179020506a66aa92e1270a50b407a81cb03521eba137c26d029615cc6aa92fd032a15bc395862109061c2481a426d832a503c0a5425590ae063c45d4195832a1af41b7814b06922164a0f816f10fe4d1c8a5838f10da21bc13583450c0e0e24407881720aa1e2c12a8869156e217c2e2828d0d7e17d49a942558712205c3c58607283e00f485f809110020c34565420b868a0b420cad347288e21640ca8389101e4154105885b165a21ba105c19510b20e2440790550c0e4d1c1a4836f013a082c43792d110bd082e146916f23661a0c6178622832b19e4436414b878e0954298814b0b0a082a0a5c2550a6614e4298814b0206157442d83c7032a082ea068d55085d0656388826d04de03d43eb8a31052202440ca820b132909be4928aed126509b648f829112bd09560a5810310b609b4165825509ce09bc0a5810309da0954165885b04da07b42ae83c701fa1a448ba9437032a4d5c1448363066e1bdc5e7820b08ce17fc048842b220e4a7c4d242899336264416f8b5b132509be4d6899506c64a7a12ac2550296040c42d826d051209bc1e342898296040c27383c725fa0b2c136855d10b64d5c170917527062aec0ca85ff05122f3c4ce8a0112490b863368994859709b40a5810310b60f1c33c934704df27bc27389af135a113413786070c560dac1a282ca84db052c08183c713de139c4af42558d160d5438b90fd0b0a2734368851323761c4c18e9431270e3112105c2550f3e082a0a5c3c713de052c0c0c86902f3139c433414b878e052c07a81cb25fa060442c8379162206a40bc847318021e743d090590f8e15d42b0826c83030f1c0a592fd162203d443088c303023554048885905c21d8c2b0857113720f0c4d342e18fc241641c4886c839703d41a9816f051a0dcc47792a882f3359407a83530616155c9b68189050e0c7419280a1014e19ac99481668297052c0bc892712c905e60a5895f16f205e41e3851912ae139c279896112a6257423b81ca82972de40bc814b12561ed4492833704f6139c2798635125a254c499892908ee50ba0a5cb7902f20f1c1a186350a32052c34282e106ce26cc1e385190d0a0d0c13d850086cf254c1b38ae1134d0b862798a4304f611e437b414b82f20b8433f814b28510b860bc86350f6a4c8417089928f6b4e3c0bc414b8cfe052c5a8451986aa1b5c38687b48297309434583550a32052c30685f312b729843664953984a1a2c1aa8519029618342cc85f313e1249e0bc863586ee1c5c34585850726273428991670e2505e64a9892712be258c48f83850fc20d1c3b69059238205e20d4cc250d5e1ecc31a8633170e06a49bb86cc924f045c43649058d3e42d247cd0c3037e1764209470d851a45bc33e80f88d9301849b8467d82e62e22332c1bf04c51646143935e8a6b1b342c883ba878f20b406dc4ef0b4e036a11dcb591209036e06d823b16ae15745ac88fd120a27044784241883a298211dc0db0de20904579823b022e1c3211dc24101b62bcc11d424181b61bc4120855f0cfa036c332424191f2090456889f7022e1b22120c8f901b610bc29a8241124a2ba448f42418ac223e406d842f0a6a090440c838912b211cc1e342418e8a1f1c96c8b19048123e606d842f1262258c47c8ad113ee274a47cc0db0a6a266c21783868a6b036c9a386f101b614d44d986650cfb19f427789608cfb1c2c60c846709ea))) (q (q (ReplayFast.packedGroup 6 0x20bc06e8a72839723fc43441a381be1c949ec810101b607f40e586bb0b4e068c11a84f51ca624ea11ace5311c907f627788ea83970aa42af88ec831f0aa40ca41018202037e0c7834310c20d940fe81cb0b4e21a411a85390f2e037c3d880d506c508d64308343031e07f419a856101b608d454e41fd864a072e3b881ca831f0d0c0c7827503fa14e41b287971059037e29c83650f2e0d4c41d80df06c72eb44f343538de6169a0fec27502060dcc06d81fd0aa21a241a98869132e1adc246836b0f610d4e277883483fb07f441a4275831e0d0c3b881ed064a13b41ac835304e9063e081837301b60d8c1928869007a155435b818f091a1ec4344836ba6d20e341f9803f23d6041c8cd9232831f036c0c780db11c50d8e06d84ef105613b427380db03da21441ac83538aa21a2489586870c1e2d2c6b686cd0f46121a11ec0db126108d618088e88397072c06d884a8283036c07a893282030d3c081836f03da09fc0a040db81b608f4080418981ea261206dc0db02020d8c0c484c3046a0d4c07a81010552062423980db06f204f42b78889134637ec9b44189831221a21a9c10106a6036c1b1d3d30c150d4e08080f5112d036e08084ef0b4e036c08b885881b7036c16f92df02010b7e9ec886c81b7036c08086df09de169c16f40db93360404154904901b600e4143860912b106de07a89b8831313bc0804181961223f2080c82d02de040c0f683251df204040c0834310c20d9442e886d2092285c29b885f0d3e1c1c37f4181820607b477c81010d5a2172080c181036e0c94430836503960d540c4940d10be07b41ab849b013e040407b81890aa6040c069829f10721a641a986ff00ea22f21aac179064906060db829b064a157407a88e109ce235c0c48180836f0a6c08181ed06ae15645a0868713f20d541b1868901ee126c080912b097a027c8c2860f0cce089c8de8491091e16645308839036e39521b1c1ed13f22db41a1435583da2d04430434381ea21ba136c26d16410c962d381ec856b03d42b78ae484eb07b4137d4270b4d08d607a83250b4e22120cac0f51081063e27a892a831b05e42d3410381ea21bc42d823510ca063442e83c70206139c43384ed10220e94431418d81ea511c42d886f165a20a43a3882120b20dac0c685a703da2164416838928c213d4436886127b2219a0c6c0f5288e216c4378b2d1042416411a886509ce219c0c6886d0a6e0d043a5846708f22a64431418d81ea216c43784e710ce08d4432818d09de20b20c6d3b303d906264fa81ec830303d44688b09113d03d607a818f02960d440c6856f009e213c2c2818081eb03d423f80f50b4206540c783c70ae61b640a58377206606743f3874710be21b41bf884281eb16840ca818f078e15cc36c814b06ee40cc0ce85a70aba07bc1a8816f209203d45e6847321a62e1c13785750a6228bc0c49175043e1d7a137c7e70e8e1f8482c87df115a2e2c452419d86a219f4386828d1e0245bc0ce418f831e21720cac18f032a08f606d885c832b063c2b9885b071607b42d381950aba0d8c43682750a6e0cec2804195831e0e2c0f6848510b9063e0c7813d04de06342b78903031e06546068b20832b08f40ca8537031e0e143f3874708ad06560c782a9032a0e4c1378930832b08f41378195126214dc1aa4195831e09bc0c6823d05521c5c4468195176908f60c6826f1249063e137818d0ade213c2e286df031e169c2ab418f8b8a15cc416855d0a6e0cd4137818f08e615d43f087e720b21d1c37286e7047a19bc2ff81ed09ce15742b782b510ce217c14484a70685063e273855d056a219c42d8843031e119c23c83a310c5171643685a1831a1c5c4fe888d0726300a253c1f101124e72137c573031a09bc0f69401094e14dc4168ac510b1161e2ae82b484df09bc0c6804f06ae4124434855d0b0a0ad4253c26f094e21b22c2c18528010ad6584886484df06340c0804f03da50042af8573056a09bc29b855709ea0c04532895e84df155c4b18b11060209ba15ac18d0e2e0ad44468c028ae70634430457184f621f22afc03d009e07b2217c47310e6157c385889c872307b40a588f484cf07b4478418d84ce20b40c68b0503d9063638d818d04cf099c5bb418da50a06320fcc1ed1059063638f83710aae06341a68281072106360f68a35031a07e4217455783da1bc2299c3c7106114661a7829b03f6065c96b8d8c8a1f15742b0891c89e74d8c5b4449b8aa64fd2241c19710f911de0cb8858889b1b3c36885bb14b90b5617a82d4886b460c6948182885f1ea4479442b8246486a1f4c50f08c50e2e35e88f486eb25c45c5896a86d32b544bd436786a24f920c7c339031e14e453f42d38d5e2dd41694271866a09c495b4355866a2ff4490411b8516046a168c2d106e90cf614493a2866f10c45ed430f8a7a42aa156c335066d0876003821c855705c424d40db827a036a0f8c0a303e10aa609e8b58852f144c156420d8ace17320ffc4670aea1f843b6905903fd07b60f6885883ff29c414b41ed83fe10d4154820d03da0aac2ae8869061b21b41fc8366855721b41b3870b08ce0e8a0f6c435041a07b40ff8a5907d10aa615481ed176613b443142a9841a218c21a9447183221b2106c1ed03fe4f644368607085e052c3778197041a1c7c57f8f1d10be1ac448a910e841b) (ReplayFast.packedGroup 6 0x2ec421a828701e64fb48728709035d03ce1b9811704be099485290a322621a5c36682e502ca05a4079807c829702dc06f8565009e1c8c01e837306ae07bc55681b3024e4fe40b486990e06016413582690c4e1bec410882920b21d1c5ae833506ca048617f837c816f037c2b2804f007a0dcc30f854d098605bc04f8bb1029641ec92280f301ce0c54199831b055e10d4143817f126a45bc87580b7050e0abc391862106e61c2403f8365030215f428e8189031a063c09085ef0d9a1a6495c882120b22c1c3738541119104861b989ff07760484207825b02c20b9a0c7c6ab052906363628a3a83131f1446741818aee14bc96d82eb15fa06ba0bfc37321e6097c13285f914bd052e027854d007a027c5d8872301be0dcc30f84c302de50b49c29151086a0a1c3af825f0ff2189c852808b2146451424b86970dba14bc2bb814a82f303d4380414b807a0dcc143825f0c421594261816f0e1201fc1b28701104241640a580f302fe0eec16d8097110e120c583860108da233a0a5c16b137a000c15382a11fa901fe143807f10ed027e55687731636027c00a82ae828315dc55791fb25b61cc424b411ba7ae029c03e80e702d5045e1b981b323ba45ba081d3d715160abc28e80e70855040645d8277110903d64148747145903a639184e2807b013c97f803d10b9036e94b86e481b30c4c5ea403d81b20de401e86df0536036c07b804f0c3e41ec86e809128060a0c074897312aa06a4303896701a605ac1ba8621005e2acc10840e981ee41ec048861f21ba0d0443788590aca1e2206dc0d9007a013c30f80db12e60e3c4b640db81b200f4027861f04e21e6c3ce905520b22c1c8d289ae81a703dc83d80d3159a059206cc0db007a218442d8a59157a219c06c886e81b700e401e899912de296446189ab136e036699f8b06807b036c4b8803d01b6107c07485650c56036438040e981b603a430f89b881d300e44da40db90b600f402780df06b649141bc80da81bf013c30f886e81b71c8c96493d50c7208645de40d990521d1c138403d90c203644b8803d10c2013c06c834d0c561ca4920811b1319013e01c886a807b00f4027803d01b32d044ed404f918626e201ec039007a013c38c899c809f00e44cc403d944a187c5134039809e00f401c81911059013e01e803906f215bc06c884e8073013c01e81010071013e0f6803902ea00f42b7884f009e3be442d404f807203d443781ed009e21a42ae80df068e18ac50e93fd1042219482c8ee30cde13b443180db10be03a442e8bf702f103a607a886f03da013c08d886881b700f401c817503da013c43480f510de13b4431856f109e037c50e882120b23b8c33789e10bfe15741a393fd10ca0d2c93792410206219c583885d203e036c14680e9057e0abc0b98118820707b42b7828901a6129c15740df8072037c01e810182ea507a06fc03901be00f40f681750ade213c43681eb10b9037e0f680df1df200e401e8175281d037e06f886d10b603d443781ed009e21a450e88230f22242442f869f05a9037e45c888b03da013c43480df11660ad4a1340df807a03d401c817504aa07b402788690aba11aa01cc0df0072507c01e403981be00e40818101022e0aa482490bf10b2052c048820f10b9045e0a08117209242fc5cc826682830e4456e88f4822f2194302855f10d214dc9d884e7102e219c3e087eb0f25040e06f80390202040c1549049217e0d1442c41038d7a03d447981f9009e41242878865032a4ff41a088308203037ca00803c81bf036442140db851a0d2c920926f1e0205940b58119024e2a4a06cc1ed21ba0d5201cc343108621b406d80d910d2157c027814b0072217439292f908ee11cc04740d981b2037c824814b1212217441682f710bd037e154882c81b700f4a0081ed21ba09ba06ccb4103d900f606c86df007a052c1e3810315ba15bc027835101ea1cac5f8818c81b3036c01e814b01b227a443640d98a7200f41e380d901be0d0c192885f1342219206fc03d0296040c56e886081b3040c01e814b03de0f1c56e835101ea15bc06c872b168e2d2456940db81b6210a06cc6d70556067201ec0d9022e1b7c01e853316fa10ba06cc141022e040401e810303da0c94027834b04fe157406c854506161f8406f8368828306040a080d8822f00f44c1810127b206040a08116830300f40c441418a7200f41c38894822f040401e80db12924f6401e80db0202045c47382a909f213bc344893f26d2251208bc0db007a24f407a894b020207b415a8b371281040601e897d007a13d427383250a65036601e80db124500f608b803d01b205040c0818f2636158408085a710d24c6c29c826d107620bc1fc8c19106d040629c84c309de2304080883a831f20fc27784f509f2169c43488d5118a0c344414117807a036411e80db105613bc2d381171089060601e80d9028208ec15485610301050601e80d9031e05040db80db01ea2b3c42084ef09f221a41fc88c681b300f406c81a3064a13b40f6886d10c6037c0c641a3807a21b42c3832481bf153c29c83250aba037a080c54f01bf0e940ff83a281b307b401e810302823be411e853701b60e1c426403d81be1c941a7810127b2068c47f85a725ae242406d810b039600f42aa86f50cde07f459080d909ea1dbc3c7846f0a3227220fec0db0216)) (q (ReplayFast.packedGroup 6 0x346c0ac8d3a842316349b2420f9eaa38242678f688417439c53441ff8e122bac02741fd86560c6404e85ff151d07e60f6815b02ba131c66541ed82ba056c66b41eb9d82073464e41d9881612020e5c409006a0ee20ddc159034500a625280290ef206520dbc3eb21721e920d9c56b0b0615f201cc03914d506ae01c8f0c835300e490f41a380722cc20d0c03909f9065601c84fe832300e4281418d807213ea0c4c0390a090616391924e82ff15a492a417982f205fc0e48e1709923ee20c0c347068221220bfcf350992380a0bcd12d1dc1052e02c8bd882832c2c64741298ad22a2a093cd6b04c904862a587230af5046e36d86dd0b31045e18282fd1141040e38e822b0e32117c2f685ef01ee06ec58680f708be040c08b886510da29e43908860822f03dc42d41038c420a04384810310be06ac1398f2c820702cc140888f10e2211c13c8d3481ef1c7407b810081d3152c074410186ee482a07bc6a7260103ce02f83ce81bf153459f40dba71a4d0c9cd406580ca48d206cc3a517561bac25b403d81be00ec43480db0ad215348c384670c3e034c03f803d01b202dc5458b6701e5036606d854d007621a48c384670c3e01fc069803d01be15a424080d901ce03ce984812081cf4734200944e81bf00ec43480db0a9a461c233861f01a601fc44e88e104f60d942b492bd14a61c241798a8b16ce22b206dc03901a6237401d886901b6233405b88d30a7a4f5c03f8881113609ec30393cf101e206c82a8747271a0ab446f88ab10f60c445b386a3055e44549bc939e81b700e406988dd00fe220401d88690072150413d930514f211b410588df15062242069c039007621a403f855901a614ac46f889b11020d9417f8a52816f03dc9ba80b70141036603f803b10d205bc856818521a22c941d6831b08720c8a069c421057a1c5c37c92be81434f5c0b19219014219aa05bc55301ee12348688b45162e2d340b28129014d027e2208f1a80ff00ec43490491636013c2a69187155a004c00a8ac3090100ee01c803b25fe21aa01dc03b10b900f644e889f261221ca01dc04f007a4ba4027861f00fe027c31c85810a3a00ec82492f9016e039c06c80de816f153407b829d21a100ee027854d00fe00f401d8bb101e6013c03f809f0076036c430861f016e037a01dc861013e013c2a6927300fe187c1ab8aad21ba0e0c03a80d50076034c08040f3830a43441899385050e4f8206dc03d21624b2495f8a0b270a0e6c143866480771534074803b03b1027e03f804f0c3e1534391809f209203cc07b90d1022e19bc0b2816b0226016c0538adf0236036c43689810205036e027861f00fe1c8c04f904901e6061419990d10a9a03dc08b866f02ca05ac02d80a709220c6c0b784b9088e156c08d822922a2130c220800315be044c36286bf1336261c145869f156e036c16b88230a120a84431874109a20f846ed411b933a1a144dc898f05e62bbc4424117a33a12f428e84410af903ce027809f20921c8c03f861f01be03cc06cc36501b1040e43a8911114503ce027861f00fe1c8c04f904901cf037c450929716b9037e4ce81211371036607a8ab704fa045a069c861016f1a1431480f2813f013c391807f0986027c06c810301be02dc43680e701aa034a073c0e720f5034e06982f303520c3c2b840d3914e13a445140b7816e034c4079055156e283c2748a10820703dc86880e7a70a41ec0b2942d02750366027854d007a027c5d8872300fe187c08d8103050e037c1b280e700ea03cc313812704c603641304127837e24dc2ca858d0bc62dc2073c03d02d605a40738365098603cc09d86270d91048645788d7110a0bcc1b08af0820722ec45c81032136034a08dc18521a24ffc189938522c61642081cab71141027e027872300fe187c2a6803d06ae2ab486e838301aa027c02e805910c21a1408080f30c4e098c13581a9131a0bfc3d6898881a74ec4121409f809e437404f877301222ab401e872300fe187c0b488610d0a034c135810281a71a14364862701a603ce2b2817881a7034c463846911a1034e19a88c711a223841cc88d6816f28642748a22813f013c58d90dd155a01fc30f84c300ea05a403480d301e617bc47d84c3009e187c03f90dd16362ab403a816900d200f4391835700ce2a2404f826b00c215343b9801503de05bc2bb80b706be2184081c1030352045e45688a711261eb2081c3c313710406457889311c20c3c46b40f38a6a1042069c6c514ad02de1348ec5214a022c8518299278246cc4ad409f83de08bc78586c880ff013c2a680b70c72160428e807f01ee034c86e90d1097205ac9c2819280ff013c05b86390a3e16042a6803d00fe41249eb92f90e7a0a1c07990e502d605a401b84d323c24c54229407f809e02dc30f854d24e6027c081843500fe0a1c4a38100820700f41b992bf050e1a4a05bc03d009e1c8c06f8565016e43440c2833301a6153486e8bb106e60684143875f0c4e01fc1b2870110521d1ca0c812080ff1884384807e816f013c391854d007a130c0b780b720924f5c081828701e61ccc872816b02d2049c01b90eb254a00b40a040f38c3e045c079811b062e4912081c04f016e4f5c82480df0e461534545847b0206147c56b80a1219e44448b68947050e21dc314870e816f013c391861f0a9a00f405b814b0c42) (q (ReplayFast.packedGroup 6 0x11d20d8cecb062a3b3c1ee8ed3079e3b342d78edd0d863b6c1ed808f006a2cd475b85d100ae0b3c23d81b121ca469c4e38d5e88f70c5476783dd1da60f3c7668edd0d863b6c26381cb09321e0c876819508f3057472244778ad231f218ad1e3062a023c5028ed70bae3b4c57c8ecd0182190476a431585560e2c7668a451da50196032831488e7056c722404b87c211cc02584c91bea3b44238ceb703a23b2a025c47308e23b34025806f027a11e4202847688f33b741de86c3056911de76985c3032211d691f83c088e704f42344471827a11a41de806f072e104409e86c11db211ae2508b03216e0622234c0391db510e60e28f5a85071d34264828287ef31fc0a68de483570fdc0d5432b86560c22149c11d245e0b1486441b9977e0a4c0dc443586921b8a1afc37306bd10ce80583cf1fe110c6525818b17a109be270840104dd05c60b98171123110be1a88b4e8843108474783cf1d0d10b601a834088430f7457c8e82883f15a42c0857f0802455220bc56903260ff414484dc882b37440bb8d40882719d443643f99df60f3c779423386a208ca103c5690512081c13743458a2e0d121fbc4c9098e38f21facf7f079e3e2a1f9c3dd1ef50f4e1f7827a84e709cc44541c3971a0e2c1558f451efe070c77941a187a606820c8c3d303210e861e983a0873b0f4c1ce418d87a606320c4c3d303110f061e983c087e30fdc43143ed87da218a1f7c5eb10c50fae238886287cb13c443143e389d2218a1f0c3e310c50f761f0886287b70f7443143d987b6218a1ebc3d910c50f3e1eb8862878f0fd4431438b87de218a1c2c38507150c568df831483ff17fc0ff426d820609b21b4c5d706d10f0e26a8668839716bc0e543bf8ce2013a1ddc565178907ce08d81f2876b153483d803110050eb68fe945906110dfe144937285a716bc5e942d1947245fa081c04f17422e7438e81030d5e4b4c928909d05ca2d5403490f90d8e1ffc5e342ab87ca218a081c103009d0aa61bf82aa852f46642468738820715b4357871d08be0aa4367810305a215ec1a982d3052d0b46357871d0d9e040c7b384808553275c189831d173a1c74357935505521b3a12bc4f710c508e624687e523320494168422f8d52286a10ec4c9098e383a0d5d0271c5e13842658868835311ec02741379c1a132c7c941318a9208c445f845081c7031c09886b722c1020e29e87c90951010e0218da30106038c083c411056a11ec52840e38e52447436740838e521b42021c3d30206095c021808322be1014360872928d644a48af80e30d823b44233826b026e04f434c85e9020e0d243c3946f0dc60dbc110865f0c7a0e040d4813b207e351c0d58ffe83534284468413b8c0a21b2083ced10d82368c405810724b218f41c084c1085a229c17a8898826f368c9208b930696202c083c621045d020e2f786c102061ca409b80830d6e0b745a58a3906da031c0838349129e0afc610822124b2087431e852d16f5020e09b8729010604d45bf85471386101411c41379572098409a4083821604dc2a386948087095c394804306de4b3c92c80b30d9644946d18b290c421c2404a8c5c808717b462387290d9644946d18103018e0f4c2c0808307fe18f4140834b24820b9409d8043026a04f41c08939085a06a477f81c51e9d0b962b482e4874718a446b439b8b06461a1ccc5e500d615a41e8439382de0e461a18860855f0abc774438f8796490c0b48108871b05ac09c882c87173f3c7e2864b1ee10dfe0af837e86130c2420a8862871311d4431438587120e147b743898ca619247e44387870e39b474d86531d490e1e1c3864d0c9e39a21c3ce6b0ca23a621c2c6471ee90dfe0a78c7286eb001c87d8fa7086e31f20acc15902be366c57e8c8e86d70efc431436987fe445a038c07110c50ad620982b510c50d8e2e4886286bf40cc0ce435b8d6e0a343678a47284647ca08fc11f27710d56391927286a71454339434f8ad2276204ac09510c90bf617e89e4868b147c2bf43438316210a1a0c3b710f20ed219bc37725750cae03c808100be1032192c63f0b72465c258841d076d080e146836d04050c7e2a3875d249d0c567898ed283ef097c0fb82628623046c5f5430d8d8625a20edc1db061a3b540f28f10861b077c0eb8fa083b73dcc7e681db1dcd0c2e1858aa4827f04fc6e6430b942600fca3142eb9a1a190468842e596be15fa0dbc4a3036d09d62a0827485b734c40bb8db485af3f1c16b8fd30c9a3f3a16bcfc705ae191c7e642d78c863f1a155ce15029a33320f0c2ab0c7907560ea8f4b038e3bea0eac1e103aa3af216ac5f908a10af604785fd27be32b215ac2b507e20fbc1ee8cea856b2f5c1fa83e320110abe7e781c91e790ab608193990ea90aae62982a98206469a112c22506610a6614c83811cf6057c64542a785320e0414ecded029e39ea14cc381051705740a48e1885131454465428392023f0213dc27b202e132c715427b898e132471b427786260c7a0a2c431066e055c0a28c6e84eb181421942718a2e4852137cb55230d09b61e4926b0bba1d52133c56b150109861a68ada821b123424a810c84ab20843b6882702da14fc3ec841702f9090e3948b92847b19c498e810c824311ec090423ba38a0a4c0df42359fb2077c78e422f8e12091a115c6c3151906ae01381aa8453) (ReplayFast.packedGroup 6 0x3cd2114c3cf0ead08361fa83ed197507ce0e281dd1949078622d845d1eea44546ba41b9878e3e2a0c0cc6f029e0fda0bfc161272105ee0ad806f02be0fda046c08d0112433a0bac3c707da3ff2088c04907b60aac66d40b99f72072c7d74093868e2dac40b87f50f82203c3e190550c0a1b4c2a1816d083211b4314856704ea4264106914f08ca4a64288865508c6024c1eb84cd00a202e43db83c081d303a442f804f02221ca42c0846725a621a448793d902ea2194894924104d60ccc1a581ff02fe45c444282cb02f6106441686e90cde0cfa0bfc2df022104165fa836d0e520d24348828d129e1f44247810515f61b4415f86b50d1a1dd462281f31696496429681e116f505ee0598621059608a4298804307c90446074885f02f6013c394817f25d60cfc978931503fe04440ba80b31d5a05dc6a5411182fe013c39492f103fe05ec975833f262a19bc894826b22be119c432854302222e7c436823520b505fe0bd817502160374088c04f0e524904484834b03fe18846f140e981d20444027872925a621a40bf81b9105a0cfc939858103022944203816a8303013c39480e90a8e49cc92a886502224f64969886902fe06e4416817503024ffc28e89f30c4207fc2c082c9063e51ac021868102d207643678b3317c506e643782f710b905fe02792550a3a151c0bf877681d3219c074817b809e0d24973836f225209ac8af8467077e0444432838102f621b2074c1110592013c147912908de152c9728b2906aa0dbc31e838103720a0407482210bda0abc17a885c88df0a3c027915f09320444164872902ea21941b8818103fe1884377823b882607642f6823b048d104e3088be3174e16348e24181809e44a4135915f08ce1ca492c838110da06044044371a4ea013a19fc04f22be1ca436886cb08fa05ac0b4804309a50a3e416828f105a013c27587ff10d10a3e42e833f10ca104c237878f10da205494d411190ca013c0888371268e1514436885d0a760a3c42c454590ce1506487804e873f4bfc01e43679c62132c81542b38c524092121c1ef0f1a097a0f9d0f503e505fe0bf824305662944a188b2f009d0ace161839f0719090e0bf804f04862944394946e848705fc34882c282ff013c62590fb02fe0ac4159838d0976101c144417f9896013c0bf811d1df2013c625854704ce090c31e83810a820d9c09a4541853a418c416429d85160a72121c243009d08f6430804f25fe20b4182854d047a21b419d92c701ae21ba11ec0df01da03fc97f823c8a734e34314909e843b329401081c5196d04de10e81368a6f14cc73142fd860a0bf229ac437007e12cca10453382ba056c65b45319a3a053c69d452b8a921eea219c43305560f6c7f241018ba617c489891ab0332040228cd1fd23c616341cd450f86f6218209dc13b10c90c4e1899262821f043c1f683e11d05142628483e107da3fb2284ccf3079e339a282c50519ca0f3c678450587c20fb47f445038a0633741f08fe08a070fb41e78ce88a03473c93544ff879e408a080ca290202314a211cbd3096616342118013079913f629e8a6489f7127414b44f980d2458409c44f7821201a40a244f587d64af2278d26b2112490c84a44ef894a37520bec17d0a7e219a276cfe707c2338a273c4e707ba0f1c67644e98ad2430c0aa867689cf33fc1f0901289c7138c6708af919fd138e1f683c71fed133e2678ced079e3382267c3ed07c23f9225cd0a304d112a681683dd2015108e2c783af0845129e19c8ac689370f74641449189223fd40248ce689230aac1f68cfc88d311a4643448f8d224f0a243d09b235d05660ac8e80890b0dac1f5900c890707bc1b988050c2d11fe21b84b288f70f8c43343f587c20f3c65c43f387ea2be41f942798626476a0cbc279032d031630680c4832f065c01040278b3e009c1d044798ad25142148c2910996131c71442fd91ee242c17e44739a0e2be4673447199c62be4680446995f2320218ac3151afa2be46c14315879e0f746bf41f59a0e0f7467941b186d621a2087cc83079e3202056c0ad1a860f3c6a040ad87ba2be469f403b807621a2039c1f503de02b2032c2b7021d012e210803f0b95011e0238cbd07c23e22023c3db009232ea022c705146d00860328c931d9600840f48ed2806f201c0c8402180ca324c01b8df5008e05340228edb244e00e4767804b03220fec3ea8ecd0ea20084039404b80ca324c01b8df5029a011476d80391d9e0fb44a88ecc808b1b0c76e403780ca324c2398065192600dc767804b105900de0328c9308e6019464981b11d9a0fb418a8ed307fe023c01b8d210852013c13890cf10c900de0d88ecd08d20194649802107da01cc0228d5f006e0e32234c065192606c476683ed062a3b4c1ff80690e9e43b40c884c3264906c618a8ed300ca324c0d883e120723b3a0d8c065192611c418a8ed307f63b3c0328c9303623b44234431580ca324c0f48eca836311e4765406580ca0c5404781b1009e21a4094839d88da2192186c189216e0e72032c3150986000c04781b1061a3b3c2018064861b13246fa84c71db60c54768804f061a160223ad39523a50c560d8840b0802101c7698ecf1d9a3b2c0dd8d9d062a13246d18df4862b06c42058ed31d96101c76684011d9e170c0e98eb70376367401892011b4604f46fa819100aa))))) (q (q (q (ReplayFast.packedGroup 6 0x3edc3268fba8bbf0e5c54380b9006a01f402e852b83923cd220bc1cb150e00d40ef841700fa0174295441783be072c1c48a8700ea101c20b828902560554295c1c51e95145e08e8c4b014614aa26ec7bd0b021bb2022c3890a4a145c10985f909ba011419b45c98d8613822e2c5c9071617122e4c5c907b60aac7f145c98b923fba009c00f002601f22e8c5d1079e2be46e945d19ba20f746e745cd933622ec42688a10fb621da2e5c3dd1f5d17261e790088b8b0f7457c8fe08b83128c43345a7884e21922d0cf6d19760744793417385ea05cc8454591891a15e22c7c39d0ed1161e5c08f968983130443345858bfe0f642ab84cd05ea21944378ba910c10ba62c283db05d116167d883cf1f6d160e57c8fae8b0316b40cc86ca811b075c0f283f8809f02340274105820a013a1cfc39f009d14ae295804e8203040402745198a32013a2bfcd5d009d13a6274804e883f107c027442d885a013a20bc417009d15f6352804e84df09bc02742938526013a2bdc677009d0316062804e8af348c4027447788ee013a23cc479009d099e133804e87330e64027437f86fe013a021c043009d041e083804e825304a402743b5876a013a098c131009d081e103804e8aef43240274575a45e013a25dc4bb009d0d161a2804e8ae722dc02742e585ca013a1a9c353009d0d061a0804e8ae31704027430b8616013a18fc31f009d0d3e1a7804e84db09b4027426184c2013a2b7caab009d15b65db804e8ad72a5402742ad855a013a1cdc39b009d0486090804e85130a2402741b38366013a138c271009d15a63ff804e81bf037c02740f781ee013a0c2c185009d1596980804e8ac32abc027455f8c72013a2aecb0d009d15663aa804e8aaf427402745559516013a2a9c615009d0806100804e8aa3250c027454f9386013a2a6c9cb009d152e35c804e88bf117c02745278a4e013a15cc2b9009d086610c804e8a931cf402745479426013a2a2d255009d14ee45f804e8a234bfc02744e5a5ce013a266d187009d12e698e804e896f42f402744afa4a2013a256d2d3009d1256927804e891f1c640274483a252013a238d07b009d11be8d5804e88cb4624027445b9b22013a208c583009d0fd68bd804e87b3457c0274395872a013a1d5d0cf009d0e262b4804e8707151c027436d8ad6013a1b1c727009d0d5e391804e86ab1c74027434b8b02013a1a3c57f009d0cfe2be804e866f15ec02743298af2013a17ec577009d0bde2a5804e85eb152402742e985563eba173c2e71d1a0e2c74742e787b60f7474c42df878e2be465c42d58bd2138c1e3864108e10b2e19c867a853b0cdc0274215809e177c2a48a9b05aa1662105c04f0ad2270c361829683f3013c2a485d30ece411431d41bf809e15242e9820a830f1ca4027415f8eb2013a0a7d2c7009d04360a98bde818f2f2c2638be0814b302c2638c3880d7077c44340679b7e131c6da4015809e15341ab8383002a01fc02c916106ae4a7403f80a480b301fc416805900ba019c1144015809e0d5c2a68383009e016403f8015001a01ac033810d0ced0056027865b00b2005424a80c7029e06fc35b804f0ad2137a0a7c04f0ad2178c2f284e4814b08a4416406d943e057c0a78c7880b30a740fc80590452013c1ab854d030e029411a807f042a15a42bf805903f225d403690e122d21f9435f86c3096e1154772429d809e07e411a856900b201b403f83570a9a061c1c1857f014a060487091690fca1b0c91e418182f6060211ac06d00fe04d477c8059105a08d403f882d00da045608a8868846b05ec1658c7082af055c9598c7882af055c0a68d8a83f301fc416405980da01fc1ab81f9046a4a7402c805f05390b2e17e88f6853b01fc77c806d10d220b414782cb1d8a0a7417e811514190b766f284c91ce90b2e08b8282851f187c027428d80be48d211ac04f00da07e403f854d0ad208d4018810d09ba09148c34235809e0d5c94741f9809e01fc1ab854d0cc249a20a5c3e510d103be13d8653052101b602783570a9a01b41c140e387122192045c41106c501b6027828f06e601fc1ab816f051a013c3b9804f00da022c0fc80ef093201fc2a6924f25a61604416851d10d247d425b86c105da368c09980e3125e0092036c04f011607e40b781ef06e60d5c587807f0d9e1b4435a868d096a0c4419582dd05ce02ac3c0882d24e601b4122822880db052c165806c83f3202c89286d08117013c03f82df22d2368c04593a30d8608d4256895108f221a441681f9004a131c7258e59038e320a11ac04f0d861b146d18499018e01fc5098133105a1e9c071c15b02ba08d2045c04f1b460dcc03f835703de15340b780e305d21b3419484b5095e0cac2bb9049030e1cbc297808b04d1038e1b98b0f05ba038c8d9833113fe01a41d5802c85bf01fc41682df045305ec114815d03010b9e3b9804e85bf013c17686c308be0dcc03f81ef05961fbc25c81a685973934434807f06ae4a7402f82cb059237dc6fe81d31be50b2e0a78178859305e40ef81c51c0d0afe0ad8df0855f280c4e78a62851f02943b9428d890645a419482e684eb2cec0274235992a329c6658cd7147a3322114c3f702f62752106c36b1f1507ce10683f51ef5078e70a815d1bd507360e6802103e626fa0e6c98b03c61cb20a8c151041a08a40f181cd07b2) (ReplayFast.packedGroup 6 0x61c26985d505ca17642e9908705024bc4434822b02ca4494107422b80b62f9c03e420f8506221c0e2820e83db061c26985d902d644941ea417f89da0fb4677412d845607b4096818703ca0e6a096c1ed0baa08ac2e9855902fe04b40f283268737134c194d1e102d5079601a90b323c2134a096c1ed050e0a140f7822b0ba617542ac817f025a176417e802d03ca10dc193803503962a448598269064212ca193c2cd1a1d07b62ea8025010207b441642e983de47d42ec85d314de50847d3800f001a09dc620422b8baa174c11582cf8ab20b36314886e85030a04371836f211908ae27f900483cb2b8c169838c82ff17642ea83e11ea607447e0412d87d6175480783e1079e33ec7f981cb1ade0ae4434805b0521020e00283bd07120bd42aa8013091a2d142be82b9005a05ca025c0e91085004e1158187045605fc5b38005077a15a4009857b09c21224361816501aa012c03f80b9014e04ac43b83cf0105029e16683cf1f65012e0098005077a059406a817f09c215ec10381030ad21a64240846710ce21bc3149099104a1fd402585ff07ba1952025d09910421db423391350122012c4cd853d14422492025c27d07ba4282009c56902fe00141de80130b0a09c4025843280270e2411581e5020621bc1f5817f000a0ef4240832700261b0c35085ff10c2029c27a401390ce05840bf800500260b3a053c62910c20dec9c682cd1039004e0bf822b014e07941c4886709020c9c0b08005077a4f340818569005a2d9c009826b05d20ca435086cd27ce04b48594329800a0ef41c493cd0d6605cc5898c48802708ac1c48481064e0ca41f5812500b600141de93cd0ad20fcc009905700320c540198461050e0e6c35986bf162616fc229841d0be50e6e08183890d421b342ff866f0cb21fcc82c86e1133613d44dc432782c24aba174c37b0b990b3e166877f1b8d0b361de83d70b95029e092805b02c215c423880a7090108ae01b834a83cb00141de817f08420584362832710cd05fe0f2823705ea0e242668437005a1f7401a863f0772072c0bf817302ca004c00c93e300ba040c851822b272601fc1438b2284573e9ca188c3304d20a144b44083810602e20b9c3890cd613540b9417f806a05fa0f2c23703930bd40dbc389032b061c1a3419388ca12b42468481086e1582041c39f116a266c33a8607010505fe0e5863f0d9904be2c18fb8825701fc1cf82f310e902e6288807f10e60e7c44a408f8d821b141724037895e009e17a8480800b02e40138005006e023c57c8389067e0bdc13885850aea130c09e812b025e058409d81b71bb104be1c4833f06960bdc13885850aea05fc13786bf02761804433412b84e216142ba839c811f009c00280b907120cfc17b82710b0a15d409d839d1fe1012e2ba813a806f0e24013800501720d2c14480370456012a029c281043e2d92025c389067e0bdc13885850aea2194236813b205900de013800504e202e42c28575051215c409e8b67002601f497684e9275a00cc01b885301c6023c3b58fc4806f0d2c14483890986136c17486c3006e1082013c0b902fe0e2402d805f00ea0174270857b0a2a0d1c01385c91fc6219c25086bf2029009e2c18af903a63d0a002c0b902fe130c09e800500ee00cc0188b67009604ac0298027036e3b7a095cdc31b82214c57c8dc6804f130c02985e9004e430c0db81c91e65014e2e08faf10a63eca025c00500620594017807716ce00cc05c817f098604f402590c309b2214c029812b0b8204ba0aac1870d9d04be0ef84711d0e3fec20a812f1e8904ae0ef81c51b5d014e238815500a6367c57c8da480a704ac02981771c9206dc72741559a4e2be4691412b9d76068c760405380a6074c779405395f2128c78b82cf1299012e018802f08e201dc5b38033017205fc025893700a604ac7258da11a4a3af42518177129a0b3c3de8f02825701dc0188b67009624dc09581c51b5904ae05c817f00ee00cc5b3804b126e1704029ceef038a3d0a025c031005e01dc01980b9098604f4025803715f2077c77740379fc60fe46e98d430542128c07087610f9e0652002c0b9098604f403e8401081600140b08027006e3f8c7478dd3094600ac0d087cf218a1d841d085a900a6168c77d8eab20260a6c16280e11a8500de09e84c301720584013866b02560e2401b81df1dde074c0f28f431ef605548e28bbf049a14942c688d9107900de09e84c301720584013812b036e074c6d6935d1bae19040f281df1baa36d43ba8da0804f3ebc7dc81b71b85001605c807d08161004261813d02ca0e6c8928053032600dc7d78fb91c263efc25081950f9e1f3486287650742009c0028d39232245446bc4193832601f2029c0531fc6169480a40538b3e16747f44037898600dc7a58f511c0a3d0c25081910f9e1f3486287650742009c0028d2d232245446b9403783a63f8c715901500a60b342508191006e1f3c00290c507410e6e03e840108160e6c20b8fb9038a064c7a544178802064c0ef852a873710042058efb1dc2074c75e819381ce2ffa0bfc389070611942468ad9168a15e40bf807c81730e2405c846515b2064a05cc035017216f429d839a8173072c543803501723bec770841700fa01740e98ebc882f2a1c0e580b91df6101c2c29091011d02e65438397082e02e42ef84070b0a)) (q (ReplayFast.packedGroup 6 0x16ec5f1404b806e21a401d804b12124f64594836f070221bc11c8842809704941b784e5062e061c3c3848304fe0f640298037007604a42a4804a82530d14240830703ca134c84382f508a60d1c59593e70b6614745a290af241209a2092c86f006e18f40c3805310d200ec42180e90a9247f41594053830e063402980370615014e0298187090616040b58169008604b42f8405380a60ffc1ec40538bae00dca208168806f014c0c3803707b1014e09481cf0ada09140418005077a0bbc0c383d9289e0b740298621086a410c384823a80a7091416e8077000a0ef40c384af0a2a15ec0928ac30906513c0aa86b3238a0d1477c80bf00a60b8a16ec24505ba0bbe00283bd07120e0c24684ad05de15f40b0917685bb004c1224281871216441d88152848b07240b4816b07b2010c240423982da219c42f853f07761064432820b07c5073e1ec848103b206360b5804302d105de6c78e6b0376399204dc09b07062a5c40887e9080e0cfa0b9ce6707ba39aa0a9c173047103f61408c8707c23a3a04dc81101fa0f32011c02302ee03841ef809a81b306a41bf405581b205ec1fb8471027a06348c08031039e015426182dd048a009202acde5090a102c2008e791cea01542e18152839f06348c080d902f60fdc238813d090a00c420584071ce6128473e9201224a1e520c6c18d039e13ac4344411877e042a0e7c05910cd06360a4817b07ee0164238818d1c2a100420f84e1080e384443384a10d7e10ca0c6c0d90739054e1e087b921da0632012cde505ba132c42985b70049016606c8489029201641ce8e1480b305ec1fb847109360bf424481490816385c0a98d89006215140a4813d08222bcc02c8e0b2402073c7014059850a0a1c02c8078893712240a48e1e891303640bd83f708e2121420082dd0afa21a2242c39d1ced03660bd83f708e204a40d48485074a21a406c8de505ba132c42980258c5e009206cc471025215242aa851f090a0bd40d4851d01b2154c1d2854d06da052470a84891c16305410886c517851226329864b1c2e447c70c448588e204a4434847389d6219a238c13d02f602041fbc9d507ed0c9e107832688db11b4238847306d304042a3810308da0da4166817e86d3466c1b484c088e711b4232c47105ea12bc232808b030e0a1c8248613041d11c6238808b23363b94892838c88e31b1426e90390a1111b6041808088cb108419383bd000a0202230c2710ae9032610b80c9189d10ce0a48e1a8823083c6f243298b72104475585cf11b211446b4430b8d9e1b449358329011507560ea830a88470124219838b099631d21e6c16b006a42ca1d9cb85067d0e4e1ed8049199632ac0e28c98868333bc1ed8cf8846f0c242e283bd000908ae233834a839715c401d40e3806a0d2c1ab81cb046e2d0c91180e3045604ec25441cb86960a2401a82f5099a146443483410afe072c36284bb0a520a461f5829086830bd42668869006a14641b583eb07de4022185c9df193102c65b080b108e10bc642b869f10950ace1b582b285a703a4432860510a90ab631e8298848f31a41ee8c66845f0e2427d4213891a0e0c1c48b4515b201f2105c1870a9107761c48336837b0a1c3f88284832720cc483883f120a20d2047c3931481003e04783e1011e003c00f80492015023e007801f19da0f6c67b401f801e139c00f800f099d007e007808f003e1b0c1f09020803f023c1f0800f037a01040058193057221a42658e2d003e293c7a681d11f7506f604783e1001e3bf40ee8fba83270f842d79421007e064c80e86c52041064e27791a7055a0e8c80d408f99a206f400784e7099e299c00f808f02d6082c17e8d0c811f003c27384cf14ce33b400f836b10d20e240c9808f041620ec68484a518d5082e29a82d2801f082c007839709c5082e007820b05560fb467b420ba3360da4123400fa3362f74105800f08c211b400f945921ee0034a108477086e1192105c4611fee175c105919b1e8e17c42d881c71de906661c4822f083a084c0cc8598801f1184236820b003e003c24080491fe1003e553838908460d04007800d079a0bc42c683b309620c2a236cc3117f216bc604420b88c2338467f85af0bae082c51983b6841716bc533801f28b243dc00683b908ee10dc1054461878e33841c58cf714ce007c230800b08d3135c23485e124d6108c1e6800d068111a617a84370a0111861c58cf70bd2007c8cd846107120dd42c4446190d2490c2658c768847108c89344338716012468241f786e607da20bc41719e60f6c67e441780920f848084415883a18da1d6c4e30c8a3fe41f68d008487466c12141b9875a0f840dc43ad99760f7465f417582ea11ca1cdc1f3099e19140bfc17f079e13b21c8d2fb16c21882097ca39226d029e053812e85bf0b7c7bf83ed197d0cf619e84c70992389219ecac91c410c9e23483c707da3a1a140c3c70935044608885028457119455383ac841f0e44416412d8ba617542ac812d05ca07b643482cd06d64092096c1ed050e0a142e985d50ab2083c24086c5025a21a415c808305d214141668867094213b2096c6c5041e120423381ed06d60a1c14285d30baa156409685d904d617a4166886f1e9e3ef4608869f0a720f8c0e2898710ce3bfc50b833c841f174c2ea85590baa0a240af88690ba60b3424241ed83da) (ReplayFast.packedGroup 6 0x19c8cd801323fa3b92009c067008a004c2328013010a17742c983890182019c02282f5032a466c062835703cd004e0408213002503168cd81c305be5014062843b048607bc2218812818b0b7c30e82d507590216060826d00ce01148cd91e3058e1664184846d05be0214196863d0bf6097c189836f283103061368067008a466c2c683c923c60b1c18490a308da021613182df280a061c0f34067808a51642eb85f100ce16b41b44067808a2a14230404592a2021406085dd00ce031407080e305ea11447878069008a4222071ca87005a470c8cd89bb21120e2417a82890a5d03862de8fa711b22ad2062d08907122a1c8cd80c512360dd2062ca55086e3c3c0069089150e466c4dd84770772040c85140c18182466c5438ee48183030421b8085000e14ec2de804108aa069450385990bc203141c484770fca4ce2062c869018a00dc1f2882c818b490c1f38441171e09ac543919b050a06f4278829d0642031417e809b105a083c0a040c590d211045c78ab1086e12cc0b18145041e064a060c085018a03042de80d991b21542060ca8723360af406080cf85ea1332062ca872336173c1f582bc818349ac921842310d10216543919b199d019e2da832c80af0af494589c50ca607aa029c40f022101461a4835a805706a418440238032119c06c802b0046003403b823707960fca015c0350047006423380d9024a42cc010802b024a42cc03580d907fa115402883a512d23b440114051873a0062015c1252166006423380d900420ff404d834b00d604940118ed112d20474625835101061afc16092a900a5008e00c8467006e219c1a58289024a057c43480670aae0d5c252849f10de2184436848727190066092802301b202140bb80190276100403b813d018a03040288f7f1b72128c0d0802b0f9d0146434813d0b8606443e6810322760f0402b8051019e06ec7928d77222a0b347c140cf9b56353c88a82cd1b7903167c58db503763dea060c125004603640428177003201dc09e80c11efe36e4251802b0f9e0622015c02b218a1d841d0859b0b52168c7698fa1034e0b1414d80e11a6503062638023010a01ac0608f851da2074c79240c1810a131c092806b037636fc76881d31b55021606c8125004604f407d40238032101c1fe8f891ede03640358085004621a2042c2891ede036409287d309d2161a011c4c71f3e3b442c3401981b203cc041886901c647f410680d9010647f41f984370882030401a803b10d20bd409283e307ba2e947b68db517463e34698806b00b605cc16d8f9505fa15840678019010a008c06284ab23f5031606c86cc80470f0c1d7809b0046176c7c7402397462e9417a8425064a3e44152913f00460314303894881c7036409280e3027503ce06c812502a612047cb813b07ba00d41db8f890b1a03ca0a9c0d9024a001421683bd07e5036609280d910d2020c571859102a607647be85c11b6d054e041839c81b3049406c83cd01b20f8c0928867063e1b1425e40d98986203420580d91f12131c1a586c31f3d03662048153081604941ce82710aaa03642ba836d223e219c16684a31f05058620480e282a704946d984670556100c092816102a621a20b0c467010616142d38dba82a715fc0334021861210341de8125000a00846d88db903a645cc6d540218612049409e80fb0612049409d840d027a054c7bf802b09460c340c4842708521f3c7d08d33218a0b141d085a90041054e1de80050376074c8b98f2482773df47cb8f6f037636da092c16100d503ee7b58f71034636c207cc41508a103de14080fb0712054a07ad3dd271a261a037c16900d701bc03b802700d6102c20490970d8a1b0c2a6826f10d20cf40cf81aa80d7009c1aa835700de059406a8075006e01ac34c86bf01ee020c2aa81a9007614742ad9367059a21bc43386fb10421db482c886110da0d9407a833b0a7a1b9c2ff86070aa202440be8849123e028c07c40f7804e0d541ab839d006e0b340f2886080d701bc013835704de0594366912510d201ac07b840122e6163a07bc3fd080209c403a82f50aaa0eac225839907a20844113896880d70a0c035827a80df01bc1de800523f901be07b8481010600dc434802708ce0d5403785e90d8a1b0c0d5832f050621bc092813b013611ea09dca0912ee0a8c443412586f614e2037c0f70902020c43483d3004e0d5407b84670d3204941cb8481010621a4233806f10de0dac84c88230f7e0fbc1f841258d320d5401b80a7084221bc28783ef214103de01380f70d86038c2e240f7840e0a444344027806e009c1a58467024a06a4205813b06da080424784950c4e07944cd88650c0a080431986d101ee117c22692b50d1e104a0f2c86504fa304c436413b824a0d2c23381a910ca21bc0c6930504fa0d9495e938d0bfe04ec4148a7d05ee1d1c8638a2d06b221ca0e7c86902533a5c2648df0824b04a41a5847d024a47f4434836b07de4062094c12523fa21a41b58366804f04940e7834b006e05941428869004e1004094840b0da2471c8928968839f053c01b8285068e0864166818d04fa3eaa0c6c03710c104a601b8285065e0a0c09b837b04e5049600284af077a2e0a029c0cd164d012e17a833e806f120c01b80530076061c1ec804b072a149c38d8267268e1504909847d05ea1b4430882d30b2e))) (q (q (ReplayFast.packedGroup 6 0x22c2d88ef10be20544096808a80575014011400f8006003c00dc45501363e9a007c0030026003c015801b011616c477885f1025a098a015c01300060404045801b80660494859400f806e0a14a02802303e5000e001800f01060494434801b00ba17646b7802b2412476401782e108f500ae0078003003624dc02e8d6f0bb2049401b81a900ee013401582871626186c116842a8057003c001801b126e01746b7804d00ee06a42ec947d06e60494011807303de2c4c0f8861b04ca08b452d401b801e000c01b801b0046501403981ef005606a40b88409009a098c13c825f037e0c744f5404d809e415a015c101210e098a00dc00f0006004c00d81a9005604b48ec402b8352421c0d48101006e0a1c09281bd255e09da00dc161006e0a1c230822704e215da00cccbb098e3312007c00f0696000c009800f00a616bc3618019075209d40e5855d0bda298400d802b00ae35ac026911f042a096c12c807d287e01cc886944f00d501f60e58b6301460a7c27988f880e700dca0c406b806e21a400780030032298400d802b0026014c2d78275075215742f686c300ae013410a81fd223e06bc12c825b1ad6046c1ab86c5039604dc9b1829f0246025c051849706660d7422382c301aa21bc433848b0daa00dc2ad886110da4e343038255123d015e01b81c1280a311c09b8868809b281c00980530b5e0d5c2f48d6b1b0a17fc0e5803710c209f425382cd10de21b432b83650a0d00ae01b8285050e093c503401b8006004c00780530b5e00642f6811b06ae29842ae86c3075209d40e58037039a29ec1428287140e02143138253234602440518217053e006c0af886902d621bc06a80f5104221843b6886d0676035c0be82f91095006e068849701ca186a00cc0030026003c02985af0be217641c987e2801f000c0d4849d0026003c08082cf02fd003e0d485af0be2176409681cc8007004c0078003056a11040454003801e00dc009802f0106049401d806b00b64abc0d4840d02e215541d38449036614846a880030032008c14282870446186c0668073066243c4129876917c60b34326843905ad0066135823f0ca2076a004c179001200aa007c013001e049400c81a9081a03c42a5801b009900260ef81d300123af2026c03712d20a1c0d483a70aa206cc43788670bfe1864430886d271a426c3fd402b80560b240e284c91e9500ae77d84c91bf9006e00c8013035210341d3800f042a006c011823f070a075c8df401b8032004c0d4840d074e003c0b8807501e200dc0418869050a0a1c124824b049a186c04280030bc600ac0ef8283018e006a015c08310d209ec052801b819a08942a840198026003c0928083006e10941f7802b00ba01f4008801b006a02b405385c50ba20fe40468467054200641428287103e09340fd8a07062a021c04c87530eb601343be819b0e76166c7118599036a2c9a015c013001e04941e680a70056077c0e98ebd07ae3aea015c3f9038a3d2c1e78f44801f00dc15a81a9011610fc0158287169e0d4418d8319001e0ad40d48037050e01fc142824b049e022c21b82f5031a015c17e80a90e2a3b440b189ed08fe032a054c3ef04d60ad4233853910dd015e257820103d900ae01b81b9004308c4a0c400f856a06a4045843f001e00dc0ea83e107ba327462d89c5041206e41438b4f06a20d641b58037056a06a40ea83e107ba32744e281b9050e01fc07089bb011610dc09e82f510d20e2423b832317ca00a4123803f0195004e0098021005602a40718a8700ae17947724057818600dc00980e3074e2a1c01580a9004206a417a8599010a107402b84510b0a45ca061c01301c60e9c1d28a87005602a401081a901f6021406184b70aaa0e241e884f7105903ee00981a907b2004c071802b01522a1c01085e5035203ec088861900ad04460d49111024103ee00985e501c62a1c01580a9004206a407d91110ad603ca07dc02b05ea08443fe8013005602a40718a870bca008407940e3802600ac0d48271075502a61fd8241075500ae00981a90152008401580e301f6030e0618057850e015a07dc28703520ef41fe802f065600148b9896881c7082c00940a9802606a41ec80130056008414380a901870e642aa40a990a60732015c013015200ac2eb8b13018500ae0548021002606a41de802b00be1fdc002917312d2089c5c28554805702a4015801281c30abc4ee8d7081532a1c00983fb05ea06a405480a3074e10f407080e281e7083c3bd40e3804245cc77240e187124dec1e2811b14ed021617a8599162606b2010c013010a0082061c1a908c1019e17a8066810b06a417a85d707f616c42cc8067883a411416285768043019c00981a9077a030c02f83fd00664fac0029173051a0f442c681a5010a0084a028263009e02f2061c01303520c2406183a70752333c46c87750aa1019e0338012810b088410f83f480cf00dc0d485490aaa09c42918399105a0a4c0338309199e04e422a82b10231019e02f93ea8027004ca098085006e019c1ca80e107960f24921882d001a16340d28ef9055903860e48084818b0bd40ca4067810a019c8cd80132826333c17a8f0f001a099c851890d0c7903062cc8a07034902160098067008a466ca098ccf06120a1c10f846d079649ac1e49243001a1b342c681a7224a05a483c83268027) (ReplayFast.packedGroup 6 0x7681d8f191a8a37741048028803301148934013802205d4016800502ae47840a681f514ea11a4363401180220ef400284c9002621a2008c0110026006200dc0371059004e3de84e08023004400690f880230044a108005002615f400cc869093a0d9a009d223284210dc016904128b20e2414b8477003a1adc7eb8b968023120428482f5095e5162002cb1f163a08ac71a800f0352001471c80111c62175c87c885328b2003463c8389033231f41f694211c4d00461158e35001e06a400883e118f100461158e35001e06a40088083036100461158e350056003a002c22b1c6a003c0d48af907ba0f1c7138e3118f216dc002807a801f387c007882d02ba37c2007c22b1c6a00640088c79080e389c0098e39027a049400740118026004471c40198456120471a4013845638d40ec822b1c6a120463c82bf045638d41ff8e31002638fc3608e4109c2131c4344013845638d4202846b1c4d00460f48e1e801f068c6c54009802200bc1da40078c4e083c1ca82cc800711ec4344001801e006c0048001002600640d482b50bda008c314802100a60bd40018f751eda3dbc5cd863d223e03e422e81e11aea0734044825d023a115400390ff142e018402b4003801e000c4308305105900260008013003206a415a8a610dba17b402985af04ea003c0018285050e281c042824f04a6197c1118009019200cc01a83d5106a1b1417f82c3106100d608b830506063c044bb4033803206a40008013056a17b402985af001e0a1c04280ab0ade008c4308aa901ad008e0108001002600640d482b504ea003c00182f5120e22ec46b827d060a17b4011911f01f200cc14380ab0862215a019c0010042000c483800f11760c1413e853680470004009801903520ad42f68a610042000c483800f11760c1413e827511ae014c1d485af140e03041438885032e227c1df88e10a6613f2010c55d0033000c0078019002600040198023105a127412b83e510d20ae4010827d116900ce038882c8047040424e8559068220b401183050c5222ea011cccb07b63332010c0130002006424e82b9001e00842d7853b0be2176410e828505d20a1a010c001002611b40f94019800620b4007802d0026000c0008019056a022c21f84410046008421b8071011e11dc0a54023850e50640dc402181160ad429d8b4f06a2042c06e83ef048e0f846e94019801e000400980190046022c21f8441004214ec0198285050e10bc00a40338042006400080130046022c21b8441087e003c0dc81312831008600c80010026008c0458437088210fc00782f5006a0ec45c781b915ce0082011c019001e0004001801305ea12740808023045e21a401a80330bb200e4a02813703e604d451c8441086e2afc57381cc8073098c515801b026d00d6142828716e60052011c00f004641241434033820200ca011c101000200640098023006717c48ec85af0735008e2ec81510bb214ec0e64019801e00040098053056a008ca10803f17f60a1c00c40238002004c15a80530b5e17c42ec800f045e0064142828716e608d200cc0010026003c00d8046801f082c17a81b700060812004c00100060bd40b7852d013a083c2ff8a4108a2087c28d4001800600240098001010200ac20683a510d211cc41640018002000c00c802b03f2002417a833f06da4e548e982a7105900261c4800300450006001802b05ea1334001935b0006003c040802b001200640008033089e013c143403385ea47dc1d94001800600640078081005609fc1b78271075615d401793590b5602ec0009201069a4b3c3d5831106c60842004c013001e000c9ca91d30056020420680f124020e9c434800915460362003c00708aa40cc08e400f806600d40098003001e00ac040920100f21fbc1d3826300b62e1c0678869008200e409b404184c621a4077803983ee45aa019c0130006003c015840d00060202007c02b0032003a015c1a9010100662048080801f0064007802b04c624dc2ec8373024d00ae28685770a3e008e2aa808080330bd42d58b85089e14343fb805d04c617bc2378336801f2e1c0df40038026000c00781a9003210340338a608033003c0d48003002616f40208455023a0d4402681f10032021401182b5024a01d40b88c1d282e00ac01986fd0bb60b0413183290a3e15ca019c11d08aa0d44015800720ea00dc019825321e2179a015c037050a00aa011c0030b7a04740078019035217b40424019801e157400c800f0352004c00185bd11b200dca028023056a010431e80728033000c08e821b0b7a2364026845505ea003c0d48007006e004c1af801926be4ca49b18265056a2e1c00d80568033000c2de88d9001e06a401b8013003200cc15a401986ee0c84001800708aa04741af804d03e2010417a800f035200dc09e80130812006c02b8a4f0cd6098c4348ec50b42006401c8f7703a23cba02bc05710d222c409b40578b920772026c00f074a000c08e8455008216f40d4800700261ccc05f819d03de013415a806300ae145c05e908500d6197c032825d00e717b406040658396059c03284bf14922eec526406b83de0bd422882330a5a094415b940680af003c0d48003023a013400982b5009f17b4589404d85ea003c0d48003006e01d46a890eb08a2173c019c023003709f4430400f8006004c007933b0036)) (q (ReplayFast.packedGroup 6 0x940088023000e00442aa8b6710b2217442f82f315e900960088867271a208482c885d160e15bc436402386f220ec107882b01b620c2000c0010005006e45488428003309400040198032004400d886f003b217457b88588033006c008886f0032119c1df886d2612216200dc01d0022007c824801a8043217419a867a803f41241a1401d860a004200dc0070aaa004443782570035000e00385550005006e42883a305950066003804a802f0bd40a7401387d60dac1f484d080230014430400f8f32003a006c0830141002e0738b66801321841b2886e800b001c0c38495000e061c005801b0abe00dc00280430019001600d8139001200dc64d8004801b0424489806c80170dc400380c4801300dc4168007030e002435b81550b02157c01b800b00a202042f885d70572042c22c400b8012061c35b81550016010c006835308f2214c22c400d830e002435b815507fe0b92005c4e1069e0ffc26e4009800e061c00d800b00120034003800b0036061c2af8037016602bc92c82030fee047c0a2400d830e4bc4003800b0036061c2af800d0022188404a87090a61004600381870abe00dc9ec8410801b002c002c01b030e0012005c03708ea006c09c8007006e28e40c3855f05a2041405a40098ae60032003c0090022061c01b836d00160e04993800680170e24004801b002600dc09a801100160a2a009c00900220f640c3800b0712006c01b82611726001c14582d102ba006406e8dca8017005c10c8389001200dc0c3800b2482120c5c9824f01d60b4423a838c801700240c3801b0026002c2a483e480170e241b68ec5001208640c39259002e428c00980e903fe46dc178800a802f002410c836f069a1392009c38910d100461c488690012006c1f2801305fa002400d8017003a05ec02c80110e6d0076004801b006e010c00c4017801211cc00d401387b20022007c16d0a86106400984c50fb100261c480090076210c1b6886f10c24e34414874706ca003c43683bf145a2172007c86106da21bc9c6882120b23b8c337809310ca20a43a383650672147413e837d05f200040c7885e8013005c004800f0712144c28e801d23fa16dc2008b450655007600b8009001e20b41c484f90712007436886cd05fa49ac48b839d055100760a284b506120bf40364017801e20b41c485d710a60f4403482288013003c4168389001200841078017003a28e40189180802f002400b8021001e20b41c48139071e04241e890d7003d0086007882d0712037c07f80ed026608a400ec05f00f1005e004800f073220b41c4801701be03b4099822923fa214c2db840100be18bc31282ed073a04540f140178012003c416838910d2083c00b8a39016a11d409c401783020e641c491fd10a610048c0802505761e12004c82d0012083c08591810012005c0078399071228e4034924307a216542c685ed0d2e0d5c1a584011d5603ca004c82d003a04e4007805f001201e200ec017001e0e64416838906da2cf49e3916107a248d41e580bd0b2a163434b835725924cbc858834b0b8e10041318298802f003c1c48017003a2cf41e890d70796007e2f686cc803b003c41683890a262d840c1801d028a47f442985b7080218bc366401d8712147409a8023031e000200bc00f073220b41c4820f0216460451c806924860f4423a858d0bda069c3bd400f802e0e24434800f003a007c00b800f105a0e24434802106960cbc3619181081a03c415a838910d2236c1ce851300f24e54084880320922f2414383868043005c007838910d20d2c19786c305cd007e00b800f071221a400f851d065e236c1a586bf0d860e749b382e6803f005c007838910d2007617e8128802f003c00b82fd003a20b200cc3890a3a15e409c8407025d005e00b800f105a0d2c00f86c500320ad200fc38910d2147425d8afd0cc60e749b383e4802f005c1c48a39016a20b409c8019871211d200bc38908ea003c00b8021071228e400f801916de0ad41c481350a3a0d2c2bf86c5052a000200cc2fd03520064a2486d0803f003c00b8021105a007c207402387122e52010c389147204bc087942101f9005e1c48205071214740108afd26e6005a010c275073a003c4168663003f0bf400ec38902b1003e4168389041e007400f82fd035200840078a390046009ca22802915e62e4408386d08053003c1c4882d041e007c17e801d035200840118027147208f48b440278a262d841c88709021a378a011c3bf09722ce2007c01d003e06a417e800e8043083c00f82fd003a06a400b800f905a052400740178712144c51c8afd23a6005c058401f841e20b40ae8389003e056c02a8dc515fa333200fc39d209221841b6886f15ea216200ec82d0712052a008c4ad0022073a00cc4052231004e20c8aa080230044200834a801b11140064005800a004c0a181471b35004e09f8e80802300340138081001b003420b84910022004c81780491a0d004e1e3838b19f90046a2c83890a9e0cdc17a9118801b0044006801303ea0f1c1f090188027004c0ba802d08d1004e53a83c718750036009801102ea001401084cb10d20e2427084df2332124c29d8a6f013e007c00c863f001a466c787801d05d6341a00ec3c71e32071c7af40198042132c0ba80190039008668a83c72079007600e83c71a26328c63682d90051) (q (ReplayFast.packedGroup 3 0x212c1b082fb2545000e22f800280130a3c437886d00022a7c4324003a71a215a000c01710de000c00883790002083c00d4001800e000422d886f000200441bc800900164e344148747104a1d0c4118741104241642b38629093200b41f5886d00de0cec08980f710d20dac00984630d3a1a6c285841b0dce46bc3018a2d0b15002e0038184800721bc000801100062bcc0068ae100150036008801f0039002e42c801507020084180885c800720b405b803a80030044001886f003200040128023001620ec418938d104241642b48b07107d002e00883790ae2034c01e800d0172002c441887d01aa04ac18788748047) (ReplayFast.packedGroup 2 0x28861000e000417b8357068d0006001882d000201fc1cf88588003210c000886510da2e2c407905516a60004432886d171620640048a7910b5002608188690da6000443285650c4e158c0074003800221944368b8b10361d1c001818b08ad000e000886500122aa442a8b8b101e206c82a87470006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31205 : (runProg 6 (evenMask 217) (s31205,get4 s31205 0) p31205).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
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
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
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
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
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
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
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
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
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
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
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
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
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
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3981 := (m.poolC true [7, 14] [16] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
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
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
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
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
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
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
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
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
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
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6473 := (m.poolC false [23, 53] [12] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6481 := (m.poolC false [23, 57] [12] 0 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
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
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6529 := (m.poolC false [27, 63] [12] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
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
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [12] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 58] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h8 h15 h20 h39 h44 h56 h64 h72 h79 h80 h84 h92 h103 h108 h120 h124
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u17 := (R (R (R (R Z3981 u8 8) u15 15) u72 72) u79 79)
  have u81 := (R (R (R (R Z3982 u8 8) u15 15) u72 72) u79 79)
  have u33 := (R (R (R (R Z3983 u8 8) u15 15) u72 72) u79 79)
  have u97 := (R (R (R (R Z3984 u8 8) u15 15) u72 72) u79 79)
  have good : Claims4 f s31205 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3854,Z7761,(R u1 Z3 1)⟩,⟨Z1107,Z5620,Z1107,Z1107⟩,⟨Z1851,Z6562,Z1851,Z1851⟩,⟨(R u56 Z2736 56),(R Z7319 u64 64),(R u56 Z2736 56),(R u56 Z2736 56)⟩⟩,⟨⟨(R (R Z192 u72 72) u84 84),(R (R Z4808 u8 8) u72 72),(R (R Z192 u72 72) u84 84),(R (R Z192 u72 72) u84 84)⟩,⟨(R (R (R Z1250 u72 72) u84 84) u120 120),Z6050,(R (R (R Z1250 u72 72) u84 84) u120 120),(R (R (R Z1250 u72 72) u84 84) u120 120)⟩,⟨(R (R (R Z2079 u72 72) u103 103) u120 120),(R Z6783 u80 80),(R (R (R Z2079 u72 72) u103 103) u120 120),(R (R (R Z2079 u72 72) u103 103) u120 120)⟩,⟨(R u124 Z2975 124),(R (R (R Z7443 u64 64) u80 80) u92 92),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z503,(R (R Z4931 u15 15) u79 79),Z503,Z503⟩,⟨Z1425,Z6244,Z1425,Z1425⟩,⟨(R (R u44 Z2266 44) u60 60),Z6870,(R (R u44 Z2266 44) u60 60),(R (R u44 Z2266 44) u60 60)⟩,⟨(R Z3235 u64 64),Z7536,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R Z718 u80 80),(R (R Z5242 u15 15) u79 79),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R Z1630 u64 64),Z6416,(R Z1630 u64 64),(R Z1630 u64 64)⟩,⟨(R (R Z2486 u80 80) u108 108),(R Z7136 u64 64),(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩,⟨Z3498,Z7647,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3882,(R Z7790 u64 64),(R u1 Z39 1)⟩,⟨Z1134,Z5732,Z1134,Z1134⟩,⟨(R u109 Z1917 109),Z6610,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R Z2784 u120 120),Z7353,(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨Z282,(R (R Z4838 u8 8) u72 72),Z282,Z282⟩,⟨Z1321,Z6088,Z1321,Z1321⟩,⟨(R u44 Z2150 44),Z6803,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R Z3022 u60 60),(R Z7466 u80 80),(R Z3022 u60 60),(R Z3022 u60 60)⟩⟩,⟨⟨(R Z538 u15 15),(R (R Z5059 u15 15) u79 79),(R Z538 u15 15),(R Z538 u15 15)⟩,⟨(R u93 Z1491 93),(R Z6294 u80 80),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2320 109),Z6947,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3300,(R Z7565 u64 64),Z3300,Z3300⟩⟩,⟨⟨(R (R Z930 u81 81) u84 84),(R (R Z5275 u15 15) u79 79),(R (R Z930 u81 81) u84 84),(R (R Z930 u81 81) u84 84)⟩,⟨(R Z1736 u33 33),Z6456,(R Z1736 u33 33),(R Z1736 u33 33)⟩,⟨(R u49 Z2527 49),Z7206,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3618,Z7673,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4750 u8 8) u72 72),Z7844,(R u65 Z71 65)⟩,⟨Z1167,(R Z5970 u80 80),Z1167,Z1167⟩,⟨Z1963,Z6678,Z1963,Z1963⟩,⟨(R u56 Z2841 56),(R Z7397 u64 64),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨(R (R (R Z351 u72 72) u79 79) u103 103),(R (R Z4862 u8 8) u72 72),(R (R (R Z351 u72 72) u79 79) u103 103),(R (R (R Z351 u72 72) u79 79) u103 103)⟩,⟨(R Z1356 u92 92),Z6136,(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R Z2188 u108 108),Z6824,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u124 Z3080 124),Z7495,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨Z567,Z5118,Z567,Z567⟩,⟨(R u29 Z1507 29),(R Z6340 u80 80),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2337 45),Z6995,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3333,(R (R Z7587 u64 64) u92 92),Z3333,Z3333⟩⟩,⟨⟨(R Z988 u81 81),Z5436,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨(R Z1789 u33 33),Z6488,(R Z1789 u33 33),(R Z1789 u33 33)⟩,⟨Z2575,(R Z7238 u92 92),Z2575,Z2575⟩,⟨Z3675,(R Z7703 u92 92),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R (R (R Z4773 u8 8) u15 15) u72 72) u79 79),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1196,Z6006,Z1196,Z1196⟩,⟨(R u39 Z1996 39),Z6748,(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R u49 Z2895 49),(R (R Z7422 u64 64) u80 80),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z482,(R (R Z4903 u8 8) u72 72),Z482,Z482⟩,⟨Z1404,Z6188,Z1404,Z1404⟩,⟨(R Z2239 u108 108),Z6843,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R Z3179 u64 64),(R Z7513 u92 92),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z593,(R (R Z5216 u15 15) u79 79),Z593,Z593⟩,⟨(R u29 Z1554 29),Z6372,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2385 45),(R Z7084 u92 92),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3413,Z7625,Z3413,Z3413⟩⟩,⟨⟨(R u20 Z1005 20),Z5566,(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨(R u44 Z1826 44),(R Z6528 u92 92),(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R u113 Z2615 113),Z7285,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3759,Z7733,Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3861,Z7770,(R u1 Z12 1)⟩,⟨Z1114,Z5636,Z1114,Z1114⟩,⟨Z1860,Z6578,Z1860,Z1860⟩,⟨(R u56 Z2750 56),(R Z7331 u64 64),(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4814 u8 8) u72 72),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1254,(R Z6058 u92 92),Z1254,Z1254⟩,⟨Z2083,(R Z6788 u80 80),Z2083,Z2083⟩,⟨(R u124 Z2984 124),(R Z7450 u80 80),(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨Z507,Z4981,Z507,Z507⟩,⟨(R u29 Z1468 29),(R Z6252 u92 92),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2298 45),Z6875,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3246,Z7542,Z3246,Z3246⟩⟩,⟨⟨Z722,(R (R Z5251 u15 15) u79 79),Z722,Z722⟩,⟨Z1647,Z6428,Z1647,Z1647⟩,⟨(R u49 Z2496 49),(R Z7177 u92 92),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3528,Z7652,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3886,(R Z7795 u64 64),(R u1 Z43 1)⟩,⟨Z1138,Z5754,Z1138,Z1138⟩,⟨Z1937,Z6620,Z1937,Z1937⟩,⟨(R u56 (R u39 Z2795 39) 56),Z7362,(R u56 (R u39 Z2795 39) 56),(R u56 (R u39 Z2795 39) 56)⟩⟩,⟨⟨Z292,(R (R Z4843 u8 8) u72 72),Z292,Z292⟩,⟨Z1328,Z6102,Z1328,Z1328⟩,⟨Z2161,Z6808,Z2161,Z2161⟩,⟨(R u124 Z3028 124),(R (R Z7478 u64 64) u80 80),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨Z547,(R (R Z5064 u15 15) u79 79),Z547,Z547⟩,⟨(R u93 Z1495 93),(R Z6302 u80 80),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2324 109),Z6954,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u124 Z3309 124),Z7570,(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩,⟨⟨(R Z934 u81 81),(R (R Z5292 u15 15) u79 79),(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1751,Z6464,Z1751,Z1751⟩,⟨(R u49 Z2532 49),(R Z7214 u64 64),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3633,(R Z7681 u64 64),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4755 u8 8) u72 72),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1175,Z5978,Z1175,Z1175⟩,⟨Z1969,Z6683,Z1969,Z1969⟩,⟨(R u56 Z2847 56),(R Z7401 u80 80),(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4869 u8 8) u72 72),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1360,Z6148,Z1360,Z1360⟩,⟨(R u44 Z2198 44),(R Z6829 u92 92),(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R u124 (R Z3100 u92 92) 124),(R Z7500 u64 64),(R u124 (R Z3100 u92 92) 124),(R u124 (R Z3100 u92 92) 124)⟩⟩,⟨⟨(R u44 Z572 44),Z5125,(R u44 Z572 44),(R u44 Z572 44)⟩,⟨(R u93 Z1527 93),(R (R Z6348 u64 64) u80 80),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2357 109),Z7029,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3341,(R Z7596 u64 64),Z3341,Z3341⟩⟩,⟨⟨(R u20 Z993 20),Z5447,(R u20 Z993 20),(R u20 Z993 20)⟩,⟨(R (R Z1812 u97 97) u103 103),(R Z6498 u92 92),(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,⟨(R u49 Z2587 49),(R Z7243 u92 92),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3710,(R Z7708 u92 92),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R (R (R Z4778 u8 8) u15 15) u72 72) u79 79),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1200,Z6014,Z1200,Z1200⟩,⟨(R u39 Z2031 39),Z6758,(R u39 Z2031 39),(R u39 Z2031 39)⟩,⟨(R u113 Z2933 113),(R Z7426 u80 80),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z488,Z4909,Z488,Z488⟩,⟨(R Z1408 u92 92),Z6204,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u44 Z2244 44),Z6848,(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨Z3183,(R Z7518 u92 92),Z3183,Z3183⟩⟩,⟨⟨(R (R (R Z616 u80 80) u92 92) u108 108),(R (R Z5225 u15 15) u79 79),(R (R (R Z616 u80 80) u92 92) u108 108),(R (R (R Z616 u80 80) u92 92) u108 108)⟩,⟨(R u29 Z1566 29),Z6384,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u109 Z2409 109),Z7089,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3427,(R Z7632 u64 64),Z3427,Z3427⟩⟩,⟨⟨(R u20 Z1009 20),Z5591,(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨Z1831,(R (R Z6532 u64 64) u92 92),Z1831,Z1831⟩,⟨Z2628,(R Z7298 u80 80),Z2628,Z2628⟩,⟨Z3765,Z7738,Z3765,Z3765⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3874,(R Z7775 u64 64),(R u65 Z21 65)⟩,⟨Z1119,Z5656,Z1119,Z1119⟩,⟨(R Z1868 u108 108),Z6586,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2770,(R Z7343 u92 92),Z2770,Z2770⟩⟩,⟨⟨Z247,(R (R Z4821 u8 8) u72 72),Z247,Z247⟩,⟨(R u93 Z1287 93),Z6068,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u109 Z2116 109),Z6793,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u124 Z2988 124),(R Z7456 u80 80),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨Z511,Z5014,Z511,Z511⟩,⟨(R u29 Z1483 29),Z6272,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2312 45),(R Z6880 u64 64),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3260,Z7552,Z3260,Z3260⟩⟩,⟨⟨Z796,(R (R Z5258 u15 15) u79 79),Z796,Z796⟩,⟨(R Z1656 u80 80),Z6436,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u113 Z2508 113),(R (R Z7191 u80 80) u92 92),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3575,Z7657,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4738 u8 8) u72 72),Z7809,(R u65 Z63 65)⟩,⟨Z1144,Z5842,Z1144,Z1144⟩,⟨Z1947,Z6656,Z1947,Z1947⟩,⟨(R u39 Z2807 39),(R Z7369 u64 64),(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨(R Z296 u72 72),(R (R Z4849 u8 8) u72 72),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1341,Z6120,Z1341,Z1341⟩,⟨Z2179,Z6813,Z2179,Z2179⟩,⟨(R u124 Z3032 124),(R (R Z7485 u64 64) u80 80),(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨(R Z559 u79 79),(R (R Z5071 u15 15) u79 79),(R Z559 u79 79),(R Z559 u79 79)⟩,⟨(R u93 Z1499 93),(R Z6310 u80 80),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨Z2329,Z6973,Z2329,Z2329⟩,⟨Z3319,(R Z7577 u64 64),Z3319,Z3319⟩⟩,⟨⟨(R Z962 u17 17),(R (R Z5301 u15 15) u79 79),(R Z962 u17 17),(R Z962 u17 17)⟩,⟨Z1756,Z6474,Z1756,Z1756⟩,⟨(R u113 Z2552 113),(R Z7227 u92 92),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3641,(R Z7689 u92 92),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4761 u8 8) u72 72),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1182,(R Z5986 u92 92),Z1182,Z1182⟩,⟨Z1974,Z6692,Z1974,Z1974⟩,⟨(R u56 Z2856 56),(R Z7409 u80 80),(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4875 u8 8) u72 72),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1370,Z6156,Z1370,Z1370⟩,⟨Z2215,(R Z6834 u92 92),Z2215,Z2215⟩,⟨(R u124 (R (R Z3104 u92 92) u108 108) 124),Z7504,(R u124 (R (R Z3104 u92 92) u108 108) 124),(R u124 (R (R Z3104 u92 92) u108 108) 124)⟩⟩,⟨⟨Z577,Z5172,Z577,Z577⟩,⟨(R u93 Z1531 93),Z6356,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2361 109),Z7054,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3359,Z7602,Z3359,Z3359⟩⟩,⟨⟨(R u20 Z997 20),Z5466,(R u20 Z997 20),(R u20 Z997 20)⟩,⟨(R (R Z1817 u97 97) u103 103),(R Z6510 u92 92),(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,⟨(R u49 Z2591 49),Z7251,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3729,(R (R Z7722 u64 64) u92 92),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),(R (R Z4799 u8 8) u72 72),(R u20 Z161 20),(R u20 Z161 20)⟩,⟨(R u20 Z1206 20),Z6022,(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨(R u56 (R u39 Z2036 39) 56),(R Z6768 u92 92),(R u56 (R u39 Z2036 39) 56),(R u56 (R u39 Z2036 39) 56)⟩,⟨Z2952,(R (R Z7433 u64 64) u80 80),Z2952,Z2952⟩⟩,⟨⟨Z495,(R (R Z4922 u15 15) u79 79),Z495,Z495⟩,⟨Z1412,Z6216,Z1412,Z1412⟩,⟨(R u44 Z2251 44),Z6853,(R u44 Z2251 44),(R u44 Z2251 44)⟩,⟨Z3205,Z7523,Z3205,Z3205⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z5233 u15 15) u79 79),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1583 93),(R Z6400 u64 64),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u44 Z2440 44),(R Z7094 u64 64),(R u44 Z2440 44),(R u44 Z2440 44)⟩,⟨Z3455,(R Z7637 u92 92),Z3455,Z3455⟩⟩,⟨⟨(R u93 Z1076 93),Z5598,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u44 Z1836 44),Z6540,(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨(R (R Z2677 u84 84) u120 120),(R (R Z7306 u64 64) u80 80),(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩,⟨Z3826,Z7743,Z3826,Z3826⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z3878,(R Z7786 u64 64),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z1125,Z5715,Z1125,Z1125⟩,⟨(R u45 (R u39 Z1873 39) 45),Z6596,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨Z2780,(R Z7349 u92 92),Z2780,Z2780⟩⟩,⟨⟨(R Z270 u8 8),(R (R Z4831 u8 8) u72 72),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R Z1304 u81 81),Z6080,(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨Z2136,Z6797,Z2136,Z2136⟩,⟨Z2999,(R Z7462 u80 80),Z2999,Z2999⟩⟩,⟨⟨(R Z534 u15 15),Z5036,(R Z534 u15 15),(R Z534 u15 15)⟩,⟨(R u93 Z1487 93),Z6282,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2316 109),Z6907,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3293,(R Z7556 u64 64),Z3293,Z3293⟩⟩,⟨⟨(R u20 Z895 20),(R (R Z5263 u15 15) u79 79),(R u20 Z895 20),(R u20 Z895 20)⟩,⟨Z1723,(R Z6448 u64 64),Z1723,Z1723⟩,⟨(R u113 (R (R Z2521 u81 81) u97 97) 113),(R Z7200 u80 80),(R u113 (R (R Z2521 u81 81) u97 97) 113),(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩,⟨Z3613,Z7662,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4742 u8 8) u72 72),Z7835,(R u65 Z67 65)⟩,⟨Z1148,Z5962,Z1148,Z1148⟩,⟨Z1954,Z6668,Z1954,Z1954⟩,⟨(R Z2835 u120 120),(R Z7387 u64 64),(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨(R (R Z321 u8 8) u15 15),(R (R Z4857 u8 8) u72 72),(R (R Z321 u8 8) u15 15),(R (R Z321 u8 8) u15 15)⟩,⟨Z1351,(R Z6128 u92 92),Z1351,Z1351⟩,⟨(R Z2184 u108 108),Z6819,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z3038,(R Z7490 u92 92),Z3038,Z3038⟩⟩,⟨⟨(R Z563 u79 79),Z5093,(R Z563 u79 79),(R Z563 u79 79)⟩,⟨(R u29 Z1503 29),(R Z6326 u80 80),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2333 45),(R Z6983 u92 92),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3324,(R Z7582 u92 92),Z3324,Z3324⟩⟩,⟨⟨(R (R Z983 u81 81) u84 84),(R (R Z5312 u15 15) u79 79),(R (R Z983 u81 81) u84 84),(R (R Z983 u81 81) u84 84)⟩,⟨(R Z1762 u97 97),Z6481,(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨(R u113 Z2556 113),Z7232,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3647,(R Z7699 u92 92),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R (R (R Z4769 u8 8) u15 15) u72 72) u79 79),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1192,Z5994,Z1192,Z1192⟩,⟨(R u39 Z1982 39),Z6704,(R u39 Z1982 39),(R u39 Z1982 39)⟩,⟨(R (R u56 Z2864 56) u64 64),(R Z7414 u80 80),(R (R u56 Z2864 56) u64 64),(R (R u56 Z2864 56) u64 64)⟩⟩,⟨⟨Z471,(R (R Z4889 u8 8) u72 72),Z471,Z471⟩,⟨Z1400,Z6180,Z1400,Z1400⟩,⟨Z2235,(R (R Z6838 u64 64) u92 92),Z2235,Z2235⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7509,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u44 Z581 44),(R (R Z5211 u15 15) u79 79),(R u44 Z581 44),(R u44 Z581 44)⟩,⟨(R u93 Z1535 93),Z6364,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2365 109),(R Z7080 u80 80),(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3376,Z7618,Z3376,Z3376⟩⟩,⟨⟨(R u20 Z1001 20),Z5514,(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨Z1821,(R Z6518 u92 92),Z1821,Z1821⟩,⟨(R u113 Z2605 113),Z7267,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3735,(R (R Z7726 u64 64) u92 92),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u84 84),(R (R Z4803 u8 8) u72 72),(R (R Z188 u72 72) u84 84),(R (R Z188 u72 72) u84 84)⟩,⟨(R u56 (R u20 Z1214 20) 56),Z6030,(R u56 (R u20 Z1214 20) 56),(R u56 (R u20 Z1214 20) 56)⟩,⟨(R u56 Z2047 56),(R Z6778 u64 64),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R Z2969 u60 60),(R (R Z7438 u80 80) u92 92),(R Z2969 u60 60),(R Z2969 u60 60)⟩⟩,⟨⟨Z499,(R (R Z4926 u15 15) u79 79),Z499,Z499⟩,⟨(R u20 Z1418 20),(R Z6230 u64 64),(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨(R u44 Z2260 44),Z6859,(R u44 Z2260 44),(R u44 Z2260 44)⟩,⟨Z3209,Z7531,Z3209,Z3209⟩⟩,⟨⟨Z694,(R (R Z5237 u15 15) u79 79),Z694,Z694⟩,⟨Z1606,(R Z6408 u92 92),Z1606,Z1606⟩,⟨Z2475,(R Z7119 u92 92),Z2475,Z2475⟩,⟨Z3489,(R (R Z7642 u64 64) u92 92),Z3489,Z3489⟩⟩,⟨⟨(R u93 Z1088 93),Z5603,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1845,Z6552,Z1845,Z1845⟩,⟨(R u113 Z2719 113),Z7311,(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3843,Z7755,Z3843,Z3843⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3855,(R Z7762 u64 64),(R u1 Z4 1)⟩,⟨Z1108,Z5623,Z1108,Z1108⟩,⟨Z1854,(R Z6568 u64 64),Z1854,Z1854⟩,⟨(R u56 Z2745 56),(R Z7321 u92 92),(R u56 Z2745 56),(R u56 Z2745 56)⟩⟩,⟨⟨(R (R Z193 u72 72) u84 84),(R (R Z4811 u8 8) u72 72),(R (R Z193 u72 72) u84 84),(R (R Z193 u72 72) u84 84)⟩,⟨(R (R Z1251 u72 72) u120 120),Z6052,(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨(R (R (R Z2080 u72 72) u103 103) u120 120),(R Z6784 u80 80),(R (R (R Z2080 u72 72) u103 103) u120 120),(R (R (R Z2080 u72 72) u103 103) u120 120)⟩,⟨(R u124 Z2976 124),(R Z7444 u80 80),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z504,(R (R Z4932 u15 15) u79 79),Z504,Z504⟩,⟨(R u20 Z1427 20),Z6246,(R u20 Z1427 20),(R u20 Z1427 20)⟩,⟨(R (R u44 Z2267 44) u60 60),Z6871,(R (R u44 Z2267 44) u60 60),(R (R u44 Z2267 44) u60 60)⟩,⟨Z3237,Z7537,Z3237,Z3237⟩⟩,⟨⟨(R Z719 u80 80),(R (R Z5245 u15 15) u79 79),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R Z1631 u64 64),Z6418,(R Z1631 u64 64),(R Z1631 u64 64)⟩,⟨(R (R Z2487 u80 80) u108 108),Z7139,(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩,⟨Z3503,Z7648,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3883,Z7792,(R u1 Z40 1)⟩,⟨Z1135,Z5736,Z1135,Z1135⟩,⟨(R (R Z1920 u97 97) u103 103),Z6612,(R (R Z1920 u97 97) u103 103),(R (R Z1920 u97 97) u103 103)⟩,⟨Z2785,Z7356,Z2785,Z2785⟩⟩,⟨⟨Z283,(R (R Z4839 u8 8) u72 72),Z283,Z283⟩,⟨Z1322,Z6090,Z1322,Z1322⟩,⟨(R u44 Z2151 44),(R Z6805 u64 64),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R Z3023 u60 60),(R (R Z7467 u64 64) u80 80),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z541,(R (R Z5060 u15 15) u79 79),Z541,Z541⟩,⟨(R u93 Z1492 93),(R Z6296 u80 80),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2321 109),Z6949,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u124 Z3302 124),(R Z7567 u92 92),(R u124 Z3302 124),(R u124 Z3302 124)⟩⟩,⟨⟨(R (R Z931 u81 81) u84 84),(R (R Z5276 u15 15) u79 79),(R (R Z931 u81 81) u84 84),(R (R Z931 u81 81) u84 84)⟩,⟨(R Z1737 u33 33),Z6458,(R Z1737 u33 33),(R Z1737 u33 33)⟩,⟨(R u49 Z2528 49),Z7207,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3619,(R Z7677 u64 64),Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z88,(R (R (R (R Z4751 u8 8) u15 15) u72 72) u79 79),Z7846,Z88⟩,⟨Z1170,(R Z5972 u80 80),Z1170,Z1170⟩,⟨Z1966,Z6680,Z1966,Z1966⟩,⟨(R u56 Z2843 56),(R Z7398 u80 80),(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),(R (R Z4863 u8 8) u72 72),(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,⟨(R Z1357 u92 92),Z6138,(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨Z2189,Z6826,Z2189,Z2189⟩,⟨(R u124 Z3083 124),Z7496,(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨Z568,Z5120,Z568,Z568⟩,⟨(R u29 Z1508 29),(R Z6342 u80 80),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2338 45),Z7003,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3335,Z7588,Z3335,Z3335⟩⟩,⟨⟨(R u20 Z990 20),Z5437,(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z1799,(R Z6490 u64 64),Z1799,Z1799⟩,⟨(R u49 Z2578 49),(R Z7239 u92 92),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3680,(R (R Z7704 u64 64) u92 92),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R (R (R Z4774 u8 8) u15 15) u72 72) u79 79),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1197,Z6008,Z1197,Z1197⟩,⟨(R u39 Z1998 39),(R Z6749 u80 80),(R u39 Z1998 39),(R u39 Z1998 39)⟩,⟨(R u113 Z2921 113),(R (R Z7423 u80 80) u92 92),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z483,(R (R Z4904 u15 15) u79 79),Z483,Z483⟩,⟨Z1405,(R Z6190 u92 92),Z1405,Z1405⟩,⟨(R Z2240 u108 108),Z6844,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R Z3180 u64 64),(R Z7514 u92 92),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R (R Z613 u80 80) u108 108),(R (R Z5220 u15 15) u79 79),(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R u29 Z1555 29),Z6378,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 (R u39 Z2393 39) 45),Z7085,(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,⟨Z3417,(R Z7626 u64 64),Z3417,Z3417⟩⟩,⟨⟨(R u20 Z1006 20),Z5579,(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨(R u44 Z1827 44),(R (R Z6529 u64 64) u92 92),(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R u113 Z2616 113),(R Z7286 u64 64),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3762,Z7735,Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3866,Z7771,(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨Z1116,Z5637,Z1116,Z1116⟩,⟨Z1863,Z6580,Z1863,Z1863⟩,⟨Z2754,(R Z7332 u92 92),Z2754,Z2754⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4815 u8 8) u72 72),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u29 Z1255 29),(R Z6060 u92 92),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u45 Z2084 45),(R Z6789 u80 80),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u124 Z2985 124),(R Z7451 u80 80),(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨Z508,Z4991,Z508,Z508⟩,⟨(R u29 Z1470 29),Z6254,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2299 45),Z6876,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3255,Z7543,Z3255,Z3255⟩⟩,⟨⟨Z789,(R (R Z5252 u15 15) u79 79),Z789,Z789⟩,⟨(R (R Z1653 u80 80) u92 92),Z6430,(R (R Z1653 u80 80) u92 92),(R (R Z1653 u80 80) u92 92)⟩,⟨(R u49 (R (R Z2505 u17 17) u33 33) 49),(R Z7187 u64 64),(R u49 (R (R Z2505 u17 17) u33 33) 49),(R u49 (R (R Z2505 u17 17) u33 33) 49)⟩,⟨Z3531,Z7654,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4733 u8 8) u72 72),(R Z7796 u64 64),(R u1 Z44 1)⟩,⟨Z1140,Z5768,Z1140,Z1140⟩,⟨Z1940,Z6624,Z1940,Z1940⟩,⟨(R u56 Z2796 56),Z7364,(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨Z293,(R (R Z4844 u8 8) u72 72),Z293,Z293⟩,⟨Z1329,Z6108,Z1329,Z1329⟩,⟨Z2170,Z6809,Z2170,Z2170⟩,⟨(R u124 Z3029 124),(R Z7481 u80 80),(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨Z548,(R (R Z5066 u15 15) u79 79),Z548,Z548⟩,⟨(R u93 Z1496 93),(R Z6304 u80 80),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2325 109),(R Z6958 u64 64),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R Z3314 u120 120),Z7572,(R Z3314 u120 120),(R Z3314 u120 120)⟩⟩,⟨⟨(R u20 Z941 20),(R (R Z5293 u15 15) u79 79),(R u20 Z941 20),(R u20 Z941 20)⟩,⟨Z1752,Z6470,Z1752,Z1752⟩,⟨(R u113 Z2549 113),Z7215,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3635,(R Z7684 u64 64),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4756 u8 8) u72 72),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1179,Z5980,Z1179,Z1179⟩,⟨Z1971,Z6684,Z1971,Z1971⟩,⟨(R u56 Z2850 56),(R Z7402 u80 80),(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4870 u8 8) u72 72),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1363,Z6150,Z1363,Z1363⟩,⟨(R u44 Z2199 44),(R Z6830 u92 92),(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨(R u124 (R (R Z3101 u92 92) u108 108) 124),(R Z7501 u92 92),(R u124 (R (R Z3101 u92 92) u108 108) 124),(R u124 (R (R Z3101 u92 92) u108 108) 124)⟩⟩,⟨⟨Z573,Z5126,Z573,Z573⟩,⟨(R u93 Z1528 93),Z6350,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2358 109),(R Z7030 u64 64),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3351,Z7599,Z3351,Z3351⟩⟩,⟨⟨(R u20 Z994 20),Z5457,(R u20 Z994 20),(R u20 Z994 20)⟩,⟨(R (R Z1813 u97 97) u103 103),(R Z6500 u92 92),(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,⟨(R u49 Z2588 49),(R Z7244 u92 92),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3719,(R (R Z7711 u64 64) u92 92),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R (R (R Z4779 u8 8) u15 15) u72 72) u79 79),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1201,Z6016,Z1201,Z1201⟩,⟨(R u39 Z2032 39),Z6759,(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨(R u113 Z2939 113),(R Z7428 u80 80),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z489,Z4914,Z489,Z489⟩,⟨(R Z1409 u92 92),Z6210,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u44 Z2246 44),Z6850,(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨Z3195,(R Z7519 u92 92),Z3195,Z3195⟩⟩,⟨⟨(R (R (R Z617 u80 80) u92 92) u108 108),(R (R Z5226 u15 15) u79 79),(R (R (R Z617 u80 80) u92 92) u108 108),(R (R (R Z617 u80 80) u92 92) u108 108)⟩,⟨(R u29 Z1568 29),Z6386,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u109 Z2411 109),Z7091,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3430,(R Z7633 u92 92),Z3430,Z3430⟩⟩,⟨⟨Z1042,Z5592,Z1042,Z1042⟩,⟨(R u44 Z1832 44),Z6534,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R u56 (R u20 Z2647 20) 56),(R Z7299 u80 80),(R u56 (R u20 Z2647 20) 56),(R u56 (R u20 Z2647 20) 56)⟩,⟨Z3767,Z7739,Z3767,Z3767⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3875,Z7782,(R u65 Z24 65)⟩,⟨Z1121,Z5657,Z1121,Z1121⟩,⟨(R Z1869 u108 108),Z6588,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨Z2777,(R Z7344 u92 92),Z2777,Z2777⟩⟩,⟨⟨Z256,(R (R Z4826 u8 8) u72 72),Z256,Z256⟩,⟨(R u93 Z1292 93),Z6070,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u109 Z2121 109),Z6794,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2990,(R Z7457 u80 80),Z2990,Z2990⟩⟩,⟨⟨Z512,Z5015,Z512,Z512⟩,⟨(R u93 Z1484 93),Z6274,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2313 109),(R Z6882 u64 64),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3261,Z7553,Z3261,Z3261⟩⟩,⟨⟨(R (R Z802 u8 8) u15 15),(R (R Z5259 u15 15) u79 79),(R (R Z802 u8 8) u15 15),(R (R Z802 u8 8) u15 15)⟩,⟨(R (R Z1657 u80 80) u92 92),Z6440,(R (R Z1657 u80 80) u92 92),(R (R Z1657 u80 80) u92 92)⟩,⟨(R u113 Z2511 113),(R Z7192 u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3585,Z7658,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4739 u8 8) u72 72),Z7810,(R u65 Z64 65)⟩,⟨Z1145,Z5954,Z1145,Z1145⟩,⟨Z1948,Z6658,Z1948,Z1948⟩,⟨Z2828,Z7375,Z2828,Z2828⟩⟩,⟨⟨(R Z297 u72 72),(R (R Z4850 u8 8) u72 72),(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1342,Z6122,Z1342,Z1342⟩,⟨Z2180,Z6815,Z2180,Z2180⟩,⟨(R u124 Z3033 124),(R Z7486 u80 80),(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨(R Z560 u79 79),(R (R Z5072 u15 15) u79 79),(R Z560 u79 79),(R Z560 u79 79)⟩,⟨Z1500,(R Z6312 u80 80),Z1500,Z1500⟩,⟨(R u45 Z2330 45),Z6976,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3320,(R Z7578 u92 92),Z3320,Z3320⟩⟩,⟨⟨Z979,(R (R Z5302 u15 15) u79 79),Z979,Z979⟩,⟨(R Z1759 u97 97),Z6476,(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R u113 Z2553 113),Z7228,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3642,(R Z7691 u92 92),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z4762 u8 8) u72 72),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1183,(R Z5988 u92 92),Z1183,Z1183⟩,⟨Z1975,Z6694,Z1975,Z1975⟩,⟨(R u56 Z2859 56),(R (R Z7410 u64 64) u80 80),(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨Z455,(R (R Z4884 u8 8) u72 72),Z455,Z455⟩,⟨Z1380,Z6162,Z1380,Z1380⟩,⟨Z2229,(R Z6835 u92 92),Z2229,Z2229⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7506,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u44 Z578 44),Z5176,(R u44 Z578 44),(R u44 Z578 44)⟩,⟨(R u93 Z1532 93),(R Z6358 u92 92),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2362 109),(R Z7057 u92 92),(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3372,Z7603,Z3372,Z3372⟩⟩,⟨⟨(R u20 Z998 20),Z5474,(R u20 Z998 20),(R u20 Z998 20)⟩,⟨Z1818,(R Z6512 u92 92),Z1818,Z1818⟩,⟨(R u113 Z2602 113),Z7259,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3730,(R Z7723 u92 92),Z3730,Z3730⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),(R (R Z4800 u8 8) u72 72),(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R u56 (R u20 Z1208 20) 56),Z6024,(R u56 (R u20 Z1208 20) 56),(R u56 (R u20 Z1208 20) 56)⟩,⟨(R u56 (R u39 Z2038 39) 56),Z6771,(R u56 (R u39 Z2038 39) 56),(R u56 (R u39 Z2038 39) 56)⟩,⟨Z2953,(R (R Z7434 u80 80) u92 92),Z2953,Z2953⟩⟩,⟨⟨Z496,(R (R Z4923 u15 15) u79 79),Z496,Z496⟩,⟨Z1414,Z6218,Z1414,Z1414⟩,⟨(R u44 Z2253 44),(R Z6855 u64 64),(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨Z3206,Z7525,Z3206,Z3206⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z5234 u15 15) u79 79),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1590 93),Z6402,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u44 Z2453 44),Z7098,(R u44 Z2453 44),(R u44 Z2453 44)⟩,⟨Z3456,(R Z7638 u92 92),Z3456,Z3456⟩⟩,⟨⟨(R u93 Z1077 93),Z5599,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1837,Z6546,Z1837,Z1837⟩,⟨Z2681,Z7307,Z2681,Z2681⟩,⟨Z3827,Z7746,Z3827,Z3827⟩⟩⟩⟩,⟨⟨⟨⟨Z35,Z3879,Z7787,Z35⟩,⟨Z1127,Z5718,Z1127,Z1127⟩,⟨(R u45 (R u39 Z1885 39) 45),(R Z6600 u64 64),(R u45 (R u39 Z1885 39) 45),(R u45 (R u39 Z1885 39) 45)⟩,⟨(R Z2781 u120 120),(R Z7350 u92 92),(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨Z272,(R (R Z4833 u8 8) u72 72),Z272,Z272⟩,⟨Z1307,Z6082,Z1307,Z1307⟩,⟨(R u44 Z2139 44),Z6798,(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨Z3011,(R Z7463 u80 80),Z3011,Z3011⟩⟩,⟨⟨(R Z535 u15 15),Z5037,(R Z535 u15 15),(R Z535 u15 15)⟩,⟨(R u93 Z1488 93),Z6284,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2317 109),Z6912,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3294,Z7559,Z3294,Z3294⟩⟩,⟨⟨(R Z908 u17 17),(R (R Z5266 u15 15) u79 79),(R Z908 u17 17),(R Z908 u17 17)⟩,⟨(R Z1733 u33 33),(R Z6450 u92 92),(R Z1733 u33 33),(R Z1733 u33 33)⟩,⟨Z2522,(R (R Z7201 u64 64) u80 80),Z2522,Z2522⟩,⟨Z3614,Z7663,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4744 u8 8) u72 72),(R Z7841 u64 64),(R u65 Z68 65)⟩,⟨Z1154,Z5964,Z1154,Z1154⟩,⟨Z1956,(R Z6670 u64 64),Z1956,Z1956⟩,⟨(R (R Z2836 u103 103) u120 120),Z7390,(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨(R (R Z347 u72 72) u79 79),(R (R Z4858 u8 8) u72 72),(R (R Z347 u72 72) u79 79),(R (R Z347 u72 72) u79 79)⟩,⟨Z1353,Z6130,Z1353,Z1353⟩,⟨(R Z2185 u108 108),Z6820,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3044,Z7491,Z3044,Z3044⟩⟩,⟨⟨(R Z564 u79 79),Z5095,(R Z564 u79 79),(R Z564 u79 79)⟩,⟨(R u29 Z1504 29),(R Z6328 u80 80),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2334 45),(R Z6987 u92 92),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3326,(R Z7583 u92 92),Z3326,Z3326⟩⟩,⟨⟨(R (R Z984 u81 81) u84 84),Z5430,(R (R Z984 u81 81) u84 84),(R (R Z984 u81 81) u84 84)⟩,⟨(R Z1763 u97 97),Z6482,(R Z1763 u97 97),(R Z1763 u97 97)⟩,⟨(R u113 Z2557 113),Z7233,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3649,(R Z7700 u92 92),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R (R (R Z4770 u8 8) u15 15) u72 72) u79 79),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1193,Z5996,Z1193,Z1193⟩,⟨(R u39 Z1983 39),Z6725,(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨(R (R u56 Z2865 56) u64 64),(R Z7415 u80 80),(R (R u56 Z2865 56) u64 64),(R (R u56 Z2865 56) u64 64)⟩⟩,⟨⟨Z472,(R (R Z4892 u8 8) u72 72),Z472,Z472⟩,⟨Z1401,Z6182,Z1401,Z1401⟩,⟨(R Z2236 u108 108),Z6839,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7510,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u44 Z583 44),(R (R Z5212 u15 15) u79 79),(R u44 Z583 44),(R u44 Z583 44)⟩,⟨(R u93 Z1536 93),Z6366,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨Z2382,(R (R Z7081 u64 64) u80 80),Z2382,Z2382⟩,⟨Z3378,Z7619,Z3378,Z3378⟩⟩,⟨⟨(R u20 Z1002 20),Z5526,(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨Z1822,(R Z6520 u92 92),Z1822,Z1822⟩,⟨(R u113 Z2612 113),Z7281,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3739,(R Z7728 u92 92),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R Z189 u72 72),(R (R Z4804 u8 8) u72 72),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R u56 Z1216 56),Z6034,(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨Z2067,(R Z6779 u80 80),Z2067,Z2067⟩,⟨(R Z2970 u60 60),(R (R Z7440 u80 80) u92 92),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z500,(R (R Z4927 u15 15) u79 79),Z500,Z500⟩,⟨Z1419,(R Z6232 u64 64),Z1419,Z1419⟩,⟨(R (R u44 Z2263 44) u60 60),Z6861,(R (R u44 Z2263 44) u60 60),(R (R u44 Z2263 44) u60 60)⟩,⟨(R Z3232 u64 64),Z7533,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z695,(R (R Z5238 u15 15) u79 79),Z695,Z695⟩,⟨Z1623,Z6410,Z1623,Z1623⟩,⟨(R Z2482 u108 108),(R (R Z7127 u64 64) u92 92),(R Z2482 u108 108),(R Z2482 u108 108)⟩,⟨Z3493,Z7643,Z3493,Z3493⟩⟩,⟨⟨Z1095,Z5610,Z1095,Z1095⟩,⟨Z1847,Z6554,Z1847,Z1847⟩,⟨(R u113 Z2720 113),Z7312,(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3847,Z7757,Z3847,Z3847⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3856,Z7764,(R u1 Z5 1)⟩,⟨Z1109,Z5632,Z1109,Z1109⟩,⟨Z1856,Z6570,Z1856,Z1856⟩,⟨(R u56 Z2748 56),Z7323,(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨Z194,(R (R Z4812 u8 8) u72 72),Z194,Z194⟩,⟨(R (R (R Z1252 u72 72) u84 84) u120 120),Z6054,(R (R (R Z1252 u72 72) u84 84) u120 120),(R (R (R Z1252 u72 72) u84 84) u120 120)⟩,⟨(R (R (R Z2081 u72 72) u103 103) u120 120),(R Z6785 u80 80),(R (R (R Z2081 u72 72) u103 103) u120 120),(R (R (R Z2081 u72 72) u103 103) u120 120)⟩,⟨Z2979,(R Z7445 u80 80),Z2979,Z2979⟩⟩,⟨⟨Z505,(R (R Z4935 u15 15) u79 79),Z505,Z505⟩,⟨(R u20 Z1430 20),Z6248,(R u20 Z1430 20),(R u20 Z1430 20)⟩,⟨(R (R u44 Z2268 44) u60 60),Z6872,(R (R u44 Z2268 44) u60 60),(R (R u44 Z2268 44) u60 60)⟩,⟨Z3242,(R Z7538 u64 64),Z3242,Z3242⟩⟩,⟨⟨(R Z720 u80 80),(R (R Z5246 u15 15) u79 79),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R Z1632 u64 64),Z6420,(R Z1632 u64 64),(R Z1632 u64 64)⟩,⟨(R u49 Z2490 49),Z7165,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3506,Z7650,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3884,(R Z7793 u64 64),(R u1 Z41 1)⟩,⟨Z1136,Z5745,Z1136,Z1136⟩,⟨Z1924,Z6614,Z1924,Z1924⟩,⟨(R Z2786 u120 120),Z7360,(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨Z290,(R (R Z4840 u8 8) u72 72),Z290,Z290⟩,⟨Z1323,(R Z6098 u64 64),Z1323,Z1323⟩,⟨(R u44 Z2152 44),Z6806,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R Z3024 u60 60),(R Z7474 u80 80),(R Z3024 u60 60),(R Z3024 u60 60)⟩⟩,⟨⟨Z542,(R (R Z5062 u15 15) u79 79),Z542,Z542⟩,⟨(R u93 Z1493 93),(R Z6298 u80 80),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2322 109),Z6950,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u124 Z3303 124),Z7568,(R u124 Z3303 124),(R u124 Z3303 124)⟩⟩,⟨⟨(R (R Z932 u81 81) u84 84),(R (R Z5283 u15 15) u79 79),(R (R Z932 u81 81) u84 84),(R (R Z932 u81 81) u84 84)⟩,⟨Z1749,Z6460,Z1749,Z1749⟩,⟨(R u49 Z2530 49),Z7209,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3620,Z7679,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4753 u8 8) u72 72),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1171,Z5974,Z1171,Z1171⟩,⟨Z1967,Z6681,Z1967,Z1967⟩,⟨(R u56 Z2844 56),(R Z7399 u80 80),(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4866 u8 8) u72 72),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1358,Z6140,Z1358,Z1358⟩,⟨(R u44 Z2191 44),Z6827,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R u124 Z3089 124),Z7497,(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨(R u44 Z569 44),Z5121,(R u44 Z569 44),(R u44 Z569 44)⟩,⟨(R u29 Z1509 29),(R Z6344 u80 80),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2339 45),(R Z7026 u64 64),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3337,Z7591,Z3337,Z3337⟩⟩,⟨⟨(R u20 Z991 20),Z5438,(R u20 Z991 20),(R u20 Z991 20)⟩,⟨Z1800,(R Z6494 u92 92),Z1800,Z1800⟩,⟨(R u49 Z2579 49),(R Z7240 u92 92),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3684,(R Z7706 u92 92),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R (R (R Z4775 u8 8) u15 15) u72 72) u79 79),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1198,Z6010,Z1198,Z1198⟩,⟨(R u39 Z2001 39),(R Z6753 u92 92),(R u39 Z2001 39),(R u39 Z2001 39)⟩,⟨(R u113 Z2927 113),(R Z7424 u80 80),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z485,Z4906,Z485,Z485⟩,⟨Z1406,(R Z6192 u92 92),Z1406,Z1406⟩,⟨Z2241,Z6845,Z2241,Z2241⟩,⟨(R Z3181 u64 64),(R Z7516 u92 92),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R (R (R Z614 u80 80) u92 92) u108 108),(R (R Z5221 u15 15) u79 79),(R (R (R Z614 u80 80) u92 92) u108 108),(R (R (R Z614 u80 80) u92 92) u108 108)⟩,⟨(R u29 Z1557 29),Z6380,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u45 Z2394 45),Z7086,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3422,Z7628,Z3422,Z3422⟩⟩,⟨⟨(R u20 Z1007 20),Z5587,(R u20 Z1007 20),(R u20 Z1007 20)⟩,⟨(R u44 Z1829 44),(R (R Z6530 u64 64) u92 92),(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R u113 Z2617 113),(R (R Z7296 u80 80) u92 92),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3763,Z7736,Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3868,Z7772,(R u65 Z19 65)⟩,⟨Z1117,Z5641,Z1117,Z1117⟩,⟨(R Z1865 u108 108),Z6582,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z2768,Z7334,Z2768,Z2768⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4816 u8 8) u72 72),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u93 Z1281 93),Z6062,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u109 Z2110 109),(R Z6791 u80 80),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u124 Z2986 124),(R Z7453 u80 80),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z509,Z4995,Z509,Z509⟩,⟨(R u29 Z1474 29),Z6260,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2303 45),(R Z6877 u64 64),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3258,Z7544,Z3258,Z3258⟩⟩,⟨⟨Z790,(R (R Z5256 u15 15) u79 79),Z790,Z790⟩,⟨(R Z1654 u92 92),Z6432,(R Z1654 u92 92),(R Z1654 u92 92)⟩,⟨(R u113 Z2506 113),(R Z7188 u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3540,Z7655,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R (R Z4734 u8 8) u15 15) u72 72) u79 79),Z7803,(R u1 Z45 1)⟩,⟨Z1142,Z5797,Z1142,Z1142⟩,⟨Z1943,(R Z6628 u64 64),Z1943,Z1943⟩,⟨(R u56 (R u39 Z2797 39) 56),Z7365,(R u56 (R u39 Z2797 39) 56),(R u56 (R u39 Z2797 39) 56)⟩⟩,⟨⟨(R Z294 u72 72),(R (R Z4847 u8 8) u72 72),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1330,Z6114,Z1330,Z1330⟩,⟨Z2171,Z6810,Z2171,Z2171⟩,⟨(R u124 Z3030 124),(R (R Z7482 u64 64) u80 80),(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨Z554,(R (R Z5067 u15 15) u79 79),Z554,Z554⟩,⟨(R u93 Z1497 93),(R (R Z6306 u80 80) u92 92),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2326 109),Z6962,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3317,Z7573,Z3317,Z3317⟩⟩,⟨⟨(R u20 Z943 20),(R (R Z5296 u15 15) u79 79),(R u20 Z943 20),(R u20 Z943 20)⟩,⟨Z1753,Z6472,Z1753,Z1753⟩,⟨(R u113 Z2550 113),Z7218,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3637,(R Z7686 u64 64),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z4757 u8 8) u72 72),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1180,Z5982,Z1180,Z1180⟩,⟨Z1972,(R Z6688 u64 64),Z1972,Z1972⟩,⟨(R u56 Z2852 56),(R Z7403 u80 80),(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4871 u8 8) u72 72),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1368,Z6152,Z1368,Z1368⟩,⟨Z2203,(R Z6831 u92 92),Z2203,Z2203⟩,⟨(R u124 (R (R Z3102 u92 92) u108 108) 124),Z7502,(R u124 (R (R Z3102 u92 92) u108 108) 124),(R u124 (R (R Z3102 u92 92) u108 108) 124)⟩⟩,⟨⟨(R u44 Z574 44),Z5131,(R u44 Z574 44),(R u44 Z574 44)⟩,⟨(R u93 Z1529 93),Z6352,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2359 109),Z7039,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3352,Z7600,Z3352,Z3352⟩⟩,⟨⟨(R u20 Z995 20),Z5459,(R u20 Z995 20),(R u20 Z995 20)⟩,⟨(R (R Z1814 u97 97) u103 103),(R Z6502 u92 92),(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,⟨(R u49 Z2589 49),(R (R Z7247 u64 64) u92 92),(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3725,(R Z7718 u92 92),Z3725,Z3725⟩⟩⟩,⟨⟨⟨Z139,(R (R (R (R Z4782 u8 8) u15 15) u72 72) u79 79),Z139,Z139⟩,⟨Z1203,Z6018,Z1203,Z1203⟩,⟨(R u56 (R u39 Z2033 39) 56),(R Z6763 u64 64),(R u56 (R u39 Z2033 39) 56),(R u56 (R u39 Z2033 39) 56)⟩,⟨Z2942,(R Z7429 u80 80),Z2942,Z2942⟩⟩,⟨⟨Z491,Z4915,Z491,Z491⟩,⟨(R Z1410 u92 92),Z6212,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u44 Z2247 44),Z6851,(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨Z3198,(R (R Z7521 u64 64) u92 92),Z3198,Z3198⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z5228 u15 15) u79 79),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1580 93),Z6388,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 Z2420 109),Z7092,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3452,(R Z7634 u92 92),Z3452,Z3452⟩⟩,⟨⟨(R u29 Z1044 29),Z5593,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u44 Z1833 44),Z6536,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R u124 Z2662 124),(R Z7303 u80 80),(R u124 Z2662 124),(R u124 Z2662 124)⟩,⟨Z3771,(R Z7740 u64 64),Z3771,Z3771⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3876,Z7784,(R u65 Z25 65)⟩,⟨Z1122,Z5666,Z1122,Z1122⟩,⟨(R Z1870 u108 108),Z6590,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨Z2778,(R Z7345 u92 92),Z2778,Z2778⟩⟩,⟨⟨Z267,(R (R Z4827 u8 8) u72 72),Z267,Z267⟩,⟨(R u93 Z1293 93),Z6072,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u109 Z2122 109),(R Z6795 u92 92),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2991,(R Z7459 u80 80),Z2991,Z2991⟩⟩,⟨⟨Z522,Z5020,Z522,Z522⟩,⟨(R u93 Z1485 93),Z6276,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2314 109),(R Z6883 u64 64),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3263,Z7554,Z3263,Z3263⟩⟩,⟨⟨Z883,(R (R Z5261 u15 15) u79 79),Z883,Z883⟩,⟨(R (R Z1658 u80 80) u92 92),Z6444,(R (R Z1658 u80 80) u92 92),(R (R Z1658 u80 80) u92 92)⟩,⟨(R u113 Z2512 113),(R Z7197 u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3589,(R Z7659 u64 64),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4740 u8 8) u72 72),(R Z7811 u64 64),(R u65 Z65 65)⟩,⟨Z1146,Z5956,Z1146,Z1146⟩,⟨Z1950,Z6660,Z1950,Z1950⟩,⟨Z2831,(R Z7376 u64 64),Z2831,Z2831⟩⟩,⟨⟨(R Z299 u72 72),(R (R Z4852 u8 8) u72 72),(R Z299 u72 72),(R Z299 u72 72)⟩,⟨Z1343,Z6124,Z1343,Z1343⟩,⟨Z2182,(R Z6817 u64 64),Z2182,Z2182⟩,⟨(R u124 Z3034 124),(R (R Z7488 u64 64) u80 80),(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨(R Z561 u79 79),Z5088,(R Z561 u79 79),(R Z561 u79 79)⟩,⟨(R u29 Z1501 29),(R Z6314 u80 80),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2331 45),Z6977,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3321,(R Z7579 u92 92),Z3321,Z3321⟩⟩,⟨⟨Z980,(R (R Z5305 u15 15) u79 79),Z980,Z980⟩,⟨(R Z1760 u97 97),Z6478,(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨(R u113 Z2554 113),Z7229,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3644,(R (R Z7696 u64 64) u92 92),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z4766 u8 8) u72 72),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1184,Z5990,Z1184,Z1184⟩,⟨Z1976,Z6696,Z1976,Z1976⟩,⟨(R (R u56 Z2861 56) u64 64),(R Z7411 u80 80),(R (R u56 Z2861 56) u64 64),(R (R u56 Z2861 56) u64 64)⟩⟩,⟨⟨Z459,(R (R Z4887 u8 8) u72 72),Z459,Z459⟩,⟨Z1382,(R Z6174 u80 80),Z1382,Z1382⟩,⟨Z2231,(R Z6836 u92 92),Z2231,Z2231⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7507,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z579,(R (R Z5208 u15 15) u79 79),Z579,Z579⟩,⟨(R u93 Z1533 93),(R Z6360 u92 92),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2363 109),(R Z7068 u80 80),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3373,(R Z7604 u64 64),Z3373,Z3373⟩⟩,⟨⟨(R u20 Z999 20),Z5476,(R u20 Z999 20),(R u20 Z999 20)⟩,⟨Z1819,(R Z6514 u92 92),Z1819,Z1819⟩,⟨(R u113 Z2603 113),Z7260,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3732,(R Z7724 u92 92),Z3732,Z3732⟩⟩⟩,⟨⟨⟨Z176,(R (R Z4801 u8 8) u72 72),Z176,Z176⟩,⟨(R u56 Z1210 56),(R Z6026 u64 64),(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨(R u56 Z2042 56),Z6773,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨Z2965,(R (R Z7435 u80 80) u92 92),Z2965,Z2965⟩⟩,⟨⟨Z497,(R (R Z4924 u15 15) u79 79),Z497,Z497⟩,⟨(R u20 Z1415 20),Z6220,(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨(R u44 Z2255 44),Z6857,(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨Z3207,Z7526,Z3207,Z3207⟩⟩,⟨⟨Z671,(R (R Z5235 u15 15) u79 79),Z671,Z671⟩,⟨(R u93 Z1592 93),Z6404,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R Z2459 u64 64),(R Z7107 u92 92),(R Z2459 u64 64),(R Z2459 u64 64)⟩,⟨Z3458,(R Z7639 u92 92),Z3458,Z3458⟩⟩,⟨⟨(R u93 Z1082 93),Z5601,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u44 Z1838 44),Z6548,(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R u49 Z2682 49),Z7308,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3829,(R Z7747 u64 64),Z3829,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3880,Z7788,(R u1 Z36 1)⟩,⟨Z1132,Z5720,Z1132,Z1132⟩,⟨(R u109 Z1905 109),Z6606,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R Z2782 u120 120),(R Z7351 u92 92),(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨(R Z273 u8 8),(R (R Z4836 u8 8) u72 72),(R Z273 u8 8),(R Z273 u8 8)⟩,⟨Z1309,Z6084,Z1309,Z1309⟩,⟨(R u44 Z2148 44),Z6800,(R u44 Z2148 44),(R u44 Z2148 44)⟩,⟨Z3016,(R Z7464 u80 80),Z3016,Z3016⟩⟩,⟨⟨Z536,Z5046,Z536,Z536⟩,⟨(R u93 Z1489 93),(R Z6290 u64 64),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2318 109),Z6927,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u124 Z3296 124),(R Z7560 u64 64),(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩,⟨⟨Z926,(R (R Z5267 u15 15) u79 79),Z926,Z926⟩,⟨(R Z1734 u33 33),(R Z6452 u92 92),(R Z1734 u33 33),(R Z1734 u33 33)⟩,⟨(R u49 Z2524 49),Z7203,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3615,Z7664,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4745 u8 8) u72 72),(R Z7842 u64 64),(R u65 Z69 65)⟩,⟨Z1155,Z5966,Z1155,Z1155⟩,⟨Z1957,(R Z6672 u64 64),Z1957,Z1957⟩,⟨(R (R Z2837 u103 103) u120 120),Z7395,(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩⟩,⟨⟨(R (R (R Z348 u72 72) u79 79) u103 103),(R (R Z4859 u8 8) u72 72),(R (R (R Z348 u72 72) u79 79) u103 103),(R (R (R Z348 u72 72) u79 79) u103 103)⟩,⟨(R Z1354 u92 92),Z6132,(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R Z2186 u108 108),Z6821,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3051,Z7492,Z3051,Z3051⟩⟩,⟨⟨Z565,Z5116,Z565,Z565⟩,⟨(R u29 Z1505 29),(R Z6330 u80 80),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2335 45),(R (R Z6991 u64 64) u92 92),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3328,(R Z7584 u92 92),Z3328,Z3328⟩⟩,⟨⟨(R (R Z985 u81 81) u84 84),Z5433,(R (R Z985 u81 81) u84 84),(R (R Z985 u81 81) u84 84)⟩,⟨Z1765,Z6484,Z1765,Z1765⟩,⟨(R u113 Z2558 113),Z7234,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3651,(R Z7701 u92 92),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R (R (R Z4771 u8 8) u15 15) u72 72) u79 79),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1194,Z5998,Z1194,Z1194⟩,⟨(R u39 Z1984 39),Z6726,(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨(R (R u56 Z2866 56) u64 64),(R Z7417 u80 80),(R (R u56 Z2866 56) u64 64),(R (R u56 Z2866 56) u64 64)⟩⟩,⟨⟨Z475,(R (R Z4896 u8 8) u72 72),Z475,Z475⟩,⟨Z1402,Z6184,Z1402,Z1402⟩,⟨(R Z2237 u108 108),Z6840,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7511 u64 64),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u44 Z584 44),(R (R Z5213 u15 15) u79 79),(R u44 Z584 44),(R u44 Z584 44)⟩,⟨Z1552,Z6368,Z1552,Z1552⟩,⟨(R u45 Z2383 45),Z7082,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3382,Z7620,Z3382,Z3382⟩⟩,⟨⟨(R u20 Z1003 20),Z5544,(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨(R u44 Z1823 44),(R Z6524 u92 92),(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R u113 Z2613 113),(R Z7282 u64 64),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3756,(R (R Z7729 u64 64) u92 92),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u84 84),(R (R Z4806 u8 8) u72 72),(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨(R u56 (R u20 Z1219 20) 56),Z6046,(R u56 (R u20 Z1219 20) 56),(R u56 (R u20 Z1219 20) 56)⟩,⟨(R (R Z2077 u103 103) u120 120),(R Z6780 u80 80),(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨(R Z2972 u60 60),(R (R Z7441 u80 80) u92 92),(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩,⟨⟨Z501,(R (R Z4928 u15 15) u79 79),Z501,Z501⟩,⟨(R u20 Z1421 20),(R Z6234 u80 80),(R u20 Z1421 20),(R u20 Z1421 20)⟩,⟨(R u44 Z2264 44),(R Z6862 u64 64),(R u44 Z2264 44),(R u44 Z2264 44)⟩,⟨(R Z3233 u64 64),Z7534,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z696,(R (R Z5240 u15 15) u79 79),Z696,Z696⟩,⟨(R Z1628 u64 64),Z6412,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R (R Z2483 u80 80) u108 108),Z7128,(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩,⟨Z3495,Z7644,Z3495,Z3495⟩⟩,⟨⟨Z1098,Z5612,Z1098,Z1098⟩,⟨Z1848,Z6556,Z1848,Z1848⟩,⟨Z2731,Z7314,Z2731,Z2731⟩,⟨Z3848,(R Z7758 u64 64),Z3848,Z3848⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3857,(R Z7765 u64 64),(R u1 Z9 1)⟩,⟨Z1111,Z5633,Z1111,Z1111⟩,⟨Z1857,Z6572,Z1857,Z1857⟩,⟨(R u56 Z2749 56),Z7326,(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨(R u1 Z195 1),(R (R Z4813 u8 8) u72 72),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R (R (R Z1253 u72 72) u84 84) u120 120),Z6056,(R (R (R Z1253 u72 72) u84 84) u120 120),(R (R (R Z1253 u72 72) u84 84) u120 120)⟩,⟨(R (R Z2082 u72 72) u120 120),(R Z6787 u80 80),(R (R Z2082 u72 72) u120 120),(R (R Z2082 u72 72) u120 120)⟩,⟨(R u124 Z2983 124),(R Z7447 u80 80),(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨Z506,(R (R Z4936 u15 15) u79 79),Z506,Z506⟩,⟨(R Z1436 u60 60),(R Z6250 u92 92),(R Z1436 u60 60),(R Z1436 u60 60)⟩,⟨(R u45 Z2297 45),(R Z6873 u64 64),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3245,Z7540,Z3245,Z3245⟩⟩,⟨⟨(R Z721 u80 80),(R (R Z5247 u15 15) u79 79),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1641,Z6426,Z1641,Z1641⟩,⟨(R u49 Z2492 49),(R Z7173 u80 80),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3527,(R Z7651 u64 64),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3885,Z7794,(R u1 Z42 1)⟩,⟨Z1137,Z5752,Z1137,Z1137⟩,⟨Z1936,Z6616,Z1936,Z1936⟩,⟨Z2787,(R Z7361 u64 64),Z2787,Z2787⟩⟩,⟨⟨Z291,(R (R Z4842 u8 8) u72 72),Z291,Z291⟩,⟨Z1327,(R Z6100 u64 64),Z1327,Z1327⟩,⟨Z2156,(R Z6807 u92 92),Z2156,Z2156⟩,⟨(R u124 Z3026 124),(R Z7477 u80 80),(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨Z546,(R (R Z5063 u15 15) u79 79),Z546,Z546⟩,⟨(R u93 Z1494 93),(R Z6300 u80 80),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2323 109),Z6953,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3306,Z7569,Z3306,Z3306⟩⟩,⟨⟨(R (R Z933 u81 81) u84 84),(R (R Z5284 u15 15) u79 79),(R (R Z933 u81 81) u84 84),(R (R Z933 u81 81) u84 84)⟩,⟨Z1750,Z6462,Z1750,Z1750⟩,⟨(R u49 Z2531 49),Z7210,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3632,Z7680,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z4754 u8 8) u72 72),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1173,Z5976,Z1173,Z1173⟩,⟨Z1968,Z6682,Z1968,Z1968⟩,⟨(R u56 Z2846 56),(R (R Z7400 u80 80) u92 92),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4867 u8 8) u72 72),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1359 u92 92),Z6146,(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u44 Z2197 44),(R Z6828 u64 64),(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨(R u124 (R Z3099 u108 108) 124),Z7498,(R u124 (R Z3099 u108 108) 124),(R u124 (R Z3099 u108 108) 124)⟩⟩,⟨⟨Z571,Z5122,Z571,Z571⟩,⟨(R u29 Z1510 29),(R (R Z6346 u64 64) u80 80),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 Z2356 109),Z7027,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3339,Z7592,Z3339,Z3339⟩⟩,⟨⟨(R u20 Z992 20),Z5441,(R u20 Z992 20),(R u20 Z992 20)⟩,⟨Z1801,(R Z6496 u92 92),Z1801,Z1801⟩,⟨(R u49 Z2586 49),(R Z7242 u92 92),(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3686,(R Z7707 u92 92),Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R (R (R Z4777 u8 8) u15 15) u72 72) u79 79),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1199,Z6012,Z1199,Z1199⟩,⟨Z2030,Z6755,Z2030,Z2030⟩,⟨(R u113 Z2928 113),(R Z7425 u80 80),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z486,Z4908,Z486,Z486⟩,⟨(R Z1407 u92 92),Z6198,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u44 Z2243 44),(R Z6847 u64 64),(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R Z3182 u64 64),(R Z7517 u92 92),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R (R Z615 u92 92) u108 108),(R (R Z5223 u15 15) u79 79),(R (R Z615 u92 92) u108 108),(R (R Z615 u92 92) u108 108)⟩,⟨(R u29 Z1564 29),Z6382,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 (R u39 Z2396 39) 45),Z7087,(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩,⟨Z3425,(R Z7631 u64 64),Z3425,Z3425⟩⟩,⟨⟨(R u20 Z1008 20),Z5588,(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨Z1830,(R (R Z6531 u64 64) u92 92),Z1830,Z1830⟩,⟨Z2626,(R Z7297 u80 80),Z2626,Z2626⟩,⟨Z3764,Z7737,Z3764,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3873,Z7774,(R u65 Z20 65)⟩,⟨Z1118,Z5653,Z1118,Z1118⟩,⟨(R Z1866 u108 108),Z6584,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2769,Z7341,Z2769,Z2769⟩⟩,⟨⟨Z244,(R (R Z4817 u8 8) u72 72),Z244,Z244⟩,⟨(R u93 Z1286 93),Z6066,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 Z2115 109),(R (R Z6792 u64 64) u80 80),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u124 Z2987 124),(R Z7455 u80 80),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z510,Z4996,Z510,Z510⟩,⟨(R u29 Z1477 29),Z6264,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2306 45),Z6879,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3259,(R Z7545 u64 64),Z3259,Z3259⟩⟩,⟨⟨Z793,(R (R Z5257 u15 15) u79 79),Z793,Z793⟩,⟨(R (R Z1655 u80 80) u92 92),Z6434,(R (R Z1655 u80 80) u92 92),(R (R Z1655 u80 80) u92 92)⟩,⟨(R u113 Z2507 113),(R Z7190 u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3566,Z7656,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4736 u8 8) u72 72),(R Z7807 u64 64),(R u65 Z62 65)⟩,⟨Z1143,Z5800,Z1143,Z1143⟩,⟨Z1945,Z6654,Z1945,Z1945⟩,⟨(R u39 Z2804 39),Z7367,(R u39 Z2804 39),(R u39 Z2804 39)⟩⟩,⟨⟨(R Z295 u72 72),(R (R Z4848 u8 8) u72 72),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1332,Z6118,Z1332,Z1332⟩,⟨Z2172,Z6812,Z2172,Z2172⟩,⟨(R u124 Z3031 124),(R Z7484 u80 80),(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨Z558,(R (R Z5068 u15 15) u79 79),Z558,Z558⟩,⟨(R u93 Z1498 93),(R (R Z6308 u80 80) u92 92),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2328 109),Z6972,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3318,Z7576,Z3318,Z3318⟩⟩,⟨⟨(R u20 Z945 20),(R (R Z5297 u15 15) u79 79),(R u20 Z945 20),(R u20 Z945 20)⟩,⟨Z1755,Z6473,Z1755,Z1755⟩,⟨(R u113 Z2551 113),Z7221,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3639,(R Z7688 u92 92),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4759 u8 8) u72 72),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1181,Z5984,Z1181,Z1181⟩,⟨Z1973,Z6690,Z1973,Z1973⟩,⟨(R u56 Z2853 56),(R Z7405 u80 80),(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4874 u8 8) u72 72),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1369,Z6154,Z1369,Z1369⟩,⟨Z2209,(R Z6833 u92 92),Z2209,Z2209⟩,⟨(R u124 (R (R Z3103 u92 92) u108 108) 124),Z7503,(R u124 (R (R Z3103 u92 92) u108 108) 124),(R u124 (R (R Z3103 u92 92) u108 108) 124)⟩⟩,⟨⟨(R u44 Z575 44),Z5158,(R u44 Z575 44),(R u44 Z575 44)⟩,⟨(R u93 Z1530 93),Z6354,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2360 109),Z7041,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3355,Z7601,Z3355,Z3355⟩⟩,⟨⟨(R u20 Z996 20),Z5464,(R u20 Z996 20),(R u20 Z996 20)⟩,⟨(R Z1815 u97 97),(R Z6504 u92 92),(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R u49 Z2590 49),Z7248,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3726,(R Z7719 u92 92),Z3726,Z3726⟩⟩⟩,⟨⟨⟨Z141,(R (R (R (R Z4783 u8 8) u15 15) u72 72) u79 79),Z141,Z141⟩,⟨(R u56 Z1205 56),Z6020,(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨(R u39 Z2035 39),(R Z6764 u80 80),(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨Z2946,(R Z7432 u80 80),Z2946,Z2946⟩⟩,⟨⟨Z492,Z4919,Z492,Z492⟩,⟨(R Z1411 u92 92),Z6214,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u44 Z2249 44),Z6852,(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨Z3201,Z7522,Z3201,Z3201⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z5230 u15 15) u79 79),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1581 93),Z6392,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2435,Z7093,Z2435,Z2435⟩,⟨Z3454,(R Z7635 u92 92),Z3454,Z3454⟩⟩,⟨⟨(R u93 Z1070 93),Z5596,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u44 Z1835 44),Z6538,(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨(R u124 Z2668 124),(R Z7305 u80 80),(R u124 Z2668 124),(R u124 Z2668 124)⟩,⟨Z3823,Z7742,Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3877,Z7785,(R u65 Z28 65)⟩,⟨Z1124,Z5700,Z1124,Z1124⟩,⟨Z1871,Z6592,Z1871,Z1871⟩,⟨Z2779,(R Z7347 u92 92),Z2779,Z2779⟩⟩,⟨⟨(R Z269 u8 8),(R (R Z4829 u8 8) u72 72),(R Z269 u8 8),(R Z269 u8 8)⟩,⟨(R u93 Z1299 93),Z6078,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R Z2133 u97 97),Z6796,(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨Z2997,(R (R Z7460 u64 64) u80 80),Z2997,Z2997⟩⟩,⟨⟨(R Z533 u15 15),Z5022,(R Z533 u15 15),(R Z533 u15 15)⟩,⟨(R u93 Z1486 93),Z6280,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2315 109),Z6887,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u124 Z3291 124),Z7555,(R u124 Z3291 124),(R u124 Z3291 124)⟩⟩,⟨⟨(R u20 Z894 20),(R (R Z5262 u15 15) u79 79),(R u20 Z894 20),(R u20 Z894 20)⟩,⟨Z1712,(R Z6446 u64 64),Z1712,Z1712⟩,⟨(R u113 Z2515 113),(R Z7199 u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3596,Z7661,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4741 u8 8) u72 72),(R Z7816 u64 64),(R u65 Z66 65)⟩,⟨Z1147,Z5958,Z1147,Z1147⟩,⟨Z1951,Z6664,Z1951,Z1951⟩,⟨(R (R Z2834 u103 103) u120 120),Z7386,(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩⟩,⟨⟨Z300,(R (R Z4853 u8 8) u72 72),Z300,Z300⟩,⟨Z1350,(R Z6126 u92 92),Z1350,Z1350⟩,⟨(R Z2183 u108 108),(R Z6818 u92 92),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u124 Z3035 124),Z7489,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨Z562,Z5089,Z562,Z562⟩,⟨(R u29 Z1502 29),(R Z6316 u80 80),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2332 45),Z6979,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3323,(R Z7580 u92 92),Z3323,Z3323⟩⟩,⟨⟨Z981,(R (R Z5306 u15 15) u79 79),Z981,Z981⟩,⟨(R Z1761 u97 97),Z6480,(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨(R u113 Z2555 113),Z7230,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3645,(R Z7697 u92 92),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4767 u8 8) u72 72),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1186,Z5992,Z1186,Z1186⟩,⟨(R u39 Z1978 39),Z6702,(R u39 Z1978 39),(R u39 Z1978 39)⟩,⟨(R (R u56 Z2862 56) u64 64),(R (R Z7412 u80 80) u92 92),(R (R u56 Z2862 56) u64 64),(R (R u56 Z2862 56) u64 64)⟩⟩,⟨⟨Z466,(R (R Z4888 u8 8) u72 72),Z466,Z466⟩,⟨Z1383,Z6178,Z1383,Z1383⟩,⟨Z2232,(R Z6837 u92 92),Z2232,Z2232⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7508,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u44 Z580 44),(R (R Z5210 u15 15) u79 79),(R u44 Z580 44),(R u44 Z580 44)⟩,⟨(R u93 Z1534 93),Z6362,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2364 109),(R Z7073 u80 80),(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3375,Z7606,Z3375,Z3375⟩⟩,⟨⟨(R u20 Z1000 20),Z5489,(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨(R u44 Z1820 44),(R Z6516 u92 92),(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R u113 Z2604 113),Z7261,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3733,(R Z7725 u92 92),Z3733,Z3733⟩⟩⟩,⟨⟨⟨Z182,(R (R Z4802 u8 8) u72 72),Z182,Z182⟩,⟨(R u20 Z1212 20),(R Z6028 u64 64),(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨(R u56 Z2044 56),Z6774,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R Z2967 u60 60),(R (R Z7436 u80 80) u92 92),(R Z2967 u60 60),(R Z2967 u60 60)⟩⟩,⟨⟨Z498,(R (R Z4925 u15 15) u79 79),Z498,Z498⟩,⟨Z1416,Z6224,Z1416,Z1416⟩,⟨(R u44 Z2257 44),Z6858,(R u44 Z2257 44),(R u44 Z2257 44)⟩,⟨Z3208,(R Z7530 u64 64),Z3208,Z3208⟩⟩,⟨⟨Z682,(R (R Z5236 u15 15) u79 79),Z682,Z682⟩,⟨(R u93 Z1594 93),(R Z6406 u92 92),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨Z2469,Z7108,Z2469,Z2469⟩,⟨Z3471,(R Z7641 u92 92),Z3471,Z3471⟩⟩,⟨⟨(R u93 Z1083 93),Z5602,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1841,Z6550,Z1841,Z1841⟩,⟨(R u113 Z2708 113),(R Z7309 u92 92),(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3830,Z7754,Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3881,Z7789,(R u1 Z37 1)⟩,⟨Z1133,Z5723,Z1133,Z1133⟩,⟨(R u109 Z1906 109),Z6608,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R Z2783 u120 120),(R (R Z7352 u64 64) u92 92),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z281,(R (R Z4837 u8 8) u72 72),Z281,Z281⟩,⟨Z1311,Z6086,Z1311,Z1311⟩,⟨(R u44 Z2149 44),Z6801,(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨Z3018,(R Z7465 u80 80),Z3018,Z3018⟩⟩,⟨⟨(R Z537 u15 15),(R (R Z5058 u15 15) u79 79),(R Z537 u15 15),(R Z537 u15 15)⟩,⟨(R u93 Z1490 93),(R Z6292 u64 64),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2319 109),(R Z6944 u80 80),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u124 Z3297 124),(R Z7563 u64 64),(R u124 Z3297 124),(R u124 Z3297 124)⟩⟩,⟨⟨Z927,(R (R Z5271 u15 15) u79 79),Z927,Z927⟩,⟨(R Z1735 u33 33),Z6454,(R Z1735 u33 33),(R Z1735 u33 33)⟩,⟨(R u49 Z2525 49),Z7205,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3617,Z7665,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4749 u8 8) u72 72),Z7843,(R u65 Z70 65)⟩,⟨Z1158,Z5968,Z1158,Z1158⟩,⟨Z1962,Z6676,Z1962,Z1962⟩,⟨(R (R Z2838 u103 103) u120 120),(R Z7396 u64 64),(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩⟩,⟨⟨(R (R (R Z350 u72 72) u79 79) u103 103),(R (R Z4861 u8 8) u72 72),(R (R (R Z350 u72 72) u79 79) u103 103),(R (R (R Z350 u72 72) u79 79) u103 103)⟩,⟨(R Z1355 u92 92),Z6134,(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨Z2187,Z6823,Z2187,Z2187⟩,⟨(R u124 Z3079 124),Z7493,(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨Z566,Z5117,Z566,Z566⟩,⟨(R u29 Z1506 29),(R Z6334 u80 80),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2336 45),Z6992,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3331,(R Z7585 u92 92),Z3331,Z3331⟩⟩,⟨⟨(R (R Z986 u81 81) u84 84),Z5434,(R (R Z986 u81 81) u84 84),(R (R Z986 u81 81) u84 84)⟩,⟨(R u39 Z1770 39),Z6486,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨Z2574,Z7236,Z2574,Z2574⟩,⟨Z3654,(R Z7702 u92 92),Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R (R (R Z4772 u8 8) u15 15) u72 72) u79 79),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1195,Z6000,Z1195,Z1195⟩,⟨(R u39 Z1987 39),(R Z6730 u64 64),(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨Z2893,(R Z7421 u80 80),Z2893,Z2893⟩⟩,⟨⟨Z478,(R (R Z4897 u8 8) u72 72),Z478,Z478⟩,⟨Z1403,Z6186,Z1403,Z1403⟩,⟨(R Z2238 u108 108),Z6842,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3158,(R Z7512 u92 92),Z3158,Z3158⟩⟩,⟨⟨(R u44 Z585 44),(R (R Z5215 u15 15) u79 79),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨Z1553,Z6370,Z1553,Z1553⟩,⟨(R u45 (R u39 Z2384 39) 45),Z7083,(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,⟨Z3385,(R Z7622 u64 64),Z3385,Z3385⟩⟩,⟨⟨(R u20 Z1004 20),Z5550,(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨Z1824,(R Z6526 u92 92),Z1824,Z1824⟩,⟨(R u113 Z2614 113),Z7284,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3758,(R (R Z7731 u64 64) u92 92),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R Z191 u84 84),(R (R Z4807 u8 8) u72 72),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1229,Z6048,Z1229,Z1229⟩,⟨(R (R Z2078 u72 72) u103 103),(R (R Z6782 u80 80) u92 92),(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨(R u124 Z2973 124),(R (R Z7442 u80 80) u92 92),(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨Z502,(R (R Z4930 u15 15) u79 79),Z502,Z502⟩,⟨(R u20 Z1424 20),Z6240,(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨(R (R u44 Z2265 44) u60 60),Z6869,(R (R u44 Z2265 44) u60 60),(R (R u44 Z2265 44) u60 60)⟩,⟨(R Z3234 u64 64),Z7535,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z714,(R (R Z5241 u15 15) u79 79),Z714,Z714⟩,⟨(R Z1629 u64 64),Z6414,(R Z1629 u64 64),(R Z1629 u64 64)⟩,⟨(R (R Z2484 u80 80) u108 108),Z7131,(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩,⟨Z3496,Z7646,Z3496,Z3496⟩⟩,⟨⟨Z1101,Z5618,Z1101,Z1101⟩,⟨Z1850,Z6560,Z1850,Z1850⟩,⟨Z2734,Z7318,Z2734,Z2734⟩,⟨Z3849,Z7759,Z3849,Z3849⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31205 ok31205)
