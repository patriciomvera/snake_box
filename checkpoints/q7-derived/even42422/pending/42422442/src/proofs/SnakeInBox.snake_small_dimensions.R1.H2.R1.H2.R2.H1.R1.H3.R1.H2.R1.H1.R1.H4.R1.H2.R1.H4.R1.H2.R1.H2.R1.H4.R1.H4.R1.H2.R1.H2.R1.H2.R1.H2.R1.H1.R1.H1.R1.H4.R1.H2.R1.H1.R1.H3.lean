import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1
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
private def s30513 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3482023) (lf 57349) (lf 57349)) (node (lf 10551960982613777399822) (lf 9298059812248247402512) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 12819292319) (lf 7084333445201925619756) (lf 12819292319) (lf 12819292319)) (node (lf 7449927751) (lf 81372987424776) (lf 7449927751) (lf 7449927751))) (node (node (lf 22541666230281) (lf 900827138327379996) (lf 22541666230281) (lf 22541666230281)) (node (lf 15637749927) (lf 9297969744653746339864) (lf 15637749927) (lf 15637749927)) (node (lf 128107668906183) (lf 9298122879135705120814) (lf 128107668906183) (lf 128107668906183)) (node (lf 2105577) (lf 8707601870102859120652) (lf 2105577) (lf 2105577))) (node (node (lf 9961448974183116652550) (lf 12080144436) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 1466419) (lf 7379508363183486566428) (lf 1466419) (lf 1466419)) (node (lf 122609976533143) (lf 123159664394326) (lf 122609976533143) (lf 122609976533143)) (node (lf 17248821441) (lf 134151425392676) (lf 17248821441) (lf 17248821441))) (node (node (lf 84023517438318590189256710) (lf 6346382602065745772560) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 434217) (lf 7896071241543333707806) (lf 434217) (lf 434217)) (node (lf 15101321431) (lf 16846258284) (lf 15101321431) (lf 15101321431)) (node (lf 3391803) (lf 9076689887159191650340) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1597579) (lf 3506559) (lf 1597579) (lf 1597579)) (node (lf 1351717) (lf 702645109854011416) (lf 1351717) (lf 1351717)) (node (lf 1613893) (lf 8264961094718503436332) (lf 1613893) (lf 1613893)) (node (lf 7047028777) (lf 1153011673687425032) (lf 7047028777) (lf 7047028777))) (node (node (lf 110511187370117) (lf 864777994370547742) (lf 110511187370117) (lf 110511187370117)) (node (lf 59926403915789) (lf 7896107267041817853976) (lf 59926403915789) (lf 59926403915789)) (node (lf 59928820162629) (lf 9298059832039456702516) (lf 59928820162629) (lf 59928820162629)) (node (lf 1135041812513980596) (lf 9530114062) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 1187857) (lf 107215269232704) (lf 1187857) (lf 1187857)) (node (lf 7852171285) (lf 109961632350236) (lf 7852171285) (lf 7852171285)) (node (lf 5973286937) (lf 1130537656016338952) (lf 5973286937) (lf 5973286937)) (node (lf 3211529) (lf 135253084520516) (lf 3211529) (lf 3211529))) (node (node (lf 118208171532423) (lf 7379409277394614468624) (lf 118208171532423) (lf 118208171532423)) (node (lf 1548459) (lf 6715389554328785485864) (lf 1548459) (lf 1548459)) (node (lf 123709958095064) (lf 1130533259983028262) (lf 123709958095064) (lf 123709958095064)) (node (lf 3162439) (lf 1153049059096592422) (lf 3162439) (lf 3162439)))) (node (node (node (lf 10000343173) (lf 9664225296) (lf 10000343173) (lf 10000343173)) (node (lf 1368103) (lf 6641584554839210524696) (lf 1368103) (lf 1368103)) (node (lf 15503794375) (lf 123156845821996) (lf 15503794375) (lf 15503794375)) (node (lf 59930162339885) (lf 9002902895471056437256) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 13624254603) (lf 864783498371137576) (lf 13624254603) (lf 13624254603)) (node (lf 8707709974640019669132) (lf 86871887822876) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 130855441318030) (lf 109963377180726) (lf 130855441318030) (lf 130855441318030)) (node (lf 7986913385) (lf 90169885884436) (lf 7986913385) (lf 7986913385))) (node (node (lf 1543675923) (lf 622627) (lf 1543675923) (lf 1543675923)) (node (lf 3691405351) (lf 7379454321087469649950) (lf 3691405351) (lf 3691405351)) (node (lf 1827037) (lf 9932333076) (lf 1827037) (lf 1827037)) (node (lf 3391773) (lf 129756868477016) (lf 3391773) (lf 3391773))) (node (node (lf 5972893705) (lf 7084324422609508073488) (lf 5972893705) (lf 5972893705)) (node (lf 4362575901) (lf 810740297004122152) (lf 4362575901) (lf 4362575901)) (node (lf 1892515) (lf 1130522267014070342) (lf 1892515) (lf 1892515)) (node (lf 3359067) (lf 9003083072441500418116) (lf 3359067) (lf 3359067)))) (node (node (node (lf 2617368583) (lf 10201096216) (lf 2617368583) (lf 2617368583)) (node (lf 8486322021408760414342) (lf 6641611576436974796824) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 48933166964745) (lf 7379562416274619760686) (lf 48933166964745) (lf 48933166964745)) (node (lf 7449960495) (lf 91268860657676) (lf 7449960495) (lf 7449960495))) (node (node (lf 86321394720901) (lf 11544059948) (lf 86321394720901) (lf 86321394720901)) (node (lf 12953444525) (lf 6715389547731715719196) (lf 12953444525) (lf 12953444525)) (node (lf 65426915254343) (lf 1135012667535753280) (lf 65426915254343) (lf 65426915254343)) (node (lf 14020088509751603462204) (lf 17181098006) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 99516071190675) (lf 1135024762163740707) (lf 99516071190675) (lf 99516071190675)) (node (lf 1107989974220062870) (lf 7895990176750040891422) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 8389402717) (lf 11141341222) (lf 8389402717) (lf 8389402717)) (node (lf 3211559) (lf 17181868148) (lf 3211559) (lf 3211559))) (node (node (lf 1269899) (lf 8264952072126085890064) (lf 1269899) (lf 1269899)) (node (lf 16980091037) (lf 900812289551695912) (lf 16980091037) (lf 16980091037)) (node (lf 6778560549) (lf 1130538760896692312) (lf 6778560549) (lf 6778560549)) (node (lf 3309923) (lf 1153051262549065832) (lf 3309923) (lf 3309923))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3219847) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 999903581552459926) (lf 117657408552976) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 175926223028284) (lf 8264925065921484406828) (lf 175926223028284) (lf 175926223028284)) (node (lf 6912794663) (lf 91268592222216) (lf 6912794663) (lf 6912794663))) (node (node (lf 79791760533807327459983364) (lf 10469531676) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 15637749897) (lf 100065759117336) (lf 15637749897) (lf 15637749897)) (node (lf 119310502109321) (lf 819754093328646196) (lf 119310502109321) (lf 119310502109321)) (node (lf 7986896947) (lf 8707610877302113878028) (lf 7986896947) (lf 7986896947))) (node (node (lf 9731956871) (lf 864791188510081078) (lf 9731956871) (lf 9731956871)) (node (lf 7717969971) (lf 8264952078723155656732) (lf 7717969971) (lf 7717969971)) (node (lf 9076798002144061571222) (lf 1130481580922486792) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3195139) (lf 11140726822) (lf 3195139) (lf 3195139))) (node (node (lf 87421443301523) (lf 7084252365015470014480) (lf 87421443301523) (lf 87421443301523)) (node (lf 532505) (lf 8265042151815214858270) (lf 532505) (lf 532505)) (node (lf 14967038111) (lf 16509747227) (lf 14967038111) (lf 14967038111)) (node (lf 3350935) (lf 9002983975657512042532) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1089541) (lf 684626312694005776) (lf 1089541) (lf 1089541)) (node (lf 88255274378863047984037892) (lf 9297861658262689251352) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 125907571875973) (lf 7896071249239915102252) (lf 125907571875973) (lf 125907571875973)) (node (lf 15638012073) (lf 9002758780282980319240) (lf 15638012073) (lf 15638012073))) (node (node (lf 110512261177481) (lf 86866519416862) (lf 110512261177481) (lf 110512261177481)) (node (lf 11068532865973856059404) (lf 1008889885857775640) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 100344827939109294114947140) (lf 117659824472116) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 138554908639412) (lf 135249460641806) (lf 138554908639412) (lf 138554908639412))) (node (node (lf 44531361882121) (lf 963875879145463872) (lf 44531361882121) (lf 44531361882121)) (node (lf 134702322573461) (lf 1008892084881031196) (lf 134702322573461) (lf 134702322573461)) (node (lf 123709622395033) (lf 16845471756) (lf 123709622395033) (lf 123709622395033)) (node (lf 3244303) (lf 127556637229126) (lf 3244303) (lf 3244303))) (node (node (lf 7896026205551489900690) (lf 9297870661063897497616) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 1564843) (lf 7895981175048344272936) (lf 1564843) (lf 1564843)) (node (lf 140752589652184) (lf 140754334040102) (lf 140752589652184) (lf 140752589652184)) (node (lf 3293511) (lf 8560181070686570725444) (lf 3293511) (lf 3293511)))) (node (node (node (lf 11074117765) (lf 878287699444989976) (lf 11074117765) (lf 11074117765)) (node (lf 88859811084653856798556166) (lf 7895963151853741735960) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14430036103) (lf 9298167914032467279916) (lf 14430036103) (lf 14430036103)) (node (lf 13429720636300764741676) (lf 1098953083654373384) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 1155085) (lf 13087604776) (lf 1155085) (lf 1155085)) (node (lf 11142112669538808283150) (lf 6346436651858344083484) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 53331750395977) (lf 1135007169977614390) (lf 53331750395977) (lf 53331750395977)) (node (lf 974953) (lf 135249863294996) (lf 974953) (lf 974953))) (node (node (lf 12013707411) (lf 117660831105100) (lf 12013707411) (lf 12013707411)) (node (lf 65424633258023) (lf 8264898036627138740254) (lf 65424633258023) (lf 65424633258023)) (node (lf 1810587) (lf 137998642053140) (lf 1810587) (lf 1810587)) (node (lf 3359007) (lf 17181638744) (lf 3359007) (lf 3359007))) (node (node (lf 119307280490633) (lf 8264916043329066860560) (lf 119307280490633) (lf 119307280490633)) (node (lf 8389107765) (lf 9297969753449839362088) (lf 8389107765) (lf 8389107765)) (node (lf 1990851) (lf 1130537660177088582) (lf 1990851) (lf 1990851)) (node (lf 3318163) (lf 1107994367903793222) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4765048839) (lf 963877532842246168) (lf 4765048839) (lf 4765048839)) (node (lf 22542605918217) (lf 783709903146827800) (lf 22542605918217) (lf 22542605918217)) (node (lf 44535120437257) (lf 8265006131814288850990) (lf 44535120437257) (lf 44535120437257)) (node (lf 1958119) (lf 118756651761676) (lf 1958119) (lf 1958119))) (node (node (lf 6346382602072256233604) (lf 810743601377476654) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 12953444497) (lf 7895981168451274506268) (lf 12953444497) (lf 12953444497)) (node (lf 103367511432038939215151174) (lf 8265105220901695832128) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 9445872513900345131196) (lf 7969732112650693017622) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 99516071190661) (lf 6346364587667236257808) (lf 99516071190661) (lf 99516071190661)) (node (lf 3691421721) (lf 810734799445983262) (lf 3691421721) (lf 3691421721)) (node (lf 8389369885) (lf 16845930564) (lf 8389369885) (lf 8389369885)) (node (lf 3326251) (lf 7969741127546529169444) (lf 3326251) (lf 3326251))) (node (node (lf 10478164998020038606860) (lf 819734302119346192) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 4362592287) (lf 9298059825442386935848) (lf 4362592287) (lf 4362592287)) (node (lf 15638241445) (lf 1130538761970434152) (lf 15638241445) (lf 15638241445)) (node (lf 3309929) (lf 1153056760912593012) (lf 3309929) (lf 3309929))))) (node (node (node (node (lf 1335429) (lf 3473789) (lf 1335429) (lf 1335429)) (node (lf 303139) (lf 5829873772398985314328) (lf 303139) (lf 303139)) (node (lf 565315) (lf 810742496027377708) (lf 565315) (lf 565315)) (node (lf 16577847527) (lf 118756383326216) (lf 16577847527) (lf 16577847527))) (node (node (lf 79791760605869320014209028) (lf 756694358199435294) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 11745468587) (lf 7379562404179991855128) (lf 11745468587) (lf 11745468587)) (node (lf 972888033719779464) (lf 864790089602433076) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 16577880275) (lf 140746884251660) (lf 16577880275) (lf 16577880275))) (node (node (lf 96217938911371) (lf 963870386754863158) (lf 96217938911371) (lf 96217938911371)) (node (lf 16308936883) (lf 8264961085922410414108) (lf 16308936883) (lf 16308936883)) (node (lf 1777753) (lf 1130494775062216712) (lf 1777753) (lf 1777753)) (node (lf 3293443) (lf 130853024677926) (lf 3293443) (lf 3293443))) (node (node (lf 100615985504407) (lf 8264843985735028801552) (lf 100615985504407) (lf 100615985504407)) (node (lf 499755) (lf 1134993975838081054) (lf 499755) (lf 499755)) (node (lf 12986944728738600517712) (lf 2097307) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3506497) (lf 1153049058962374692) (lf 3506497) (lf 3506497)))) (node (node (node (lf 4630585349) (lf 878294295977984016) (lf 4630585349) (lf 4630585349)) (node (lf 99517413499013) (lf 6641539518842936737816) (lf 99517413499013) (lf 99517413499013)) (node (lf 1026930679425286276) (lf 109962706092076) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7315742763) (lf 7969876220142187741192) (lf 7315742763) (lf 7315742763))) (node (node (lf 7379454313395251101828) (lf 1008895937332641822) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 11611234445) (lf 138548666662936) (lf 11611234445) (lf 11611234445)) (node (lf 100344827939107644646129676) (lf 9298122882434240004148) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 7986667575) (lf 7305649321597894688782) (lf 7986667575) (lf 7986667575))) (node (node (lf 1225023080250851336) (lf 1135012670153392192) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 134702322458773) (lf 138548935098396) (lf 134702322458773) (lf 134702322458773)) (node (lf 1008925627905540248) (lf 1130531059214909452) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 3522833) (lf 14496235600) (lf 3522833) (lf 3522833))) (node (node (lf 1253401) (lf 7379454313390888255504) (lf 1253401) (lf 1253401)) (node (lf 1466523) (lf 7084333443002902364200) (lf 1466523) (lf 1466523)) (node (lf 1892581) (lf 1130522266879852612) (lf 1892581) (lf 1892581)) (node (lf 3457357) (lf 1098986069003206724) (lf 3457357) (lf 3457357)))) (node (node (node (lf 13221798021) (lf 783709902542848024) (lf 13221798021) (lf 13221798021)) (node (lf 100616656707719) (lf 6641602569237720039448) (lf 100616656707719) (lf 100616656707719)) (node (lf 44535120453701) (lf 98967723868206) (lf 44535120453701) (lf 44535120453701)) (node (lf 15906726061) (lf 1153040260990173192) (lf 15906726061) (lf 15906726061))) (node (node (lf 42333143965709) (lf 1135014319756378152) (lf 42333143965709) (lf 42333143965709)) (node (lf 11745452175) (lf 7379454319987958022172) (lf 11745452175) (lf 11745452175)) (node (lf 1513254010118275088) (lf 8265105215404137693238) (lf 1513254010118275088) (lf 1513254010118275088)) (node (lf 958553) (lf 8560027921910960783380) (lf 958553) (lf 958553))) (node (node (lf 1220629) (lf 14362632278) (lf 1220629) (lf 1220629)) (node (lf 100617327796375) (lf 94568603549726) (lf 100617327796375) (lf 100617327796375)) (node (lf 1826971) (lf 16845553686) (lf 1826971) (lf 1826971)) (node (lf 3522847) (lf 135255500439656) (lf 3522847) (lf 3522847))) (node (node (lf 972861642219094152) (lf 783705505100316688) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 12953559221) (lf 100066832859176) (lf 12953559221) (lf 12953559221)) (node (lf 7852597349) (lf 138004279394384) (lf 7852597349) (lf 7852597349)) (node (lf 3473761) (lf 1062968266563715152) (lf 3473761) (lf 3473761)))) (node (node (node (lf 13355786375) (lf 734173611149213724) (lf 13355786375) (lf 13355786375)) (node (lf 57727112241161) (lf 9297942723055982067736) (lf 57727112241161) (lf 57727112241161)) (node (lf 57730333810761) (lf 11677564974) (lf 57730333810761) (lf 57730333810761)) (node (lf 17248936173) (lf 134149814779916) (lf 17248936173) (lf 17248936173))) (node (node (lf 774704907278172292) (lf 107214061273134) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 1417385) (lf 7084333436405832597532) (lf 1417385) (lf 1417385)) (node (lf 119311441748119) (lf 117661166649416) (lf 119311441748119) (lf 119311441748119)) (node (lf 210014640652382) (lf 91270471270436) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 810731505810817156) (lf 7084234350616960499728) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 532535) (lf 9297969747952281223198) (lf 532535) (lf 532535)) (node (lf 138553499295900) (lf 1269840) (lf 138553499295900) (lf 138553499295900)) (node (lf 3359023) (lf 7305793448880598712356) (lf 3359023) (lf 3359023))) (node (node (lf 990878240020267148) (lf 7379562399781945344016) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 516151) (lf 117659019165736) (lf 516151) (lf 516151)) (node (lf 16443547845) (lf 1108019659154571380) (lf 16443547845) (lf 16443547845)) (lf 3244397)))) (node (node (node (node (lf 1335431) (lf 3383707) (lf 1335431) (lf 1335431)) (node (lf 1351843) (lf 6641530511643681980440) (lf 1351843) (lf 1351843)) (node (lf 1614019) (lf 9297969755648862617644) (lf 1614019) (lf 1614019)) (node (lf 16577781927) (lf 6125057697579801018376) (lf 16577781927) (lf 16577781927))) (node (node (lf 110512261111943) (lf 878297595452440606) (lf 110512261111943) (lf 110512261111943)) (node (lf 15772016811) (lf 8265006119719660945432) (lf 15772016811) (lf 15772016811)) (node (lf 1044953874296242312) (lf 9298023803242437673012) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 8389566517) (lf 9076473702282449567758) (lf 8389566517) (lf 8389566517))) (node (node (lf 10671480967) (lf 900825483422752832) (lf 10671480967) (lf 10671480967)) (node (lf 3557187605) (lf 7896071240443822080028) (lf 3557187605) (lf 3557187605)) (node (lf 5973401625) (lf 1130522262853320712) (lf 5973401625) (lf 5973401625)) (node (lf 3482023) (lf 13153992772) (lf 3482023) (lf 3482023))) (node (node (lf 118209782161559) (lf 6420178585559972954128) (lf 118209782161559) (lf 118209782161559)) (node (lf 417835) (lf 8265105202209998159902) (lf 417835) (lf 417835)) (node (lf 1585320401323098192) (lf 1130511269750145062) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3195205) (lf 9076689888258703278118) (lf 3195205) (lf 3195205)))) (node (node (node (lf 2483200005) (lf 900827137522073616) (lf 2483200005) (lf 2483200005)) (node (lf 8412526040113757855906) (lf 7895918115857467949080) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 12027664485213765386246) (lf 963864884029259820) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 1941613) (lf 1153029265873731592) (lf 1941613) (lf 1941613))) (node (node (lf 1006739467) (lf 878296496611885096) (lf 1006739467) (lf 1006739467)) (node (lf 15906218149) (lf 6346391615862070296604) (lf 15906218149) (lf 15906218149)) (node (lf 14966907023) (lf 7896071254737473241142) (lf 14966907023) (lf 14966907023)) (node (lf 135805928128694) (lf 9076536752677232869390) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 9731956873) (lf 13422362691) (lf 9731956873) (lf 9731956873)) (node (lf 1098977826827436180) (lf 6346436652957855711262) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 761931) (lf 1130494775464869902) (lf 761931) (lf 761931)) (node (lf 3211543) (lf 16375513168) (lf 3211543) (lf 3211543))) (node (node (lf 1677910025) (lf 9297915697060171284496) (lf 1677910025) (lf 1677910025)) (node (lf 9224227824150015983770) (lf 9297942731852075089960) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1876131) (lf 1130537660042870852) (lf 1876131) (lf 1876131)) (node (lf 3359063) (lf 1153040265016705092) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1543577607) (lf 900803493190197272) (lf 1543577607) (lf 1543577607)) (node (lf 127005875298439) (lf 94568200896536) (lf 127005875298439) (lf 127005875298439)) (node (lf 48933703852103) (lf 819750794793762862) (lf 48933703852103) (lf 48933703852103)) (node (lf 16980484269) (lf 78074720927756) (lf 16980484269) (lf 16980484269))) (node (node (lf 42334217805837) (lf 864785697394393132) (lf 42334217805837) (lf 42334217805837)) (node (lf 12819226767) (lf 8264898035527627112476) (lf 12819226767) (lf 12819226767)) (node (lf 16309215443) (lf 8265042170506912530496) (lf 16309215443) (lf 16309215443)) (node (lf 2056427) (lf 90170020102166) (lf 2056427) (lf 2056427))) (node (node (lf 29139004465157) (lf 15033983072) (lf 29139004465157) (lf 29139004465157)) (node (lf 855784546461073558) (lf 7084333437505344225310) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1663131) (lf 1130537656955863062) (lf 1663131) (lf 1663131)) (node (lf 3260709) (lf 17181802604) (lf 3260709) (lf 3260709))) (node (node (lf 253979) (lf 6715425569931664982032) (lf 253979) (lf 253979)) (node (lf 12685058205) (lf 105564391079976) (lf 12685058205) (lf 12685058205)) (node (lf 7315693637) (lf 17181925456) (lf 7315693637) (lf 7315693637)) (node (lf 3162467) (lf 1099005860212703312) (lf 3162467) (lf 3162467)))) (node (node (node (lf 11208417415) (lf 783715955829489692) (lf 11208417415) (lf 11208417415)) (node (lf 7046766601) (lf 810731500911099928) (lf 7046766601) (lf 7046766601)) (node (lf 99135164195684672269221896) (lf 117659421818926) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 2105583) (lf 7231862344203410636812) (lf 2105583) (lf 2105583))) (node (node (lf 25840603766799) (lf 1135002774548742190) (lf 25840603766799) (lf 25840603766799)) (node (lf 1581225) (lf 8264925057125391384604) (lf 1581225) (lf 1581225)) (node (lf 135804250415255) (lf 15033172044) (lf 135804250415255) (lf 135804250415255)) (node (lf 1720439936224313406) (lf 118758262374436) (lf 1720439936224313406) (lf 1720439936224313406))) (node (node (lf 30238650343447) (lf 8264825971336519286800) (lf 30238650343447) (lf 30238650343447)) (node (lf 4362510377) (lf 8264961087021922041886) (lf 4362510377) (lf 4362510377)) (node (lf 6510338079) (lf 16846094424) (lf 6510338079) (lf 6510338079)) (node (lf 3326259) (lf 9076680879959936892964) (lf 3326259) (lf 3326259))) (node (node (lf 1302559) (lf 9298023783451228373008) (lf 1302559) (lf 1302559)) (node (lf 12953575607) (lf 9298122875837170237480) (lf 12953575607) (lf 12953575607)) (node (lf 7449944167) (lf 7231754255613330292744) (lf 7449944167) (lf 7449944167)) (lf 3211631))))) (node (node (node (node (node (lf 90117) (lf 3252619) (lf 90117) (lf 90117)) (node (lf 105014031999119) (lf 9664299024) (lf 105014031999119) (lf 105014031999119)) (node (lf 12819226783) (lf 783720898263105580) (lf 12819226783) (lf 12819226783)) (node (lf 7449927719) (lf 6124994647185017716744) (lf 7449927719) (lf 7449927719))) (node (node (lf 40133852274697) (lf 89620667269148) (lf 40133852274697) (lf 40133852274697)) (node (lf 11342749833) (lf 7084369463003828371480) (lf 11342749833) (lf 11342749833)) (node (lf 119310502125705) (lf 9298167915131978907694) (lf 119310502125705) (lf 119310502125705)) (node (lf 140753462198504) (lf 7231871351402665394188) (lf 140753462198504) (lf 140753462198504))) (node (node (lf 87420906365067) (lf 963869287243235380) (lf 87420906365067) (lf 87420906365067)) (node (lf 3691421747) (lf 810733699934355484) (lf 3691421747) (lf 3691421747)) (node (lf 135804116066455) (lf 138552827412566) (lf 135804116066455) (lf 135804116066455)) (node (lf 141304157438144) (lf 135250937036836) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 84023517546408279848181778) (lf 6420169578360718196752) (lf 84023517546408279848181778) (lf 84023517546408279848181778)) (node (lf 434201) (lf 8265006123018195828766) (lf 434201) (lf 434201)) (node (lf 1843423) (lf 15973179502) (lf 1843423) (lf 1843423)) (node (lf 3473723) (lf 8560262117887677497380) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1335443) (lf 3539327) (lf 1335443) (lf 1335443)) (node (lf 29140078370853) (lf 85772107743256) (lf 29140078370853) (lf 29140078370853)) (node (lf 11953940561512800755778) (lf 9297978762848117375020) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 13282128667113555558440) (lf 7305658325498614562824) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 110512261111941) (lf 900806791725080606) (lf 110512261111941) (lf 110512261111941)) (node (lf 11068316684945203691532) (lf 9298059816646293913624) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 44535388872717) (lf 12080218164) (lf 44535388872717) (lf 44535388872717)) (node (lf 138554908754100) (lf 118756785979406) (lf 138554908754100) (lf 138554908754100))) (node (node (lf 9346855575561) (lf 12886237248) (lf 9346855575561) (lf 9346855575561)) (node (lf 64324987297813) (lf 9298059818845317169180) (lf 64324987297813) (lf 64324987297813)) (node (lf 123709622509769) (lf 1130538755527983112) (lf 123709622509769) (lf 123709622509769)) (node (lf 3293449) (lf 17181474884) (lf 3293449) (lf 3293449))) (node (node (lf 118209782210711) (lf 711647911062257680) (lf 118209782210711) (lf 118209782210711)) (node (lf 1548443) (lf 7084324435803647606824) (lf 1548443) (lf 1548443)) (node (lf 1153045214564942040) (lf 1130534359494672422) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3211591) (lf 9076897053841562697766) (lf 3211591) (lf 3211591)))) (node (node (node (lf 11074084997) (lf 13087408144) (lf 11074084997) (lf 11074084997)) (node (lf 30239724216359) (lf 6715371531134182948888) (lf 30239724216359) (lf 30239724216359)) (node (lf 13490512007) (lf 138550008840236) (lf 13490512007) (lf 13490512007)) (node (lf 68726792233005) (lf 972852292208951304) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 11476787339) (lf 900812295390167080) (lf 11476787339) (lf 11476787339)) (node (lf 1433647) (lf 7895918118056491204636) (lf 1433647) (lf 1433647)) (node (lf 130856783528078) (lf 12214435894) (lf 130856783528078) (lf 130856783528078)) (node (lf 7986913369) (lf 9932767252) (lf 7986913369) (lf 7986913369))) (node (node (lf 3422724115) (lf 1335372) (lf 3422724115) (lf 3422724115)) (node (lf 3691307031) (lf 756691603917439006) (lf 3691307031) (lf 3691307031)) (node (lf 1810643) (lf 16845537300) (lf 1810643) (lf 1810643)) (node (lf 3473693) (lf 130856380121176) (lf 3473693) (lf 3473693))) (node (node (lf 84122774184073) (lf 7379472327789397770256) (lf 84122774184073) (lf 84122774184073)) (node (lf 8389140541) (lf 98967321215016) (lf 8389140541) (lf 8389140541)) (node (lf 1990891) (lf 1130531063107223622) (lf 1990891) (lf 1990891)) (node (lf 3391835) (lf 972886377069412422) (lf 3391835) (lf 3391835)))) (node (node (node (lf 4764852231) (lf 13087473688) (lf 4764852231) (lf 4764852231)) (node (lf 8486322024707295297670) (lf 6715398552731947221016) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 57729259986953) (lf 864786791067549742) (lf 57729259986953) (lf 57729259986953)) (node (lf 7449927727) (lf 107761535320076) (lf 7449927727) (lf 7449927727))) (node (node (lf 95117487743109) (lf 11543273516) (lf 95117487743109) (lf 95117487743109)) (node (lf 11745468561) (lf 7084324429206577840156) (lf 11745468561) (lf 11745468561)) (node (lf 48934106488855) (lf 117660629778496) (lf 48934106488855) (lf 48934106488855)) (node (lf 141304224719085) (lf 6125057705276382412822) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 99516339626131) (lf 1135030262339436640) (lf 99516339626131) (lf 99516339626131)) (node (lf 9076653868811560468630) (lf 8264925058224903012382) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6510321693) (lf 16845684774) (lf 6510321693) (lf 6510321693)) (node (lf 3260711) (lf 17181884534) (lf 3260711) (lf 3260711))) (node (node (lf 1286173) (lf 9297969740255699828752) (lf 1286173) (lf 1286173)) (node (lf 1564735) (lf 109962437656616) (lf 1564735) (lf 1564735)) (node (lf 15906709733) (lf 140754334449752) (lf 15906709733) (lf 15906709733)) (node (lf 3342691) (lf 1153055660595642472) (lf 3342691) (lf 3342691))))) (node (node (node (node (lf 1106053) (lf 3375485) (lf 1106053) (lf 1106053)) (node (lf 999903581552459918) (lf 123154966773776) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 17248559295) (lf 9297942734051098345516) (lf 17248559295) (lf 17248559295)) (node (lf 16577798375) (lf 107761266884616) (lf 16577798375) (lf 16577798375))) (node (node (lf 79791760605864921497911300) (lf 13087506460) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1044928033423917192) (lf 7896026202248525037592) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 128106595131529) (lf 8264961099116549947444) (lf 128106595131529) (lf 128106595131529)) (node (lf 16577896691) (lf 8560172032700990390284) (lf 16577896691) (lf 16577896691))) (node (node (lf 96217938927759) (lf 100066497495094) (lf 96217938927759) (lf 96217938927759)) (node (lf 92487031301390908245950482) (lf 7084369465202851627036) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 9076770979996205891734) (lf 10402988040) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3219847) (lf 118758396592166) (lf 3219847) (lf 3219847))) (node (node (lf 100615582834835) (lf 7379400270195359711248) (lf 100615582834835) (lf 100615582834835)) (node (lf 335897) (lf 10603823134) (lf 335897) (lf 335897)) (node (lf 1826975) (lf 16510050422) (lf 1826975) (lf 1826975)) (node (lf 3375425) (lf 9076770951952484466724) (lf 3375425) (lf 3375425)))) (node (node (node (lf 872488965) (lf 878285499884830736) (lf 872488965) (lf 872488965)) (node (lf 88255274414891845003001860) (lf 6198817661073102192664) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 125357748953282) (lf 8265006130714777223212) (lf 125357748953282) (lf 125357748953282)) (node (lf 1049465172316979368) (lf 1153012773199069192) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 110512261243017) (lf 107212987531294) (lf 110512261243017) (lf 110512261243017)) (node (lf 90673421238057828838834188) (lf 1134990677303197720) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 100344237589254090412032012) (lf 123157382692916) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 2023543) (lf 17181032462) (lf 2023543) (lf 2023543))) (node (node (lf 1224988445433233416) (lf 1008911880586788928) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 103915996881045) (lf 1134992876326453276) (lf 103915996881045) (lf 103915996881045)) (node (lf 123159866687688) (lf 1130494775330652172) (lf 123159866687688) (lf 123159866687688)) (node (lf 3375377) (lf 134153707094086) (lf 3375377) (lf 3375377))) (node (node (lf 7896026202252887867526) (lf 6346436645261274316816) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1564827) (lf 8264916056523206393896) (lf 1564827) (lf 1564827)) (node (lf 843877) (lf 1130512371275055172) (lf 843877) (lf 843877)) (node (lf 3342663) (lf 9002902928456405270596) (lf 3342663) (lf 3342663)))) (node (node (node (lf 13221601413) (lf 711652308504789016) (lf 13221601413) (lf 13221601413)) (node (lf 88859811120682653817520134) (lf 8264898033328603856920) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 15503777927) (lf 7084360467899201519662) (lf 15503777927) (lf 15503777927)) (node (lf 13429788191944845393964) (lf 1107960283043332104) (lf 13429788191944845393964) (lf 13429788191944845393964))) (node (node (lf 24740957888523) (lf 963877533915988008) (lf 24740957888523) (lf 24740957888523)) (node (lf 11142328850567594852390) (lf 6641584557038233780252) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 44535388905489) (lf 117659958689846) (lf 44535388905489) (lf 44535388905489)) (node (lf 974937) (lf 17181081620) (lf 974937) (lf 974937))) (node (node (lf 14161191059) (lf 123156241842252) (lf 14161191059) (lf 14161191059)) (node (lf 65424633258007) (lf 6420241643651337650206) (lf 65424633258007) (lf 65424633258007)) (node (lf 1827027) (lf 1130533258775068692) (lf 1827027) (lf 1827027)) (node (lf 3408159) (lf 129757942218856) (lf 3408159) (lf 3408159))) (node (node (lf 84122707067016) (lf 9297933711458680799248) (lf 84122707067016) (lf 84122707067016)) (node (lf 4094009373) (lf 7084369471799921393704) (lf 4094009373) (lf 4094009373)) (node (lf 1990819) (lf 1130538759688732742) (lf 1990819) (lf 1990819)) (node (lf 3375457) (lf 8560262136579375169606) (lf 3375457) (lf 3375457)))) (node (node (node (lf 9597689991) (lf 1008913529116033048) (lf 9597689991) (lf 9597689991)) (node (lf 57727112241189) (lf 95667712540696) (lf 57727112241189) (lf 57727112241189)) (node (lf 57730333745221) (lf 9298023799943902789678) (lf 57730333745221) (lf 57730333745221)) (node (lf 1958063) (lf 127552744914956) (lf 1958063) (lf 1958063))) (node (node (lf 702640716170477700) (lf 819750800632234030) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 1581231) (lf 8264916049926136627228) (lf 1581231) (lf 1581231)) (node (lf 103366625961301253300994070) (lf 9298167925027583557696) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 9445872513900345000124) (lf 8560027923010472411158) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 99516339626117) (lf 6420151563962208682000) (lf 99516339626117) (lf 99516339626117)) (node (lf 450613) (lf 98966650126366) (lf 450613) (lf 450613)) (node (lf 16980386013) (lf 13288128539) (lf 16980386013) (lf 16980386013)) (node (lf 3375405) (lf 8560036937906308562980) (lf 3375405) (lf 3375405))) (node (node (lf 85837127663780156267462668) (lf 100065222246416) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 532543) (lf 11274911784) (lf 532543) (lf 532543)) (node (lf 16443613413) (lf 1130534364192292972) (lf 16443613413) (lf 16443613413)) (lf 3342697)))) (node (node (node (node (lf 1597573) (lf 3506557) (lf 1597573) (lf 1597573)) (node (lf 319523) (lf 6198808653873847435288) (lf 319523) (lf 319523)) (node (lf 581699) (lf 98967589650476) (lf 581699) (lf 581699)) (node (lf 16040911047) (lf 127552476479496) (lf 16040911047) (lf 16040911047))) (node (node (lf 84122371432583) (lf 774708756708950046) (lf 84122371432583) (lf 84122371432583)) (node (lf 11611234443) (lf 864774696439644184) (lf 11611234443) (lf 11611234443)) (node (lf 1044945627757707400) (lf 105565196386356) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 9224480056519836713138) (lf 1153040261258608652) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10671480971) (lf 1008906383028650038) (lf 10671480971) (lf 10671480971)) (node (lf 12282388627) (lf 9297978754052024352796) (lf 12282388627) (lf 12282388627)) (node (lf 6510288983) (lf 1130511267736879112) (lf 6510288983) (lf 6510288983)) (node (lf 3326211) (lf 135251071254566) (lf 3326211) (lf 3326211))) (node (node (lf 118208171548823) (lf 9297861653864642740240) (lf 118208171548823) (lf 118208171548823)) (node (lf 499739) (lf 117658348077086) (lf 499739) (lf 499739)) (node (lf 1585320401457348696) (lf 2097403) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3522881) (lf 882796791798988838) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1409392645) (lf 878296495001272336) (lf 1409392645) (lf 1409392645)) (node (lf 125906229502117) (lf 7084261376612771282968) (lf 125906229502117) (lf 125906229502117)) (node (lf 125357547602052) (lf 8265042159511796252716) (lf 125357547602052) (lf 125357547602052)) (node (lf 16040960235) (lf 8560172030501967134728) (lf 16040960235) (lf 16040960235))) (node (node (lf 7379454317793297612932) (lf 1008913529518686238) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 15906218155) (lf 8265105198911463276568) (lf 15906218155) (lf 15906218155)) (node (lf 100344827939109294114897932) (lf 7379562420672666271798) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 7986667575) (lf 7969732108252646506510) (lf 7986667575) (lf 7986667575))) (node (node (lf 1225023080250834952) (lf 109956263641155) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 846776247694688404) (lf 8265105201110486532124) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 123159866572952) (lf 1130533258238197772) (lf 123159866572952) (lf 123159866572952)) (node (lf 3195157) (lf 15570108496) (lf 3195157) (lf 3195157))) (node (node (lf 13745439023113) (lf 756683907336044560) (lf 13745439023113) (lf 13745439023113)) (node (lf 2056371) (lf 95668786282536) (lf 2056371) (lf 2056371)) (node (lf 1925349) (lf 1130531062973005892) (lf 1925349) (lf 1925349)) (node (lf 3178833) (lf 1107993268392165444) (lf 3178833) (lf 3178833)))) (node (node (node (lf 7231862348606289805445) (lf 810737553325326360) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 127005875314855) (lf 6715389545532692463640) (lf 127005875314855) (lf 127005875314855)) (node (lf 48933166964805) (lf 7896017207143898185774) (lf 48933166964805) (lf 48933166964805)) (node (lf 139104127639725) (lf 9003056017858387312648) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 42334217707533) (lf 783720904101576748) (lf 42334217707533) (lf 42334217707533)) (node (lf 12819226791) (lf 756690504405811228) (lf 12819226791) (lf 12819226791)) (node (lf 1513262256791060496) (lf 9298167919530025418806) (lf 1513262256791060496) (lf 1513262256791060496)) (node (lf 860249) (lf 1153049057888632852) (lf 860249) (lf 860249))) (node (node (lf 29139004465171) (lf 14362001475) (lf 29139004465171) (lf 29139004465171)) (node (lf 135801968418983) (lf 7895981169550786134046) (lf 135801968418983) (lf 135801968418983)) (node (lf 1728715) (lf 1130494776001740822) (lf 1728715) (lf 1728715)) (node (lf 3178789) (lf 17181769832) (lf 3178789) (lf 3178789))) (node (node (lf 118757524684936) (lf 95667175669776) (lf 118757524684936) (lf 118757524684936)) (node (lf 12953559197) (lf 7896026211044618059816) (lf 12953559197) (lf 12953559197)) (node (lf 7047258181) (lf 138004547862608) (lf 7047258181) (lf 7047258181)) (node (lf 3490145) (lf 1098997064119550032) (lf 3490145) (lf 3490145)))) (node (node (node (lf 10134610055) (lf 756694358065217564) (lf 10134610055) (lf 10134610055)) (node (lf 2751766537) (lf 6715425574329711493144) (lf 2751766537) (lf 2751766537)) (node (lf 48933703852041) (lf 963865983540887598) (lf 48933703852041) (lf 48933703852041)) (node (lf 1958125) (lf 135249326424076) (lf 1958125) (lf 1958125))) (node (node (lf 774704907479523460) (lf 11678277678) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 12953428113) (lf 783712102170083356) (lf 12953428113) (lf 12953428113)) (node (lf 122610110881991) (lf 123158724870216) (lf 122610110881991) (lf 122610110881991)) (node (lf 210014640652350) (lf 107763145932836) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 810733704834072708) (lf 7379382255796850196496) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 3691323417) (lf 7084369466302363254814) (lf 3691323417) (lf 3691323417)) (node (lf 1826911) (lf 2056272) (lf 1826911) (lf 1826911)) (node (lf 3457327) (lf 7969876235535350530084) (lf 3457327) (lf 3457327))) (node (node (lf 990895282651873428) (lf 864770298393133072) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 4228243487) (lf 123156577386536) (lf 4228243487) (lf 4228243487)) (node (lf 16443547813) (lf 1130538762775740532) (lf 16443547813) (lf 16443547813)) (lf 3309933)))) (node (node (node (node (lf 1597575) (lf 3408255) (lf 1597575) (lf 1597575)) (node (lf 1368227) (lf 6715317487938654404632) (lf 1368227) (lf 1368227)) (node (lf 1630403) (lf 7084369473998944649260) (lf 1630403) (lf 1630403)) (node (lf 15503777959) (lf 7969732104954111623176) (lf 15503777959) (lf 15503777959))) (node (node (lf 84122371432581) (lf 810737553727979550) (lf 84122371432581) (lf 84122371432581)) (node (lf 15771984011) (lf 9298023787849274884120) (lf 15771984011) (lf 15771984011)) (node (lf 1925323) (lf 900818886621462580) (lf 1925323) (lf 1925323)) (node (lf 139104664576181) (lf 90169483231246) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 11745222791) (lf 900827140743299136) (lf 11745222791) (lf 11745222791)) (node (lf 7852171315) (lf 8265006121918684200988) (lf 7852171315) (lf 7852171315)) (node (lf 6510288969) (lf 1130531058946473992) (lf 6510288969) (lf 6510288969)) (node (lf 3514795) (lf 118760409858116) (lf 3514795) (lf 3514795))) (node (node (lf 100615985488019) (lf 6641539514444890226704) (lf 100615985488019) (lf 100615985488019)) (node (lf 11584834534455200006170) (lf 9298122870339612098590) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 141302345490649) (lf 1130512369261789222) (lf 141302345490649) (lf 141302345490649)) (node (lf 3227973) (lf 140748629082150) (lf 3227973) (lf 3227973)))) (node (node (node (lf 4630683653) (lf 89619861962768) (lf 4630683653) (lf 4630683653)) (node (lf 8412490009117514285188) (lf 8264852997332330070040) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 12027736542807803314182) (lf 1008900880974053420) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 68726792478797) (lf 891787498379329544) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 2885787659) (lf 783718705078321192) (lf 2885787659) (lf 2885787659)) (node (lf 12684992653) (lf 6641539521041959993372) (lf 12684992653) (lf 12684992653)) (node (lf 16040648847) (lf 8265006136212335362102) (lf 16040648847) (lf 16040648847)) (node (lf 1112522164304265398) (lf 9002893891570336563214) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 9731940489) (lf 13423370312) (lf 9731940489) (lf 9731940489)) (node (lf 9002857884217955877012) (lf 6420223629252828135454) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 778315) (lf 1130511268139532302) (lf 778315) (lf 778315)) (node (lf 3227927) (lf 16509747280) (lf 3227927) (lf 3227927))) (node (node (lf 48929945346057) (lf 6420241635954756255760) (lf 48929945346057) (lf 48929945346057)) (node (lf 1548349) (lf 6715425583125804515368) (lf 1548349) (lf 1548349)) (node (lf 1925351) (lf 1130538759554515012) (lf 1925351) (lf 1925351)) (node (lf 3408215) (lf 8707908145663846449220) (lf 3408215) (lf 3408215)))) (node (node (node (lf 2617319431) (lf 900827138058944536) (lf 2617319431) (lf 2617319431)) (node (lf 6715398561535624495238) (lf 7895981166252251250712) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 57729796874311) (lf 100067235512366) (lf 57729796874311) (lf 57729796874311)) (node (lf 139104127590573) (lf 81373255860236) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 86321394720907) (lf 94568939356204) (lf 86321394720907) (lf 86321394720907)) (node (lf 131403384938639) (lf 9297915703657241051164) (lf 131403384938639) (lf 131403384938639)) (node (lf 14430134419) (lf 12885524544) (lf 14430134419) (lf 14430134419)) (node (lf 2072701) (lf 108861718052886) (lf 2072701) (lf 2072701))) (node (node (lf 83417800140907063963435012) (lf 16912769148) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1107989974220161190) (lf 7379481342685233922078) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 9224371956932425629850) (lf 1130538756467507222) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3309861) (lf 135255903092846) (lf 3309861) (lf 3309861))) (node (node (lf 1286299) (lf 7379508356586416799760) (lf 1286299) (lf 1286299)) (node (lf 16980091061) (lf 7896071247040891846696) (lf 16980091061) (lf 16980091061)) (node (lf 7315693605) (lf 1130531064315183192) (lf 7315693605) (lf 7315693605)) (node (lf 3195235) (lf 1108013059601662032) (lf 3195235) (lf 3195235)))) (node (node (node (lf 13355901063) (lf 819744752848519196) (lf 13355901063) (lf 13355901063)) (node (lf 11342766245) (lf 98966247473176) (lf 11342766245) (lf 11342766245)) (node (lf 119310502125765) (lf 123156980039726) (lf 119310502125765) (lf 119310502125765)) (node (lf 17248919785) (lf 7305649320498383061004) (lf 17248919785) (lf 17248919785))) (node (node (lf 25840603750411) (lf 819754099167117364) (lf 25840603750411) (lf 25840603750411)) (node (lf 1384593) (lf 9297942725255005323292) (lf 1384593) (lf 1384593)) (node (lf 135804116164807) (lf 16912449612) (lf 135804116164807) (lf 135804116164807)) (node (lf 17249050849) (lf 127554355527716) (lf 17249050849) (lf 17249050849))) (node (node (lf 47830836387863) (lf 9297843639466133225488) (lf 47830836387863) (lf 47830836387863)) (node (lf 4362510361) (lf 7379562407478526738462) (lf 4362510361) (lf 4362510361)) (node (lf 778327) (lf 15570526312) (lf 778327) (lf 778327)) (node (lf 3424567) (lf 7969885242734605287460) (lf 3424567) (lf 3424567))) (node (node (lf 10551816850382935736334) (lf 900799095412162576) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 12953575599) (lf 9298167911833444024360) (lf 12953575599) (lf 12953575599)) (node (lf 7047274567) (lf 630578719991365640) (lf 7047274567) (lf 7047274567)) (lf 3244399))))) (node (node (node (node (node (lf 155653) (lf 3449251) (lf 155653) (lf 155653)) (node (lf 855771350710796430) (lf 1008885487811264528) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 864796144030826654) (lf 95669054717996) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 7986798663) (lf 7305586267904576503816) (lf 7986798663) (lf 7986798663))) (node (node (lf 40134926016521) (lf 107212853313564) (lf 40134926016521) (lf 40134926016521)) (node (lf 15637749925) (lf 7379517368183718068248) (lf 15637749925) (lf 15637749925)) (node (lf 128106595147913) (lf 7084369478396991160372) (lf 128106595147913) (lf 128106595147913)) (node (lf 7986913395) (lf 747674509326467084) (lf 7986913395) (lf 7986913395))) (node (node (lf 9731956875) (lf 1008905283517022260) (lf 9731956875) (lf 9731956875)) (node (lf 3557187603) (lf 98966515908636) (lf 3557187603) (lf 3557187603)) (node (lf 9076798002144061571270) (lf 138553498501216) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3162371) (lf 17181212708) (lf 3162371) (lf 3162371))) (node (node (lf 84023517546404981246148614) (lf 6641530507245635469328) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 4362412057) (lf 9298023791147809767454) (lf 4362412057) (lf 4362412057)) (node (lf 15101321375) (lf 16846274670) (lf 15101321375) (lf 15101321375)) (node (lf 3506491) (lf 8707836070477622345764) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1597587) (lf 92369916026920) (lf 1597587) (lf 1597587)) (node (lf 29140078338053) (lf 7895909108658213191704) (lf 29140078338053) (lf 29140078338053)) (node (lf 97926681079912863791333380) (lf 864785691555921964) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15638257865) (lf 7969741112153366380552) (lf 15638257865) (lf 15638257865))) (node (node (lf 92919001391241) (lf 900827138461597726) (lf 92919001391241) (lf 92919001391241)) (node (lf 11068532865973856059428) (lf 10201169944) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 59928820162573) (lf 963869282075770932) (lf 59928820162573) (lf 59928820162573)) (node (lf 134706416615604) (lf 127552879132686) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 44531361898509) (lf 12885450816) (lf 44531361898509) (lf 44531361898509)) (node (lf 99517816152213) (lf 10469605404) (lf 99517816152213) (lf 99517816152213)) (node (lf 123709622509721) (lf 1130484879725854732) (lf 123709622509721) (lf 123709622509721)) (node (lf 3326217) (lf 13288210502) (lf 3326217) (lf 3326217))) (node (node (lf 118209782145159) (lf 86871082516496) (lf 118209782145159) (lf 118209782145159)) (node (lf 2056381) (lf 774711499985092648) (lf 2056381) (lf 2056381)) (node (lf 140752589668572) (lf 1130537658029604902) (lf 140752589668572) (lf 140752589668572)) (node (lf 3227975) (lf 891820483728162884) (lf 3227975) (lf 3227975)))) (node (node (node (lf 13221568645) (lf 963877532305375248) (lf 13221568645) (lf 13221568645)) (node (lf 30239724199943) (lf 7084306412609045069848) (lf 30239724199943) (lf 30239724199943)) (node (lf 118210990497927) (lf 8265105209906579554348) (lf 118210990497927) (lf 118210990497927)) (node (lf 13429788191944845590604) (lf 1044909887320621064) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 13624270987) (lf 92369916100648) (lf 13624270987) (lf 13624270987)) (node (lf 61026049810447) (lf 8264852999531353325596) (lf 61026049810447) (lf 61026049810447)) (node (lf 130856783495310) (lf 963870381587398710) (lf 130856783495310) (lf 130856783495310)) (node (lf 974965) (lf 118757188632596) (lf 974965) (lf 974965))) (node (node (lf 3422740499) (lf 622659) (lf 3422740499) (lf 3422740499)) (node (lf 7986405415) (lf 92369580261406) (lf 7986405415) (lf 7986405415)) (node (lf 1810635) (lf 1130493676355878932) (lf 1810635) (lf 1810635)) (node (lf 3490077) (lf 134154915053656) (lf 3490077) (lf 3490077))) (node (node (lf 119307280507029) (lf 774698305845559312) (lf 119307280507029) (lf 119307280507029)) (node (lf 4094074925) (lf 7896017203845363302440) (lf 4094074925) (lf 4094074925)) (node (lf 1925315) (lf 1130533262130511942) (lf 1925315) (lf 1925315)) (node (lf 3440987) (lf 1044943972181082182) (lf 3440987) (lf 3440987)))) (node (node (node (lf 2617434119) (lf 963853888912646168) (lf 2617434119) (lf 2617434119)) (node (lf 1384489) (lf 7084333434206809341976) (lf 1384489) (lf 1384489)) (node (lf 48933703852101) (lf 105564793733166) (lf 48933703852101) (lf 48933703852101)) (node (lf 1648378493627318318) (lf 108861046964236) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 95118293082253) (lf 1008900885470511148) (lf 95118293082253) (lf 95118293082253)) (node (lf 1433773) (lf 774704902915325980) (lf 1433773) (lf 1433773)) (node (lf 65426915254295) (lf 123158187999296) (lf 65426915254295) (lf 65426915254295)) (node (lf 141304224719069) (lf 7231862349700968775702) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 86321931657349) (lf 5756068777307456864272) (lf 86321931657349) (lf 86321931657349)) (node (lf 4362526773) (lf 7084360459103108497438) (lf 4362526773) (lf 4362526773)) (node (lf 8389369933) (lf 13153894427) (lf 8389369933) (lf 8389369933)) (node (lf 3309863) (lf 7231871364596804927524) (lf 3309863) (lf 3309863))) (node (node (lf 10478020865789331144716) (lf 7084369458605781860368) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 4362592311) (lf 7896107275837910876200) (lf 4362592311) (lf 4362592311)) (node (lf 16443580645) (lf 1130533264412213352) (lf 16443580645) (lf 16443580645)) (node (lf 3178857) (lf 1153056760107286632) (lf 3178857) (lf 3178857))))) (node (node (node (node (lf 1138821) (lf 3391869) (lf 1138821) (lf 1138821)) (node (lf 8191210140077751713934) (lf 138548129792016) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 17248559293) (lf 7084360466799689891884) (lf 17248559293) (lf 17248559293)) (node (lf 15638257863) (lf 108860778528776) (lf 15638257863) (lf 15638257863))) (node (node (lf 79791760605869319544422404) (lf 963856087935901724) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 3154485291) (lf 8264961083723387158552) (lf 3154485291) (lf 3154485291)) (node (lf 128107668906121) (lf 9297978767246163886132) (lf 128107668906121) (lf 128107668906121)) (node (lf 16443662547) (lf 1044912086343876620) (lf 16443662547) (lf 16443662547))) (node (node (lf 10671497359) (lf 12214362166) (lf 10671497359) (lf 10671497359)) (node (lf 12282405043) (lf 100066027552796) (lf 12282405043) (lf 12282405043)) (node (lf 9076798002144061472918) (lf 16845438984) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3227907) (lf 127554489745446) (lf 3227907) (lf 3227907))) (node (node (lf 118207768879251) (lf 702640711807500304) (lf 118207768879251) (lf 118207768879251)) (node (lf 11511056562061215858712) (lf 963857187447865374) (lf 11511056562061215858712) (lf 11511056562061215858712)) (node (lf 1843297) (lf 16846340214) (lf 1843297) (lf 1843297)) (node (lf 3408193) (lf 9003056033251550101540) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1409359877) (lf 878287698908119056) (lf 1409359877) (lf 1409359877)) (node (lf 99517413531813) (lf 6346391613663047041048) (lf 99517413531813) (lf 99517413531813)) (node (lf 109964384813188) (lf 9298023798844391161900) (lf 109964384813188) (lf 109964384813188)) (node (lf 1925227) (lf 7305793433487435923464) (lf 1925227) (lf 1925227))) (node (node (lf 6198790635083801870468) (lf 10603749406) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 11068532865973856010252) (lf 117657945423896) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 100344827885064449117683724) (lf 138550545711156) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 974935) (lf 6125057700878335901710) (lf 974935) (lf 974935))) (node (node (lf 10035389073414974177288) (lf 1008911876090257472) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 134702859460773) (lf 117658213859356) (lf 134702859460773) (lf 134702859460773)) (node (lf 123159866687640) (lf 1130511268005314572) (lf 123159866687640) (lf 123159866687640)) (node (lf 3408145) (lf 135253218738246) (lf 3408145) (lf 3408145))) (node (node (lf 7896026205551489900678) (lf 6715371526736136437776) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 2056383) (lf 9297933724652820332584) (lf 2056383) (lf 2056383)) (node (lf 876645) (lf 107757508788251) (lf 876645) (lf 876645)) (node (lf 3408201) (lf 972885277557784644) (lf 3408201) (lf 3408201)))) (node (node (node (lf 11074183301) (lf 878288798956634136) (lf 11074183301) (lf 11074183301)) (node (lf 88859811120685952352403462) (lf 9297915701458217795608) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8486466154191170060422) (lf 7379508373079091216430) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 13429788191944442740780) (lf 140746615816200) (lf 13429788191944442740780) (lf 13429788191944442740780))) (node (node (lf 42333143932939) (lf 1008898686447255592) (lf 42333143932939) (lf 42333143932939)) (node (lf 11142328850567594852366) (lf 6715371533333206204444) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 53331750395921) (lf 123157516910646) (lf 53331750395921) (lf 53331750395921)) (node (lf 7852597337) (lf 7231862348601457147924) (lf 7852597337) (lf 7852597337))) (node (node (lf 14161207443) (lf 123151745384515) (lf 14161207443) (lf 14161207443)) (node (lf 65424633159703) (lf 6641602572536254922782) (lf 65424633159703) (lf 65424633159703)) (node (lf 1827019) (lf 1130537656821645332) (lf 1827019) (lf 1827019)) (node (lf 3473695) (lf 130857453863016) (lf 3473695) (lf 3473695))) (node (node (lf 972861642219094152) (lf 7084333429808762830864) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 8389107757) (lf 7379517376979811090472) (lf 8389107757) (lf 8389107757)) (node (lf 8929278100447367282850) (lf 118753162035227) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3408225) (lf 9002983994349209714758) (lf 3408225) (lf 3408225)))) (node (node (node (lf 10134560903) (lf 1134990677303123992) (lf 10134560903) (lf 10134560903)) (node (lf 2751782921) (lf 7895990173451506008088) (lf 2751782921) (lf 2751782921)) (node (lf 48933166948361) (lf 900815588086579246) (lf 48933166948361) (lf 48933166948361)) (node (lf 16040943791) (lf 129751768203276) (lf 16040943791) (lf 16040943791))) (node (node (lf 774698310208405636) (lf 95662612267043) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1433745) (lf 9297933718055750565916) (lf 1433745) (lf 1433745)) (node (lf 103367511432038389123694614) (lf 13422395464) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 9445872513899808129212) (lf 7305658333195195957270) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 702645114753925252) (lf 6641512492847125954576) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 4362526761) (lf 7896017198347805163550) (lf 4362526761) (lf 4362526761)) (node (lf 15101304989) (lf 13288824902) (lf 15101304989) (lf 15101304989)) (node (lf 3391789) (lf 9002758795676143108132) (lf 3391789) (lf 3391789))) (node (node (lf 121506572181645) (lf 8264961079325340647440) (lf 121506572181645) (lf 121506572181645)) (node (lf 4228309039) (lf 963862685006004264) (lf 4228309039) (lf 4228309039)) (node (lf 15906676933) (lf 1130537662727225452) (lf 15906676933) (lf 15906676933)) (lf 3178861)))) (node (node (node (node (lf 1138823) (lf 3539325) (lf 1138823) (lf 1138823)) (node (lf 352291) (lf 6346382606463792283672) (lf 352291) (lf 352291)) (node (lf 614467) (lf 7896017206044386557996) (lf 614467) (lf 614467)) (node (lf 16040911015) (lf 135249057988616) (lf 16040911015) (lf 16040911015))) (node (node (lf 92919001325703) (lf 774706001822973982) (lf 92919001325703) (lf 92919001325703)) (node (lf 15772000427) (lf 105563317338136) (lf 15772000427) (lf 15772000427)) (node (lf 8560262138234951729288) (lf 7896071253637961613364) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 2007157) (lf 8707908114877520871436) (lf 2007157) (lf 2007157))) (node (node (lf 11745222795) (lf 1135007172595253302) (lf 11745222795) (lf 11745222795)) (node (lf 1482805) (lf 864776895462899740) (lf 1482805) (lf 1482805)) (node (lf 53332287348761) (lf 1130512367248523272) (lf 53332287348761) (lf 53332287348761)) (node (lf 3350935) (lf 17181229094) (lf 3350935) (lf 3350935))) (node (node (lf 100615582834823) (lf 6198817656675055681552) (lf 100615582834823) (lf 100615582834823)) (node (lf 516139) (lf 123155906297886) (lf 516139) (lf 516139)) (node (lf 1585320401457348688) (lf 1130494776941264932) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3547567) (lf 8707745999584586399782) (lf 3547567) (lf 3547567)))) (node (node (node (lf 2483134469) (lf 878297594512916496) (lf 2483134469) (lf 2483134469)) (node (lf 125906229436549) (lf 711652309108768792) (lf 125906229436549) (lf 125906229436549)) (node (lf 1630279) (lf 9298059827641410191404) (lf 1630279) (lf 1630279)) (node (lf 15906726059) (lf 8707745983091911983112) (lf 15906726059) (lf 15906726059))) (node (node (lf 7379454317793767399558) (lf 1134996726899245086) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 12684992677) (lf 9298122867041077215256) (lf 12684992677) (lf 12684992677)) (node (lf 16040681671) (lf 864791189114060854) (lf 16040681671) (lf 16040681671)) (node (lf 135805928259798) (lf 8560027918612425900046) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 79724190736521) (lf 109964249628744) (lf 79724190736521) (lf 79724190736521)) (node (lf 1098981675319574692) (lf 9298122869240100470812) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 778333) (lf 1130537656284774412) (lf 778333) (lf 778333)) (node (lf 3277077) (lf 15838576720) (lf 3277077) (lf 3277077))) (node (node (lf 1677910037) (lf 92368640737296) (lf 1677910037) (lf 1677910037)) (node (lf 2056363) (lf 7895990182247599030312) (lf 2056363) (lf 2056363)) (node (lf 1990885) (lf 1130533261996294212) (lf 1990885) (lf 1990885)) (node (lf 3211601) (lf 140750642348100) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1105927) (lf 819738699561877528) (lf 1105927) (lf 1105927)) (node (lf 100617059360903) (lf 7084324427007554584600) (lf 100617059360903) (lf 100617059360903)) (node (lf 57729259987013) (lf 8264952088618760306734) (lf 57729259987013) (lf 57729259987013)) (node (lf 16980484325) (lf 1153049057083326472) (lf 16980484325) (lf 16980484325))) (node (node (lf 42333143932933) (lf 810742501865848876) (lf 42333143932933) (lf 42333143932933)) (node (lf 11745419407) (lf 92369446043676) (lf 11745419407) (lf 11745419407)) (node (lf 12396644407632368042000) (lf 900825483691229248) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 2072827) (lf 1153055654958497812) (lf 2072827) (lf 2072827))) (node (node (lf 15944596496389) (lf 15033720928) (lf 15944596496389) (lf 15944596496389)) (node (lf 105015642742935) (lf 8264916051025648255006) (lf 105015642742935) (lf 105015642742935)) (node (lf 2056403) (lf 1130512368188047382) (lf 2056403) (lf 2056403)) (node (lf 3195173) (lf 130857722298476) (lf 3195173) (lf 3195173))) (node (node (lf 118757524668552) (lf 8264925050528321617936) (lf 118757524668552) (lf 118757524668552)) (node (lf 16980123837) (lf 8264961092519480180776) (lf 16980123837) (lf 16980123837)) (node (lf 7047258149) (lf 138005084799056) (lf 7047258149) (lf 7047258149)) (node (lf 3514795) (lf 1108004263508508752) (lf 3514795) (lf 3514795)))) (node (node (node (lf 11208351879) (lf 878294296783290396) (lf 11208351879) (lf 11208351879)) (node (lf 7046766629) (lf 7084360455804573614104) (lf 7046766629) (lf 7046766629)) (node (lf 57729796874249) (lf 1008901980485681198) (lf 57729796874249) (lf 57729796874249)) (node (lf 17248936169) (lf 17181016076) (lf 17248936169) (lf 17248936169))) (node (node (lf 1171471) (lf 1008901984982138926) (lf 1171471) (lf 1171471)) (node (lf 1581229) (lf 95667980976156) (lf 1581229) (lf 1581229)) (node (lf 135804250415303) (lf 138551887888456) (lf 135804250415303) (lf 135804250415303)) (node (lf 210014640521278) (lf 108862657576996) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 810733705035423876) (lf 684626313297985552) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 450601) (lf 100066161770526) (lf 450601) (lf 450601)) (node (lf 6510338135) (lf 14496235547) (lf 6510338135) (lf 6510338135)) (node (lf 3506479) (lf 8560172045895129923620) (lf 3506479) (lf 3506479))) (node (node (lf 990895282651873420) (lf 105562780467216) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 516143) (lf 138549740404776) (lf 516143) (lf 516143)) (node (lf 15369543845) (lf 140754334695542) (lf 15369543845) (lf 15369543845)) (lf 3342701)))) (node (node (node (node (lf 1204363) (lf 3441023) (lf 1204363) (lf 1204363)) (node (lf 1400995) (lf 7084252369413516525592) (lf 1400995) (lf 1400995)) (node (lf 1663171) (lf 100067101294636) (lf 1663171) (lf 1663171)) (node (lf 9076870068535266164902) (lf 8560027915313891016712) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 110510650499205) (lf 810734798842003486) (lf 110510650499205) (lf 110510650499205)) (node (lf 8633859947400709554314) (lf 900803493458673688) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1663115) (lf 109963242962996) (lf 1663115) (lf 1663115)) (node (lf 139104664461493) (lf 91268994875406) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 11745353871) (lf 105558217064483) (lf 11745353871) (lf 11745353871)) (node (lf 3557072917) (lf 9298023790048298139676) (lf 3557072917) (lf 3557072917)) (node (lf 53332287234073) (lf 1130533257969762312) (lf 53332287234073) (lf 53332287234073)) (node (lf 3547567) (lf 127556503011396) (lf 3547567) (lf 3547567))) (node (node (lf 118208171532435) (lf 6715326490739862650896) (lf 118208171532435) (lf 118208171532435)) (node (lf 1564861) (lf 9298167906335885885470) (lf 1564861) (lf 1564861)) (node (lf 141302345474265) (lf 1130522264866586662) (lf 141302345474265) (lf 141302345474265)) (node (lf 3293509) (lf 8560262118987189125158) (lf 3293509) (lf 3293509)))) (node (node (node (lf 4630814725) (lf 107212048007184) (lf 4630814725) (lf 4630814725)) (node (lf 8412526037914533249156) (lf 9297870665461944008728) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 98531217821732469624815622) (lf 1135001672419475500) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 68726792478765) (lf 7969885227341442498568) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 9597722763) (lf 810740302842593320) (lf 9597722763) (lf 9597722763)) (node (lf 15906218125) (lf 7084261378811794538524) (lf 15906218125) (lf 15906218125)) (node (lf 130856783528134) (lf 9298023804341949300790) (lf 130856783528134) (lf 130856783528134)) (node (lf 135805122822326) (lf 140747018469390) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 79724123619464) (lf 963880284506996808) (lf 79724123619464) (lf 79724123619464)) (node (lf 1098981675319459988) (lf 6715371534432717832222) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 778267) (lf 1130531059349127182) (lf 778267) (lf 778267)) (node (lf 3277079) (lf 2097232) (lf 3277079) (lf 3277079))) (node (node (lf 1677893641) (lf 6641602564839673528336) (lf 1677893641) (lf 1677893641)) (node (lf 4362575925) (lf 7084360464600666636328) (lf 4362575925) (lf 4362575925)) (node (lf 1990887) (lf 140754334285892) (lf 1990887) (lf 1990887)) (node (lf 3424599) (lf 9003056050843736145988) (lf 3424599) (lf 3424599)))) (node (node (node (lf 4764803079) (lf 107212584878104) (lf 4764803079) (lf 4764803079)) (node (lf 8486322024707362447522) (lf 8264916047727113371672) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 44535120453641) (lf 7896026214343152943150) (lf 44535120453641) (lf 44535120453641)) (node (lf 1135037413930598572) (lf 6051198665889813790732) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 95117487743115) (lf 107213927055404) (lf 95117487743115) (lf 95117487743115)) (node (lf 8781505959233624260750) (lf 6420241642551826022428) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1089988771729391762) (lf 963875879145537600) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 1711436585662906428) (lf 10066984982) (lf 1711436585662906428) (lf 1711436585662906428))) (node (node (lf 10182836929063844724740) (lf 16912449603) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 1107989974220161174) (lf 783713201681711134) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1810525) (lf 11006148635) (lf 1810525) (lf 1810525)) (node (lf 3326245) (lf 17181818990) (lf 3326245) (lf 3326245))) (node (node (lf 1302683) (lf 810727102864588816) (lf 1302683) (lf 1302683)) (node (lf 12684992669) (lf 8265006128515753967656) (lf 12684992669) (lf 12684992669)) (node (lf 7852564549) (lf 1130533263338471512) (lf 7852564549) (lf 7852564549)) (node (lf 3228003) (lf 1153049062452035672) (lf 3228003) (lf 3228003)))) (node (node (node (lf 13356032135) (lf 864776894657355804) (lf 13356032135) (lf 13356032135)) (node (lf 92919941079177) (lf 7896017195049270280216) (lf 92919941079177) (lf 92919941079177)) (node (lf 128106595147973) (lf 138550143057966) (lf 128106595147973) (lf 128106595147973)) (node (lf 1941737) (lf 7969732107153134878732) (lf 1941737) (lf 1941737))) (node (node (lf 25840603750407) (lf 864790095440904244) (lf 25840603750407) (lf 25840603750407)) (node (lf 1581201) (lf 6715425576528734748700) (lf 1581201) (lf 1581201)) (node (lf 118211661586583) (lf 1008923970718318668) (lf 118211661586583) (lf 118211661586583)) (node (lf 17249050817) (lf 129753378816036) (lf 17249050817) (lf 17249050817))) (node (node (lf 47832447000599) (lf 5829873768000938803216) (lf 47832447000599) (lf 47832447000599)) (node (lf 532533) (lf 864777994974527518) (lf 532533) (lf 532533)) (node (lf 6376054815) (lf 16846225512) (lf 6376054815) (lf 6376054815)) (node (lf 3277113) (lf 8560181053094384680996) (lf 3277113) (lf 3277113))) (node (node (lf 10551960965571011592206) (lf 109960827043856) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 12953575583) (lf 6641611587432091074604) (lf 12953575583) (lf 12953575583)) (node (lf 7047274535) (lf 8707493781512778776584) (lf 7047274535) (lf 7047274535)) (lf 3285391))))) (node (node (node (node (node (lf 155655) (lf 3187075) (lf 155655) (lf 155655)) (node (lf 999886538786652302) (lf 1134986279256686608) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1581121) (lf 7895990184446622285868) (lf 1581121) (lf 1581121)) (node (lf 7986798631) (lf 90169080578056) (lf 7986798631) (lf 7986798631))) (node (node (lf 40134926082057) (lf 10940022812) (lf 40134926082057) (lf 40134926082057)) (node (lf 128104447385737) (lf 819738700165857304) (lf 128104447385737) (lf 128104447385737)) (node (lf 128107668906181) (lf 7379517383576880857140) (lf 128107668906181) (lf 128107668906181)) (node (lf 7852679219) (lf 7969741114352389636108) (lf 7852679219) (lf 7852679219))) (node (node (lf 87420906365063) (lf 864791194952532022) (lf 87420906365063) (lf 87420906365063)) (node (lf 7717953587) (lf 7896017197248293535772) (lf 7717953587) (lf 7717953587)) (node (lf 8191327264458147414166) (lf 1130480481410842632) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3187075) (lf 108862791794726) (lf 3187075) (lf 3187075))) (node (node (lf 84023517546408279848181766) (lf 6715317483540607893520) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 532521) (lf 900806791993557022) (lf 532521) (lf 532521)) (node (lf 1827031) (lf 16846323828) (lf 1827031) (lf 1827031)) (node (lf 3522875) (lf 8781623046772594769956) (lf 3522875) (lf 3522875)))) (node (node (node (lf 7158066364012550996100) (lf 734170311808974864) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 55528894341157) (lf 8264843990133075312664) (lf 55528894341157) (lf 55528894341157)) (node (lf 11953940559313576148996) (lf 105564659515436) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 15638257833) (lf 8560036922513145774088) (lf 15638257833) (lf 15638257833))) (node (node (lf 110511187435657) (lf 89620801486878) (lf 110511187435657) (lf 110511187435657)) (node (lf 11068532857727317475340) (lf 963853888912982040) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 59928551661581) (lf 1135006070465986612) (lf 59928551661581) (lf 59928551661581)) (node (lf 1135041812513980596) (lf 129751902421006) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 44531361898505) (lf 13087801408) (lf 44531361898505) (lf 44531361898505)) (node (lf 134702322573477) (lf 963856087936237596) (lf 134702322573477) (lf 134702322573477)) (node (lf 119311441666201) (lf 10403020812) (lf 119311441666201) (lf 119311441666201)) (node (lf 3162383) (lf 118760544075846) (lf 3162383) (lf 3162383))) (node (node (lf 7895918115861830975622) (lf 8264852992934283558928) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1564851) (lf 94569274638376) (lf 1564851) (lf 1564851)) (node (lf 140752589668568) (lf 1130538757541249062) (lf 140752589668568) (lf 140752589668568)) (node (lf 3260743) (lf 7969885260326791331908) (lf 3260743) (lf 3260743)))) (node (node (node (lf 10000375941) (lf 1135014318145765392) (lf 10000375941) (lf 10000375941)) (node (lf 56628540203047) (lf 7379454317788934766616) (lf 56628540203047) (lf 56628540203047)) (node (lf 15503909063) (lf 9298122878036193493036) (lf 15503909063) (lf 15503909063)) (node (lf 13429788191944845590572) (lf 1062924286098538504) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 7453250302387237781643) (lf 107213658619944) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 61026049777679) (lf 9297870667660967264284) (lf 61026049777679) (lf 61026049777679)) (node (lf 1071978770662473870) (lf 1008906378532192310) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 7986815065) (lf 134150351650836) (lf 7986815065) (lf 7986815065))) (node (node (lf 10134659219) (lf 1597516) (lf 10134659219) (lf 10134659219)) (node (lf 7986405399) (lf 7895963155152276619294) (lf 7986405399) (lf 7986405399)) (node (lf 2056413) (lf 1130494775867523092) (lf 2056413) (lf 2056413)) (node (lf 3522845) (lf 135254426697816) (lf 3522845) (lf 3522845))) (node (node (lf 119307280507017) (lf 94567664025616) (lf 119307280507017) (lf 119307280507017)) (node (lf 4094074909) (lf 8264952085320225423400) (lf 4094074909) (lf 4094074909)) (node (lf 1925283) (lf 1130534361642156102) (lf 1925283) (lf 1925283)) (node (lf 3539291) (lf 1098987168514834502) (lf 3539291) (lf 3539291)))) (node (node (node (lf 4764917767) (lf 963853888912908312) (lf 4764917767) (lf 4764917767)) (node (lf 2751782949) (lf 7379481339386699038744) (lf 2751782949) (lf 2751782949)) (node (lf 57729796874309) (lf 7896071250339426730030) (lf 57729796874309) (lf 57729796874309)) (node (lf 1958123) (lf 9395896332) (lf 1958123) (lf 1958123))) (node (node (lf 95118293049477) (lf 1135001675037114412) (lf 95118293049477) (lf 95118293049477)) (node (lf 1433769) (lf 94568469331996) (lf 1433769) (lf 1433769)) (node (lf 65426780905495) (lf 138551351017536) (lf 65426780905495) (lf 65426780905495)) (node (lf 9445872513900345131228) (lf 7305649325995941199894) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 99516339658901) (lf 5829855753602429288464) (lf 99516339658901) (lf 99516339658901)) (node (lf 3691421737) (lf 7379508364282998194206) (lf 3691421737) (lf 3691421737)) (node (lf 6241755165) (lf 13154607172) (lf 6241755165) (lf 6241755165)) (node (lf 3326247) (lf 7305658340891777351716) (lf 3326247) (lf 3326247))) (node (node (lf 10478164998020038606868) (lf 7379517363785671557136) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 4362592303) (lf 8265042157312772997160) (lf 4362592303) (lf 4362592303)) (node (lf 15638241477) (lf 1130537662458789992) (lf 15638241477) (lf 15638241477)) (node (lf 3211625) (lf 9076897093423981297774) (lf 3211625) (lf 3211625))))) (node (node (node (node (lf 1204357) (lf 3416479) (lf 1204357) (lf 1204357)) (node (lf 1335331) (lf 9298167898639304491024) (lf 1335331) (lf 1335331)) (node (lf 140750441922748) (lf 7379508371979579588652) (lf 140750441922748) (lf 140750441922748)) (node (lf 15638257831) (lf 9127460872) (lf 15638257831) (lf 15638257831))) (node (node (lf 79791760605869320014209030) (lf 1008895937198424092) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 90068884478223274941366282) (lf 9297978751853001097240) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1044953874296258756) (lf 7379562419573154644020) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 16443662515) (lf 1062926485121794060) (lf 16443662515) (lf 16443662515))) (node (node (lf 11745239183) (lf 13087719478) (lf 11745239183) (lf 11745239183)) (node (lf 12148170899) (lf 7896026204447548293148) (lf 12148170899) (lf 12148170899)) (node (lf 9076798001593970114710) (lf 1130493675550572552) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3260675) (lf 129753513033766) (lf 3260675) (lf 3260675))) (node (node (lf 87421443301511) (lf 85771570872336) (lf 87421443301511) (lf 87421443301511)) (node (lf 516157) (lf 1008893184392658974) (lf 516157) (lf 516157)) (node (lf 53332690018385) (lf 2097179) (lf 53332690018385) (lf 53332690018385)) (node (lf 3473729) (lf 9076843009546522525732) (lf 3473729) (lf 3473729)))) (node (node (node (lf 2483101701) (lf 878288798419763216) (lf 2483101701) (lf 2483101701)) (node (lf 99517145063557) (lf 6420178589958019465240) (lf 99517145063557) (lf 99517145063557)) (node (lf 1026930679425286276) (lf 900814488574951468) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7449976939) (lf 882780299124572168) (lf 7449976939) (lf 7449976939))) (node (node (lf 7379382255801213173892) (lf 13087522846) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 11611234469) (lf 123155503644696) (lf 11611234469) (lf 11611234469)) (node (lf 100344827939109294114947084) (lf 8265105214304626065460) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 974903) (lf 7231862345302922264590) (lf 974903) (lf 974903))) (node (node (lf 1225023080250851340) (lf 1008913531800387648) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 134702859460757) (lf 123155772080156) (lf 134702859460757) (lf 134702859460757)) (node (lf 119311374549144) (lf 1130512367516958732) (lf 119311374549144) (lf 119311374549144)) (node (lf 3457297) (lf 17181491270) (lf 3457297) (lf 3457297))) (node (node (lf 7896026205551422750854) (lf 7084306408210998558736) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1466539) (lf 6715398561528040243240) (lf 1466539) (lf 1466539)) (node (lf 106994141370981130044981282) (lf 138001863278660) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3391821) (lf 1044942872669454404) (lf 3391821) (lf 3391821)))) (node (node (node (lf 13221666949) (lf 783709901133471768) (lf 13221666949) (lf 13221666949)) (node (lf 100617059377319) (lf 6420241640352802766872) (lf 100617059377319) (lf 100617059377319)) (node (lf 1646665) (lf 810743595539005486) (lf 1646665) (lf 1646665)) (node (lf 16980484331) (lf 8560262102494514708488) (lf 16980484331) (lf 16980484331))) (node (node (lf 24740957921293) (lf 1134999476013858856) (lf 24740957921293) (lf 24740957921293)) (node (lf 11745452199) (lf 7084306414808068325404) (lf 11745452199) (lf 11745452199)) (node (lf 53331750363153) (lf 138550679928886) (lf 53331750363153) (lf 53331750363153)) (node (lf 958569) (lf 7969732111551181389844) (lf 958569) (lf 958569))) (node (node (lf 7748434236364146507923) (lf 138549404860492) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 93696104730988573316399126) (lf 7084324430306089467934) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 2056415) (lf 1130538756333289492) (lf 2056415) (lf 2056415)) (node (lf 3490079) (lf 134155988795496) (lf 3490079) (lf 3490079))) (node (node (lf 118757524684948) (lf 7379481334988652527632) (lf 118757524684948) (lf 118757524684948)) (node (lf 8389107741) (lf 819747496258879528) (lf 8389107741) (lf 8389107741)) (node (lf 7315726437) (lf 138003205521488) (lf 7315726437) (lf 7315726437)) (node (lf 3440993) (lf 1044953867785797712) (lf 3440993) (lf 3440993)))) (node (node (node (lf 11208302727) (lf 1135014318682636312) (lf 11208302727) (lf 11208302727)) (node (lf 7046766631) (lf 8264925054926368129048) (lf 7046766631) (lf 7046766631)) (node (lf 57729259970569) (lf 109962840309806) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040960233) (lf 130851279847436) (lf 16040960233) (lf 16040960233))) (node (node (lf 774704907479523466) (lf 95668450983982) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 12953428137) (lf 6641611578635998052380) (lf 12953428137) (lf 12953428137)) (node (lf 119311441748167) (lf 1008916274136842312) (lf 119311441748167) (lf 119311441748167)) (node (lf 9335178535360133824700) (lf 9076897045045469675542) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 810733705035423890) (lf 6715299469142098378768) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 4362526745) (lf 8264952079822667284510) (lf 4362526745) (lf 4362526745)) (node (lf 16980353181) (lf 16845946950) (lf 16980353181) (lf 16980353181)) (node (lf 3457325) (lf 1153012775078117412) (lf 3457325) (lf 3457325))) (node (node (lf 846763051944411276) (lf 9297978747454954586128) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 4228309023) (lf 1008898681950797864) (lf 4228309023) (lf 4228309023)) (node (lf 15906676901) (lf 1130537662861443182) (lf 15906676901) (lf 15906676901)) (lf 3195245)))) (node (node (node (node (lf 1204359) (lf 3359103) (lf 1204359) (lf 1204359)) (node (lf 417827) (lf 6420169582758764707864) (lf 417827) (lf 417827)) (node (lf 680003) (lf 8264952087519248678956) (lf 680003) (lf 680003)) (node (lf 16577781959) (lf 17180983304) (lf 16577781959) (lf 16577781959))) (node (node (lf 110511187370119) (lf 783715955963707422) (lf 110511187370119) (lf 110511187370119)) (node (lf 11745452171) (lf 7896071238244798824472) (lf 11745452171) (lf 11745452171)) (node (lf 1044953874296258696) (lf 8265006135112823734324) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 8389566579) (lf 1153051256375050252) (lf 8389566579) (lf 8389566579))) (node (node (lf 96217938911367) (lf 1135007169977540662) (lf 96217938911367) (lf 96217938911367)) (node (lf 3557187621) (lf 105563585773596) (lf 3557187621) (lf 3557187621)) (node (lf 5973401673) (lf 137997836746760) (lf 5973401673) (lf 5973401673)) (node (lf 3449251) (lf 108864805060676) (lf 3449251) (lf 3449251))) (node (node (lf 118207768879239) (lf 6346391609265000529936) (lf 118207768879239) (lf 118207768879239)) (node (lf 516123) (lf 138549069316126) (lf 516123) (lf 516123)) (node (lf 1585320401457315920) (lf 1130537657895387172) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3178821) (lf 9002893904764476096550) (lf 3178821) (lf 3178821)))) (node (node (node (lf 4630618117) (lf 864780748316999696) (lf 4630618117) (lf 4630618117)) (node (lf 6641602578041397330052) (lf 86871619387416) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 12027736550504451858498) (lf 11543347244) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 9224444023324234301610) (lf 9002893888271801679880) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 7379454317793767399556) (lf 774711505823563816) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 11611185293) (lf 9298167903037351002136) (lf 11611185293) (lf 11611185293)) (node (lf 13624729743) (lf 105565330604086) (lf 13624729743) (lf 13624729743)) (node (lf 135805928259766) (lf 9002749776382260445198) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 9731956877) (lf 13423108168) (lf 9731956877) (lf 9731956877)) (node (lf 1098981675319574676) (lf 9298167905236374257692) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 761939) (lf 1130538755796418572) (lf 761939) (lf 761939)) (node (lf 3162391) (lf 15972810832) (lf 3162391) (lf 3162391))) (node (node (lf 48929945346069) (lf 8264898028930557345808) (lf 48929945346069) (lf 48929945346069)) (node (lf 2056347) (lf 8264925063722461151272) (lf 2056347) (lf 2056347)) (node (lf 1876163) (lf 1130534361507938372) (lf 1876163) (lf 1876163)) (node (lf 3244369) (lf 8560262135479863541828) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1006706695) (lf 864774695634100248) (lf 1006706695) (lf 1006706695)) (node (lf 127005875364007) (lf 774702703892070424) (lf 127005875364007) (lf 127005875364007)) (node (lf 40136939708425) (lf 7084369475098456277038) (lf 40136939708425) (lf 40136939708425)) (node (lf 15906676909) (lf 9076897037348888281096) (lf 15906676909) (lf 15906676909))) (node (node (lf 42334217674757) (lf 819749701120606252) (lf 42334217674757) (lf 42334217674757)) (node (lf 16040452263) (lf 7895963154052764991516) (lf 16040452263) (lf 16040452263)) (node (lf 1728595) (lf 109964048269376) (lf 1728595) (lf 1728595)) (node (lf 2056435) (lf 1153056754470141972) (lf 2056435) (lf 2056435))) (node (node (lf 29139004497941) (lf 15033172035) (lf 29139004497941) (lf 29139004497941)) (node (lf 135801968320663) (lf 9297933719155262193694) (lf 135801968320663) (lf 135801968320663)) (node (lf 2056395) (lf 1130531059885998102) (lf 2056395) (lf 2056395)) (node (lf 3227941) (lf 135255768875116) (lf 3227941) (lf 3227941))) (node (node (lf 237595) (lf 9297942718657935556624) (lf 237595) (lf 237595)) (node (lf 12685058221) (lf 864783492532666408) (lf 12685058221) (lf 12685058221)) (node (lf 7852630117) (lf 138005219033168) (lf 7852630117) (lf 7852630117)) (node (lf 3539297) (lf 140751984590928) (lf 3539297) (lf 3539297)))) (node (node (node (lf 13355835527) (lf 774708756574732316) (lf 13355835527) (lf 13355835527)) (node (lf 57727112224777) (lf 7379508360984463310872) (lf 57727112224777) (lf 57727112224777)) (node (lf 57730333745161) (lf 1135002771931103278) (lf 57730333745161) (lf 57730333745161)) (node (lf 1958121) (lf 6125057699778824273932) (lf 1958121) (lf 1958121))) (node (node (lf 25839664226315) (lf 1008913530592428078) (lf 25839664226315) (lf 25839664226315)) (node (lf 1417361) (lf 7895990175650529263644) (lf 1417361) (lf 1417361)) (node (lf 119311441649815) (lf 14362001484) (lf 119311441649815) (lf 119311441649815)) (node (lf 210014103650366) (lf 11006509092) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 1237015) (lf 83572547584016) (lf 1237015) (lf 1237015)) (node (lf 450585) (lf 7896026205547059920926) (lf 450585) (lf 450585)) (node (lf 794719) (lf 14496784472) (lf 794719) (lf 794719)) (node (lf 3277107) (lf 8707745998485074772004) (lf 3277107) (lf 3277107))) (node (node (lf 8117414155484147122316) (lf 8265006115321614434320) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 516127) (lf 8265105207707556298792) (lf 516127) (lf 516127)) (node (lf 1892455) (lf 76974940848136) (lf 1892455) (lf 1892455)) (lf 3162479)))) (node (node (node (node (lf 1335435) (lf 3473791) (lf 1335435) (lf 1335435)) (node (lf 1466531) (lf 7379400274593406222360) (lf 1466531) (lf 1466531)) (node (lf 1728707) (lf 7896026213243641315372) (lf 1728707) (lf 1728707)) (node (lf 1908841) (lf 9002749773083725561864) (lf 1908841) (lf 1908841))) (node (node (lf 92919001325701) (lf 819744752982736926) (lf 92919001325701) (lf 92919001325701)) (node (lf 1417261) (lf 109961363914776) (lf 1417261) (lf 1417261)) (node (lf 59928551710789) (lf 8265042163909842763828) (lf 59928551710789) (lf 59928551710789)) (node (lf 138554908754148) (lf 108861181181966) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 6420178585566483398790) (lf 105564055633984) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 7852171301) (lf 900805692481929244) (lf 7852171301) (lf 7852171301)) (node (lf 6510288921) (lf 1130534357481406472) (lf 6510288921) (lf 6510288921)) (node (lf 3178761) (lf 129755526299716) (lf 3178761) (lf 3178761))) (node (node (lf 100615985488007) (lf 7084261372214724771856) (lf 100615985488007) (lf 100615985488007)) (node (lf 1548467) (lf 6641602578033813061672) (lf 1548467) (lf 1548467)) (node (lf 1153045214564942040) (lf 1130531060959739942) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3342661) (lf 9003056034351061729318) (lf 3342661) (lf 3342661)))) (node (node (node (lf 9463472261) (lf 10939924496) (lf 9463472261) (lf 9463472261)) (node (lf 8412526040113556504708) (lf 6346436649659320827928) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 14430052551) (lf 117659287601196) (lf 14430052551) (lf 14430052551)) (node (lf 68726792429645) (lf 8560181037701221892104) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 11476770955) (lf 819747502097350696) (lf 11476770955) (lf 11476770955)) (node (lf 130303739076749) (lf 711654508132024348) (lf 130303739076749) (lf 130303739076749)) (node (lf 122059348295822) (lf 900819986133090358) (lf 122059348295822) (lf 122059348295822)) (node (lf 1112522164304265398) (lf 9076897040647423164430) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 1204243) (lf 1135017070347386952) (lf 1204243) (lf 1204243)) (node (lf 1499191) (lf 7084306415907579953182) (lf 1499191) (lf 1499191)) (node (lf 12765570287955020955674) (lf 1130533258372415502) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 3375389) (lf 127557845188696) (lf 3375389) (lf 3375389))) (node (node (lf 5972893717) (lf 6715389541134645952528) (lf 5972893717) (lf 5972893717)) (node (lf 4362575917) (lf 7379508369780556333096) (lf 4362575917) (lf 4362575917)) (node (lf 1892547) (lf 138001997496390) (lf 1892547) (lf 1892547)) (node (lf 3490135) (lf 9003074065242245660740) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1543626759) (lf 10939990040) (lf 1543626759) (lf 1543626759)) (node (lf 8486285992611741450374) (lf 9297933715856727310360) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 57730333745223) (lf 8264961095818015064110) (lf 57730333745223) (lf 57730333745223)) (node (lf 1957999) (lf 90169349013516) (lf 1957999) (lf 1957999))) (node (node (lf 95118293049483) (lf 11543085091) (lf 95118293049483) (lf 95118293049483)) (node (lf 11745468585) (lf 6641602571436743295004) (lf 11745468585) (lf 11745468585)) (node (lf 1761367) (lf 1008911876090331200) (lf 1761367) (lf 1761367)) (node (lf 1711436585126035516) (lf 135249997512726) (lf 1711436585126035516) (lf 1711436585126035516))) (node (node (lf 86321931657363) (lf 16913031292) (lf 86321931657363) (lf 86321931657363)) (node (lf 1107986125593821334) (lf 95668115193886) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 6510321741) (lf 16845668388) (lf 6510321741) (lf 6510321741)) (node (lf 3162407) (lf 135256305746036) (lf 3162407) (lf 3162407))) (node (node (lf 1269907) (lf 98965710602256) (lf 1269907) (lf 1269907)) (node (lf 16980091053) (lf 9298023796645367906344) (lf 16980091053) (lf 16980091053)) (node (lf 7852564517) (lf 1130537661385048152) (lf 7852564517) (lf 7852564517)) (node (lf 3260771) (lf 1153056759033544792) (lf 3260771) (lf 3260771)))) (node (node (node (lf 1122313) (lf 864780749122306076) (lf 1122313) (lf 1122313)) (node (lf 11342766217) (lf 8264952076524132401176) (lf 11342766217) (lf 11342766217)) (node (lf 110514274869385) (lf 8265105211006091182126) (lf 110514274869385) (lf 110514274869385)) (node (lf 2105581) (lf 8560027917512914272268) (lf 2105581) (lf 2105581))) (node (node (lf 9961376916589078724614) (lf 12080930868) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 864786797510852752) (lf 7084360458003596869660) (lf 864786797510852752) (lf 864786797510852752)) (node (lf 135804653068487) (lf 1135024762163740748) (lf 135804653068487) (lf 135804653068487)) (node (lf 141304224555201) (lf 130852890460196) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 47832447049751) (lf 6198808649475800924176) (lf 47832447049751) (lf 47832447049751)) (node (lf 3557105689) (lf 105563719991326) (lf 3557105689) (lf 3557105689)) (node (lf 778271) (lf 15838961772) (lf 778271) (lf 778271)) (node (lf 3359035) (lf 9002902910864219226148) (lf 3359035) (lf 3359035))) (node (node (lf 10551960982613777399830) (lf 8265042144118633463824) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 12819292335) (lf 6715398563727063498796) (lf 12819292335) (lf 12819292335)) (node (lf 7986864231) (lf 78074452492296) (lf 7986864231) (lf 7986864231)) (lf 3342703))))))
set_option maxRecDepth 524288 in
private def p30513 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x182c2409062a20f180421d42b385a20acc061829ca20b15ac83842618436098284fc7a321350246109805b011f181c84f4001811e00040485103882200c421344878832121a280c5010ab544063a0874aa1ff0a641dc50fd80621772243c04f090d43ee10986090495121e2438430a12b084c0dc8343212a023a87cc7a921e6092287bc7890f56426a87ac2d705010aee15d82b1077143ce3e487648e0f1c1c3cb50f1857a03b2875d07b0fc9420e2e1869e8bbb10442ee84268a1b106c23f90828a17142c2a5850c8f4f1a2c2f885cc89cf1044033845509ce43ac3d38184a1df14cc21f852ca1db17c484250078832401a002c059030a001404647a7867a1e9a875c60509ce10f2391c7c90e4543a60e3806d01650d8630b807108990d7e1af83a706c1439e01f8135215543962f2862a81e7084407950e3835606a4007810d015d1ca64018728a1c317242de90df89ee113286ec21304da0924849808ca1b7172c2de82d500ea097a39ec213028206d41a1824b030a1d8c19ec7fd0e790ce619e839f067143660ec857707ee1bd47fb81fea1af161c21f8504a08f01f482350d58326162428450d38b061692868d0d119320f3460650d187860ef41df8c18835b06f40e08ec4835306b400b81a8a19f433c13c82731df5433e70982751c0d43367b08f0506463b2a865c219009208da864c3e90af212ca354c38b070e29d2351c6a90b6a1a8a863c56b0df61692862c56501a61bb432182a9218720443b7c8010edd430634c8ce6a17f131425e80c5023d42f614682cca17717d411f50b9817a03a21d1c68b0d41082e1d1839d0b0a082a85bc113004d098e200840304c542d61ff8358a167172c01350b1828e069a802d005059942be0698b288fd71e243f54fd38e0e1f92114cfd31fb21b447e74035842200d415082289fa71b4c3678fd2a15b02f408f50ab817a03b235ec6d50e051ae635c85bd0d79406e0ee901b0ab542a610d861904c516a62a08545097910ce20c84328413162c10445a78b5215042d350a78ada41c23c3c39b0f2a1e1a3bdc81d100a1dea852c4190be210ca829c40320a507d60ed81f4a14716142d050a1817a03aa149c21d0526009a845c05d2115427e1a2824a8f431c7c383c7070f4210ea84ec0190b99426e304843b882610ea215c4190855426620980690879425e18683b8a12b092c849c75f0e3d13c60a684f109b942462c184bea11f277c34c8a0c8eab1d544048720a11b1d7c3f2508b882610ec04590898f42201c38f508788ea116c68a4d4d863a3532842c4190912420e0228430a103173436b86910ab541fe347869ea0fb0e6c3c588190efd10962088424886f104c21b507b900e1e8283cc345179941de1088228a0eb1a7c346c6d70d1941ce20885d308ce1092838c5830b411a36346855a81e70c742ea8039045503be077800d01e541be266812ea013100480444b38966164a836c1d907de05e40ff4fdb87ce3f6a378c6ad0de11bb61e686430dbd14e62ca84b388121f4c3ea8790895b07741044175895a14e4259416f8daa1bac376868b0bd6173205bc16f001e05d205ac0b7001602d2835c06d01691c2e027842c8e1300243858708a0d31654832c6f71e0f205c3e54e9f8bce10aa1abc05900b6017402b805520ca3a7c76d8f0705aa0a0479483570c3241a21abc2811e52086c131835720d31b2479650678baa08a2832c12900b23b74094805b00ae01547508f0905aa0a048288f3306ae1b2479d506389ea1132830c60f04c10a0610d860f0502097a82fc30d06b53f6e1e184089fab3f547e786cb1fb53f5636986c91fa91df63fe877ca0bb1b1c752473390121cca3fbc8070fed10be2fa8051085d1e763e4879c8ebb20243aa46bb89ea1aea38ac7150eb9416e01380c783c2031a82cc2d3059e0ee238ec7510b2a1c743eb5055803a06ba3a4d0550e91415e10d82629fe315b47f8505590321f2a829c58b03ba047410550518436186c131503f83b640fa39ac7fd0e691fc640187f0a09f1a2c34f504d8ad60f6c825c6d50dd941264048798a08f186c13050458fe2200c3cd50438e821f323b6c80f0ed9410640687cc8f731ee440c880a8f7f1f543df47178e2e1ef281bc1db206d40fe1e981f4a07b1e743e4875aa077064c0e950378ade40da81cc79910121f9a81bc3e103e940d61f583f518c140ce34c83c90db940c62d886b6a05f1b3c3688f3ea05b3d143698f4ea0571c6c4095029902e202a813c81b101a407e1e3901e86c70d8c1d782dca04b087410f83b8a0471b0c3608f3ea04309ac781501f8ad21a6436e47198e321cbc097501d8f1a1d064078740a03705341045019883a107c2ad5017861a0a441eb83b8a02b075c2b481e6a02720343c6501187b2403e0b381f2a01b07d40f883d902e1402e2b486dca01307740c88208a00f17c4218475f900e1d7a3c9c71d0f251f6638387d90b5d401637b881f0ee720043b9477190321dc2801c147004d40060ee820a9fff08bc145480d901e20327fec1d907d210241008ffb8f163fe640c87489fef20843a7c7d50e9d205e40c88169feb10247f9c81710321e2a7f8c3dd03e93fbe1f387458782075c20480cf0f2207a438dc71b0e891cb63a0880f0e5907ce0ed81f29fdb075c2b183c103cd16660ec857907d207fa2cbc5990a6a165a7f5c49b0979) (ReplayFast.packedGroup 6 0x9fc058517d87a607ca8bdc3fd040945e63698eb2a2ef10041025175868643da8aac07106c220048aa5173861e053a8b6cef722da45bc01f842ca2e30c4c0a7516f9cbe3bdc8af916d1de6128c676516da2da3bd42288ef2a2db01c44008ef308ce3bea386c7290e1945ae2a685a08e0f00dc8ab85fb0e0d45a613f806f20cd459e2fd8063006e1c1c8ab51658f6e1e6a7bac2070a963dd28b1c585040d4586778916106863b628b0d16104de3bea8b0d0f71de9457e022842ca2a73e0c1378f68a0b701c4400502d8bce10c27bac205040e0e9c1d4854d029e416a1b1c3ff06c51fae2c582068b5716ac2124531a2be14c43f5803f22a63bda298c06d1eea20043f58045001e3bdc81681c7034e06ac200853120013dd67ba915f80da1fac00788189eeb3bdc3f5800f008a00fc7ba9153813627f4806ce9b024a397a7bac06d1eea454c3fc88031032071c8068f82a2bb40e48ac5153a2a63df42338f709eeb11c42328f74a2b745642e9803b0fce41248864aa18a26147c55051598ba6188a879d0f321f5455e2519072a2a7116c2288f748fd701b43f590e922a6200426086751e091fae14487eaa18b431484d47eb8fd601b48a981c7015e455c036827f02763a6c40c8ef51de2397c031813f028e104c109909b01723b043d180330e11455e3fc91559df61b247814f8f8d961b4c7c751539df2452e3698efaa28b051c40c47eb8fd6071c29748078a96154c25f47eb9dee0994144827f100e1fe43f584711df544e606d8026a2331004871c585200143762b681f0900f201c7bd845b1f0543163d58767049142568388583227d419e16b902f8c2a097a816d02d1ef611447b9502d88ca11647b8500d9ed209bc3f547358e6a00223f5ceb31f063da47c580610fd6023a40cc1a703561004407c58b20011fae2fe80610eca1ea43f58f7b08b610ea403c47108b23df2401c61b08992006306844c8ffb41c42c191388fd71fe43648f8a829b40640a647e380f2452a3f0c07321c51f7e02d90dc8fbb09b484a47d583b640323e9c6010fd51f261e690c48f8f40bc81647c380ea45123d3c4190f4d1e5603491188423084483346f18af61bc20f3c1d703cd07ee0ec81fa84030764100422b842208aa0f4c1d703d107ae0eb81ea83cb075c0f244238822108a0ffc1d903fd07f60ec81fc849b084c126443d882610f2124c2130491109e23584268ea31e543a847478f2a1d1a398c7950e611e263ea87d286171e24185428f8f120a3a389c7890e251c463e487108f531f243d447b190021ec2397c8010e5d1de640787788ed3203c3b447af901e1eba3c0c8190f011c3e3fe870e8f6f200c3db4705900e1c122d7c7e30b5d1f063f085ae8f0b1f7c2d747838fba16ba29fc7c70a7d1e063e0853e8ef31f0c29f439b8f0a0e6a3bbc78307351da63c0839a86171de4185470f8eee0c2a147c769051d002638780088e1b1c3400447058e0a0022388c71100111c4e3898008a20f018c88351518ada428a870c07b21c143ee03490fa86c3106c1b042638436098a85dc219217500d62ed803489e3107c278509b80d2426a079c27501e51c2e20c870a9d3f106474f4ff183b63fc20a7c1df029d1a4e36b8692853b087414e425f8436097a12ec21b04b907be0ed81ee83e3076c0f841f783b607da11fc219047d08f610c823c8473086411c423b843208ea12dc21b04b510b620c842c8c6f1b6431b46eb8daa1baa374c6d50dd11b9e36a86e6889b106c22644dd883e137211bc219046d081e0ee8206841b0774106420583ba0812377c6d50ddd402e1e7900a8ff3185c3fc42b3843a0aca140c0750501414603e9050885f1064217514f80c601a4756514d875e0ea41ad514b8436096c0d1811ea293009c2df825ea0d709fc09c906aa28f0624013514584fe04e40585143827602b28a0c06f043609fc16a825ea27f151426144278076109a89ec483083613d41b0513b8a8244e62a284be8a631614298501787fe405a89bc31502e11d9e3c48766a1f309bc87c51118a86444289ac0b901fd44ce08f82ff215a030c898c67f058144be30886b4a11b4234311512d808a122487450698aee41a2875d0eb0c45139e1a384e6a257154c28744278822174c213414d8d1a156c0a684dca253052c2ad512784260b1c124510d8822109a125c213049543e610985fd22190ace31a82b2900b0f6c1dc47eb8426441c16390f88f4317ec3d047c5822a009a3dec4e90e4b14fc3de88050f8913fe39287eb0c4506de0a081b7030913ee27f84faa1bf01ec86f48098972156a3fcc41b00f6140c22647db8cca16bc3fc88090fb51cf6032873c8fdf20243f744c58cee1306260854d098944960fc81a68e4f201c39347fb90061fea891c1c9008202ca890c6650fff1d9c3c487fe890f179c243511f89f214ba3bfc8190efe0e6a88ec3d70675446e34586b4a21f443c88345ab8b5610ea21cc7250f121eac2098438a2330d0c87d51178392445602080aea1ef01a487b90faa08f086c8235113838602ca830c21b20c144462a08504a1ef43dc3b34431883210c2887c1010e521e9284fc5530a9a14123ccc799101201a484f4737900e1cda886c3430495023e109808ea21718bc324510989be1ae2104c2092159437e306841b0902437a140c2d5050143ce87987a889f713ec2ad50638836)) (q (ReplayFast.packedGroup 6 0xb6a1abc5d5005e1c8438f875d0ebe08441158709078a0a343bb4001811a0d5c00047778bfa016c384824b06060fb416687730eed3e1e3f486228e0b01d43824f85809208ea7c0c40b07711c362f0870c9eff16248004f7d84be405c1304f7b809a17cc198823c8f771eec2744f79809610b27b9c47b08613dc62fa805108653d9e14e83b89ecb00c404645b38b8616cc3524efb89ee11ec40144ff805617e409484ff011513ce27984ef0ab53bd616387089d5f17e47574ef3809e401a775c47d0861202625b88089dcf0c7c7734ee98bc21092773c5df04551806300802b0252422a772c30d06b93b8e0a384ac979b0d0c5e64ed98c06016c09382c70116424c1244ed18c36097a767c057220e42240444ecd80de02ca760c4252072188a75bc0650686092a75ac5f304791e963d287e69d670c341ff835c9d5b15042844e7f8b6208ea73ec18d029d39ee2f4823a9cbb152c2d0450189fa14023ffc5f504791f4e2fa823a8f6b45a426047b3856e08ea3d5c75d06d608aa3d2c75d04551d9e038848501611ca62c584ac8e4f011424580b08e2700f42ea86230fce1d7483b829f21cd1c3601e913704551c262fe827104911c1e30d810f04bd0b6e16d861520ad1c1616d902e8c6b45748ab413f8c6a04fa262c037094613122d5c76f0eed14c62c987790f99131626887b50f66412483d85aa849b0c3419941a98c32097a07fc2990b9903de2a585530985000e07b8435000614c407f848d1df21b4436581a881ff3bec36486cf1e06131478040f7800614c407f824d01ee1b243678f811efe131630c911a827f02fc14e40ff81fe04fc77a44218316009a126c24d1efa12347bd424d890612147c140f781ee14c209fc531090a3bea07fc61f229503de2418ef88007000c74d40a98a262822001c53100061214262408f8ffe0932001c003011e3bc477d8531089e426c3d5876700c63ab204cc4a120e5023e298808f09063bd2047c0991df1000e04c808f0a62113c77b806d01521c9c80680f700c61c140018f6b0e0e39da001c5310842018c77b841300da1c9c806844f0426182484d87a30f4a1eac82487290ece1c4c09f85d301fe000c88647058e0a3da42448f648e0b018c21a841300da1c9c22782130c12426c3d187a50f561ca43b387130e0a122473c813f22691c168a9918081ef03dc7b384831ed103de07b80a900da084c0308705090639ec7be470580c2084c7c187051cf903de384848301ed1c267bd847f1ee502a622781c71f063da48a986cf0bfa01843648f891f161c347c387d3058e3dec124847f0ebe46147b940998e1202a429885110842123c77d86cd0d8e3c0c04c8f008e1310d477d86c70d9a06a675984c081533bcc298847f1efa1b1c36680a91f0104fe8248061042607e40d381a9216204fc19f824d01f61c2473f8e790076397273fd15700663b3273dc7051cf51c4e03687271cfe02e407f81f9034e42c409f8ed100661c4a373c56b0dcd3ace781870d1e013ac603290f88e0b104405c9157006e1c143cb4727807e450a382c7270e0a03fc09f91249d5b43e476c408f8512023a07bc4891ee102a67bf870d0981026630b911a811f14c4132844f011e02647b591751efa120c7c18f8f0da2185c88d8f8c8133023c1328531089e02a4756834321ee026475840a9811e14c405480f70bf63d9c2418ec081ef03dc7b285d300be099422786d31ed2120c7b38eafa1d610ea07bc4891d8102a605485fd00be099422790f906861d943af87a90fca426c36980f70906451207bceb71ee502a6227847f0912017c87c87650f52426c3698f7a811f14c4132844f011e3ab475a85fd01323ac48a78fd31d5d028e83d909a8133120c8bc408f84ca14c4227808f1dd63b8c2fe80a31dce426c83d87e501324564772409989120262051ceeb090602663698ee8811f14c404c80ab0152028c132844f1d6603dc7678f8504ca023c7b38f6500c617ec8c3843a811f45b4030826522ce092c047833f2306426c83d87e522b21ae47bc51838d723e028b3c7650ebe1ea43f2909b228b45647b84ecf81ee3acc2988099015602a40518265089e3b3c7c2cf7d1ed643dc19f81ab003a0bc40764ecf89123b042448099015602a40518265089e45b43698f7b213643dc83d833f0fca06ac00e90f11f0a173c31140f79d6614c404c80ab0152028c227848308fe099477b8efb01ee3b063698f6881ef084c03085fd0da63dcc20885d31d6e0cfc0d5801d027e051c767803b1d8210943cb879b0ebe1c143db84d101ee0922760c4a101da0af47c24eb78bfa092c3af91849d6714c404c80ab04ca113c77b8eb3228a460c8c68eb71ece459c7b24eb784263b0475b84111ee1463673d8e771cf2462e2fd9189a136461e83d91858fca456275bc0b900c245b47608f71006e3ada8c1c44f04ca02ac8a284890da646067bd8f691d8239f28a2cf7d1ed639fc760c0610172049484d90f70f4a0cfc39481a903f203fa759c531013202ac0548ef709063aca75bd1570f2e1d7c382824b027e0cfc0d54eb39d66451476081bf1df13ace80689769d5f188c8ac85d10da63abc75b90ed1d65455e01b91568e1b1a2c89741018e1a0402816c045205945be33584c0a2db17f43048f7ca2c316c484251558c1618aa298d15522da45bc29884c5007e458409d917f80de) (ReplayFast.packedGroup 6 0x491201ec03d1dd143f623690fc8dc30f343704f73809e3dca77dc07b1df549ae1fe90e2a3ff162c94b51c58be249aa3e9c0510fa540b61ea91c49f1f15bc8ff4287850e3e3a245c48b2059200e03e8802a177014485d52a187ee3fe440b92a0a5470ff490b52a18afe4a6c0ff86ab02ee1422919c56724654a7e2b183c70a3e164c8219230a53b07d491780eca5370fdc37a516d879e15a43a0880d03ce45b48055299849e42d2858c57b21610d1e2bf8ff9102e07fc1a386f4a4ef159c93b52978806047410652958aee164a7f8c3dd1fe14a4e07291c8a5231f2c2c951778aea158c2c9453d834645da1a4c8170dee1bcc29e83490efd4a3e10080670261057626185450b3d00ce05c803302b94a362be817b03fd4a2e086813ca5131614943c7010b494a162c59283821a4002940c59324ff3c1c37a527d832210041ac527b8ad207a293ad275098549e638e8200a4ef03440f45275a15a01dc25e52738abe1652938c3e5051a0e6c937c341059149b6021828324b11c363ae870ca4d7013c21945e1807a1784886525d80da051c0e181aa875701ec3fc83aaa48b497417d9244a11b01a475743ab89ee0eaa124d08d049149a66b38d7708a635b2862c069218941de01e85e120ed427600d909ca18b182486252678bda012c21952658ba6109215fc049057d498e0269258a4c317b4215525f8332073a92ec1e103ba0b5408f42bf8bde0afc11d525b8272130a92cc2b9238d495e43c80cf11a549563aa80f28877115c21d524f81ea12fa922c2d500ea419c9274ba584d2022a569d245174a033c56952538afe08028b2d165084949462e782710c45493e2ac85511da212f2926c569079e1b7a768c07d1da1492e23a85d504ee13fa39ac57f23263fdc836460188ba18020aec73502b93f4e0dd84e31fa5492620d84bca48f27ec4c580d9138549164bf89b301b226aa89bc57f226d47e602691f88b87170c32e52438832106c24a50b383be07842e490b2a48309b40e0808ca47f16ec32e43b1868a2eea1d5c1df07560ec40ee835b035d48f62bc8748a477183c12f523989ea0d7291bc41b098d48d62fd908aa46703640f4516f887e04748b752318ac6446a917d037008e47a2916c19d0342009a915c57703ae158c3bc51f9866247e2914c6550c9e1732913c69b0d3a1732912c57723423c1c2c95223810204ca910c4010b12068c256521f8b7a16c4352521da06e15bc1f081f3008e10cc85286550ddd486e2008191040948662c48193040d485e2c4819309594856200819f0409484e2b19202a423158c901920fa086164a906c5632406482e8218594a413165c09787318e621f5a042c085026515362a9854d0a111d2610082ad8e92164a153c2ad07220a9a903c8171ff20fdc8e882010cbe03d4263512b8b0e44ac26352058d5605dc86c52038796033c0f4520182121124260425184a20d7a279c4f3097d47fe1f086eaa35f15bc8d751e98ade47a28fed07f066547ee0b38338a3630efc8d851f98be608fa8f5c56f23d547261ec91c8a3ef01dc22646ed8abe454c37651f58d1a13728f9c6ab06b5321e1be8371190d47c60cb81d2a3df15b480851ed903a1bd28f5c16723d30f840f951ab8ad646aa7f9cff30de9479e38085a6a38b15ac8e251e58ee20b2212ec61904b9478e2b09032a3c30a343e451df89b6053a8eec04101613a5e06c8e96a3b70f5482551d980ea096a8ebc56b21a5475614682430595474e3fc880306b547461fb91cf8afe1bda8e6c3170efd472e24e80c6a393059c0f751c78bde08ea8b6c15122d9471637f904a8d231a4426e51c38ad61bfc86951c187a2103a8dfc77f0ed60a928dec07904b546ee2f782388eeb1d3c3ba51b984860b228dbc56d21a546d628881d4a36717cc2f786eea3630a3415446e18c86159437051af87c2412a8d6c5650dd946ae37d90d2a33712748cd51a984aa42d232bc7110f81194632b86510b99461e2bd9186a34f1ab48d2c3eb0de9468e40b91a18aee424a8cfc139018d46361ef918c81bb038c06e519d845a0cca06ec0dd004d466e08280c6a3330c3419b51978bda10c28cac6ab02ee0d7a8c9c57f2125404e80986de8ef71dec37a4ff18ada3fc40f9804701be057c013518d8ad646328c8c61504b940be1ee902ea31f205c37b518d8df645728c3c6ad0de940be2b6902ea30b40dc2b782bd2095460e0b38336a30308b419a517981ca40da8bac4470b9945b634a8336a2cf1494838514f8ada453a8aec6592095454e40987890b21453e38090d2a29716148045145a1860a925adc3f507ee2d6a837c40320dd450e2898596a26f0fdc37a8ff7040144d634686a4a24b205c37a511b82ae079a87cc81b21ef203481950eba0521b72858c6b30de9424e1f886af0de94226181877ea07f40fc255506f8216438a82dc60f04b940fe3d887428f7f1efc410503d8be608e2257c8110f6212ba817c0e503e940360268236a00f05dc355835ca007190c74b4eed8ada40fa711c56d03e938161fc840e9c07034c07c820120de019e397874c80cb3bb4032806900ce380a032ceed1c4601947024eed80b2016c02e8eec9fa7016c2308609011a422421e4f8f8bd23e2e021823a9f13121482d45dd807a3b9c81e85dc83db011c0b981db03da156a402c07320051dde352869f0e130c3440242db80ea))) (q (q (ReplayFast.packedGroup 6 0x2f529a0ca8d06da292a95dcab719062e7495d8cd2a67b0c3c0a38332a6374cf4669531987861b72106c6bd1b2502ee106816723d202ea971c76f0e993df616481991ef947ce5aa92cd18114406095826d05913df6120835e841b048410680bb220203bc7be83db0daa0fac204878b0f1a205c9a38b2915d6034c971830d07fe4c045628d2724f641648f952e3841a3df41f5840925c61e32982c6ab24f544061068f7d07d610243c6874126364404971d347263144061f58f7d08121e2c7fc92cd0f1a1d043b8830d26822bac562828d25c53df61e083bf15d519361d3830f0c9718c4800420d85ca0bc405d9305061a19641ed86d50c9607740c8927d08020d7410d83b90c320a547be801b00ea489c10685410ddd192e1c383eb15b22edc5a48bef0782440496645ad8c9a16b4325535d8326073a9adc58710054ab61eb92ad066502ee05d8d04a6b30624318535788120dc41df8c20a6ab1bbc913829985324ba2042c4cb01094d4e7528506a6a34c0c93b5101a20249da9a7c04b01d14d363729019244d4d2e1178332a693088419a53478e824d029a2c24101ea0b229a1c16906654d061e092c8a67f0f0493b533d97f6090c6415329976e03e45a447f580d601cc0e647c5835e074205dd329017604843fa81db07b2059c1f587c5061a0ffc8c183330d2a17cc99e822f2392403c0768547052e0ee299ec3c304761024024878d03ee20342ae86dc8f8b04841e193290fea0fac204878d101a1f143c58817265e4ae45c79193198d4cee21f84c0a65f4cbc6105339832e1114285509390221b823fad32901760f0c1f587f5061a424c2045337a4f64cae7fb81fea1270ffc3c5878d1ff2205c3a09301263a15fc803d27b200e07fa3fad32901760fac1e184090f161e3440b87410fea42c499590930afe4b4498e509387d60f0c204878d0e821e2c40b90930fe94cd61108338a6574cac5995333843e4b9a994c2e501754b460c991fea3cb40ac92240bba5a202ec8f252e3880249f40c88241059203d410251e5a6520f0c1f584090f1a20343b6878b1ff20c3409092cd23ca0f640b391830f8a0ccc34a8b5504421b7414682a30aba4b8a8f2c3eb078610243c58ff9259a1e343a0931d07860fac204878b102e0c34200927d032209041ae86ab0dea15cc10680f523c902ee968830d0176460c34a83c307d610243c6880d0dba451e2ae901081770f0c8a38af907d602ec2045147a5a20f9c1eb830d078610243c5878d1ff2205c406916d26664b648a35333861a100493e819106ba1aac30c86f50ae614d410686dd02321a548c0825ea5a34c14968932998124ae463a52d1a5a24c141e184090f1a203409093290f8a4cd407c9332a66b4b441e184090f163fe4929933396aa4cc695c8b8ea65f464c5aa47c587b2472480785410aba1b7434a918323f60e9c3e252cd8afe4b32994d30525a20f0c204878d0e820dc43fa5147a4a62b12147c18f228d02ee2b483d7053e1e349948741101a491493b900b0dbe02ec2eb828ea60b0bc4982532d80d602c296ccac501f22be28f2c3c323ca3f6c3c692d918751c6638c874ca6574ac4622531d96aa4ac456250b798124ac457c47f5a63a3082318c119216d0a3e318828f0fea1922994c78d0f16075c8b683010efd4c9e1f982008f8b400402490aa8237046c3e241178ad20f3c99081e68223045c0885325846205a419c532384420cca990d02b201546c68d8931f8ede1d0a98ed2b116214c161c39304a6372be493b8c74a6330dc45885317a15a002c85553158d3e0cd2989c07904bd47961f38fdb051a47943c5531183c2156425e84c30886047a987c69f066d4c368228648a617058c0b58026a6131a7c19c530787120dc4546530586e22f52981d01d08114c060c891fea5ff3fec20452fd8be61a7a97dc38914b94be67fd8200a5ef0e1c1c48a4aa5eb48b425652f3871229ba088c111004d4bc60b08026a46f107491b469386221a4a977c335066e4bb6026823aa5d715942b48b28a5d3126c31b52e7861e009a972c78d0e824ac2971c0c903ed3a962a984bc9d3b3ccc77b826b1e113a6e74e8e9b04d63a9296ec1f325ba07d207fd02501fe0ee2970c0491cf54b461f392d0a5bf01d413052dd808e03b296dc1f503e6011c85552d9901a1d048d6927715d54b5e13b8ef6a5ab090c74e52d39d363a9413b826b1bfe4b0474e52d187ca317a967c31107714b3607c8200a59705fc0fd52c9965e49dc67c52c786220cea962d2ad06751d5e3f88756a493107492452c3803a06aa960c06f04b54afe061829ca557190c95552bd81a604ba95dc0f902f207ea95cc3c3235a1f2440a8395256f1e4c20452b588020ee23d9c0490f654ace0bf857d03fd4ac62b49202a55f1f4c11d804309314ab61d782c0a557034c15452a98cce19a42e652a787b207ca952c58709854a6e06992229c070fcc70144ff88ea13fa262c4510989423622d908ca4a317f4928524180b64902887c063221d3abe22d8eae8c6b119c31a47dd80b61f7294bc5f1085510ee02e843aa3070f648c1518587be461288dc3c7223500060158000a3030f5c8c0470780fa1c1a77ac05b1de9443601d910ca1e3012c8784aa18a362a82185c21706151c3e10b870e851f08541475233879648ca93dc57f253542c61f890b0a48b0f3c93d4ee980ea) (ReplayFast.packedGroup 6 0x4f0c1fa8a8d051a0c244598b8f074e0fe419a92cd216e08843a5876d198e034c32182a6971f2adc5378a3b079a0a341fa92cd0e961db49558aa8951b4f440f28309116629741ec8a8d05f22eac1b98c21061a0cd49318336951b4f440f283d927860c244598a5d05f24f446048b5507e647cc3a788210afe03e40f283d9171e2eac0408373251e3084186833525de1f4c2f486831876197c25284a30df21b247dd48b3a3060e9c8e04309a652091c0f288b307b24f0c9e8830905f2381414683f50d2a2a3485b4cc797de0dcc66348b3a7a20c241ec93c311651dd607c877491670fd49e88a5d147622cc14692cd01f20fe43a693bf0ee64f9285bcb9d25764c6c9b44b8f87ea2d545d580f923e602040334a8da186331c39a8b8e91672a349e68a3a86130f640b391c923820e9c17c83330be63e12123c1e51906091c18483d902ce47248e083a705f20afc199430994de0be41c58bb6848f4f446048c750c863d62033c067025507960f28247163602ec1c48a26848f091c37e824711660f6c374865527a2079417c8ad925de0c341ba8b1083cb0c24459824718f6075c1ed93650796033c14681e527ea4fca713c8210e9e4a325b1c81724f50c2612383db11661bf4374863906124ca41e580cf051a4b2447bd31f05510c2612383db27a23024964873f1ff24b64459824707b61bf437586e927a223dc47a85450a8219545b1857f07ee080407a830905f24bba184c31127b5091e59788b327a24cd47138247216e101c1f383c127a2312414681e51ff2075c18a92cd0efe2e74180858b27e60e7480080f506124c8299ac569048e42dc7f79328a16f4f441e08c83216e203e3a0878d0caf0fac204424783ae22cc9e88315266a33ac6348c2b079e033c14692b103ca4fc49f9839d061203d407c880f1705091612382450cad4cd663d83d103ae22cc9e893f71892389c1e5828d27e60c040f293e118920a349ba41e587961cfc3b581e5266a0a8a9f9c3cb066a0cdc110815127e54fde63d83d103ae22cc1e79329019e0a34958873f0e861dbc1518221066a4fd618083f50efd4d26180934905454fce9f181e4a66b054499a53f186020c343bf83ed19754dd61f6877ea6cb4f4497dcc2b01764bea459c8b3279e49c69b28ce4925b4dd454c430987ea0a3439f87430e361dc43bf872f0ede0b34164821702560aa415186630cc2016c13485db005e08ac3a9875f04960c24938892d0fb14fbe1c48ceaa6434ac468248b3a64222cc1fe910187a244029f6c4a100794fae52583f504d20b229f4c3fd20014f861868cd2a6434f849908b370d2a4f44575828d1652430e1e686e121864aaa990d3290d2a4c8468253c98c2e1ada994d3d118814b661fe91018dfa103a562c58b201122ce9e48c7b0d3a1a6c1e883f5051a1bf499482f911662b1496c8b2915b24b34069874d0e5e1dcc88048b387ea0a3436a83cb019e4b2439f87431ff21dc4397876f05520a8c31c904b0a8215142a49025259a22cc5a493e9059209a409553e981ea4f6e95484c2a6530fe49948b1106ea0be456c532987f20fd414681d707964ca4964873f0ee20b249ed8b7906821dfa964c3cb25914ca607c8b7906ea0be499453c9a7a22bac9e88c3b18122d541f992cd05f21d2c3a0874d0ee61cbc9e88c0916aa0fcc07c93c917554f9e38d8820a7cb09041644775a77e4b341208774a6434c849585397a72e2e729f1d31f054549be3a5874d0ed21dcc937532fa3e61d3c410932ea7c31a549e893e08e5b033c39653e199062be499090b6818b155c062849b1ecd1dd63ba82c89c4f31240678b369c33386413a8e26a7bf4e9c0d4835ca7bb1cfc1fa93db9ff24b32435c38910d54f4617893d0a73b42b400590a0a6d74e7401f936aa7b3411c26353d7831e1faa9eac0f5025d4de61eb91e906520af62b79037057a1bba9a0d34126f14f4e7fd92cca7a30bd497b82f5279f02ec67253cd81f24e5a9e5c817232546a60ca91a8a5ef4bdc5ee838b15314f2693b80d1072244029e3c37717a94f16009802502d94f0e1fe840ea7830f5c34e865b0dd14efe2bf83f7061a0d6c9d393378d5605dc99b53bd81be031a9ddc3cf24ed0d1e1a3880aa77318c43f553b78d5a44da80ac3cf20294ed622084c0a767317c5b1873514dd4ec632893afa5d217329d6c2431e294b5607c92d4a7571abc65d532b87ee15fc99591d0868b0d1478a53a98d5a33429d3c30d06b14e962c593a3895a01cc80053a187ae05ac07381eea73f02b49ce804103dd4e7601f80aca73718c410253998a82151426353978d5e44da9cac43f0b0e12f29a3d3471c554d4e2c39352a727206c858538f80d64e3c056539180d602c49c7c00d023d4e3626e855a8e5b4914396812aa71715f41fb90b102fe4caa9c4d38904e609b477853899c12099c7035387a70e09bc1368e12a70f3c3413c8e08a70b0fd48c35383864a0ee29c0c631061e0ee29bfc30d26f706449bd927ca6fb38ac1398f6ea6b3162c256935920014dee1ae861904be01d4102537997ba2a641b98cbaa6ef4cf43185375810633629b9c06d03554dc635586f8a6df003c0d5536d80de09829b5c01501d54ade95b8814a6d31d3407c877305914d9e0d1835ca6cb0e2455753638aca129436f536180f244aa9afc8070a0d4d1e710826b1ca94d069a0838506de)) (q (ReplayFast.packedGroup 6 0x61c0038182a5e70f049a852e5807e03aa062c56901894b4e80f878aa59f1e2c964c817230d4aee0bb86ab0cbe0d8a95ac81b230d22ce1f988b2a567138c0ff460d8c1a17322d5c37119150c6618e83190b560a8a18bc3c5062d49d6345921f0d6d42de1278362a0eb0f3c85b439986264a6218bc73f0e861dfc3b78399062e0a8a80fcff916a9205680f9029230d1d1e3a38815203d0316062901e8fff0fbc959471b80a21ffa14ec29d19160de465d429d86ce0db464b40c590261c6c88d40bb803e0044075408f82424f4406280bb0daa0f6c83a830d07fe023c0ed856f07720a5c94e42218092011c199408f818a41d41ff830d067e02ec1ed86d527a249d414e82210586349c1dc867f0d0219e482c82d11cda39ac7378e611cb217f43178061011e1992947cf311c22049c7515275a7a20884090927181de39d2931c6af275141d693190751259498e83a93cea4a747cc9b780eca3e7005400580ec845f08bc9a151758afe0fdc0ff50ff807e45fa5aac3f724a502ee062905301750d1e1ec90c281770d1c83a8ceb01760e2455b4697998e010c1994347a1fe03141739075018a0d1c1ff830d27a22d545ca80c5061a0ffc9e89175079a0f640ed80c507fe0c3409093bf09fa09543c5939f0cae1a5c686905896ab47cc5aa8b83263a0f3440751f3a2ea13f41e6873f0f164ac432b8b1aa2eb30ac1e183e9081213f43c550ffa0ea0d1c05d8b83017603141ff830d27a243fc58d83d92186093c9df50ff81764f4461580c507fe0c3495884fd0e7d430e0b38627239142de9728656868f0d1c17380c4868f0d1c83a9340a15f4f6416e4347a7a241d405d8c2b19762e0c66f83ef068e46b283ac2eb018938ae1378e2aa00f30ec2e64f7d8bd2179419c4e09887e381e2c3935e99a70a5c8e54cc78666091c11d4c838db243fa624c19f0336009a1a5c3f10afe49ec1a581fe98771b5c9674b9d9c2638241358e068e9b151424e92dc8443088457580d118751a5e54c808117b90a769e8812101dd088606790ae83cb1a5c3ec413f8d1640c434f40c58e9a0794062856f0daa0f640ed93d123d240dc917816304420c342009221204a0ee409f80bf0dde0a7434d85c50b76009c35a819f06b908860f280c523d60884496d30719c91efe3df84e890d70f640b5934a8f930c3420093668eeb19fc377464b8b164064325474d98f61dd414681e5018a088481b93d10f922e541fa80c910d603e41468121259a44dc3a68ff90d561cbc3b9878b02560b2416682410cbe0d7c497892d0d5a33a42c381a5087e42fa497c3bf081121ae1fa80f9259a44dc7fc878b26ae4eaa3e4c3f501762e0c07c92cd226e1d3435586af0d5a1dcc65d8f7d19d11dd69e8822125f507ee7fc877103f60b240bb824106b1088606286fd04410c2619b824720e90316184822103ca4f440908775018a1c0a3c3c4c30982126c8ba40c587fa1a0433c82f917f603141ba8cd28eeb31ec184822126521c0c11086810cf20be40f283fd051a1f241e693d102421dd4062d221061a0f640ed858b201212b49d190010a5a4e7c06284bd1da2474c1ad849908821ad43e9868b06691dd61fa83d90eea1ae466683d90eea0ff42c593a304b633f435990b11e26362441183410f0d1dd61fe92a30b124e8c12d939f270e2fca313c2471f0a0cca184c2210e060c241fc8c7b07ea4ca41468775172913f62bf83f709f90c2618493d110d64ecc1fa8627265d21ae6418b9d19a603e49cb4627a7660a343e48cf889fb3fe440b90068613079480885450a82472411081210cf249d2123c3330be60cda110c309044202ec0f28f8f235e1b549e883d903b6091c8f49037065204fc1dc8401260d0e6e355850e848f07941ec8309048e088405d8f8f0d3646bc2b786d527a2076c09091e9206e48bc94e91f906524c5c09f8015003e00841dc9229080a0bfc090862704a60a2c33993b5015d0a9e200835a8443091c63493d1185624ac49781e51f1e1a6c8d785eb0c7215bc36a83d903b604849148cdf01a64aa41108b830b1647a48f59037245e4a740b190ab002a030410388190ab613f42634221851a0fd407c92cd0e961d343b6872f0ee60a9c09582c9044201fc134824117ba189c145430986120e6c62480bb03ca162c62083d903b6364c983886b061a100419b9001204a058c3184c49848e3392326c58b0c9931061ec816b067201240f74b8f80f606aa1cdc2470d2a0e6c9384a8d861a4ad2184d3d1048e331c1fa8b8f06122e749988b82861331249e88247198e0fd45c781e507b20c2454693ef079a42dc0698c40a16f076414690b70e964b3285bc76d26921da2184c1d9051a02ec8c18ceb06020f3418492cc998f091c63480bb25e531265ca93d1048e1a541cd8c7b07ea2a345c7828d27de430c620c38919bd2e3e6158c490786195c7fd91f2951b2a6452e83bf11674f4c32b439ba7a202ec6758c6918560a348618cde848f07941ec93c318f6091c2b7901127a2310420783f9073628ec1bb8b7887370fe41fa91af0c723e3c09080f907360be433e91e9206e47e498b92d3278d0e6e07c828d15524b34069874b0e9a1db43978773054e04ac17c93ea86131d3c1cd4247951a079418488b307b24f0c5c7824705f207941ec93c3081e2d241fc837316f1091e17c81e507b2103c12381e507b2) (ReplayFast.packedGroup 6 0x3fe43a08b55285915260088013061f0f6c91386ee846b16a40b592a684672e845d4938b1671080e86186810cfe10fc03b84b9096e106c2c6820305d60bd41e886fd08164c547688233217208d424c90ef0ae24d6408f92f52622030c9c683b906134e1c6b48d291b02129c5694235887e110403b84b9096e1f4c11a811f2622030c9748c3b213a17c42b8830f066908d625c841b26ee12b2119c6fd07a210fc25c84b70b1a00340ee84ad046643bc0e2857104690ac691289ac846b0c3c1844233a85e1262101c58d083612e403b84410cfe1a0486187030d7a0f6c11a854905fe0ac428890ef214208cc89982c103ba080c1d484ac8467163438183db0cfe086411982af27621a6c85986ef1876150c2ae83e30d2647d635590078aee4a02158c41b00ee19fc34090c30b1a10fc35e870307b608d42a482b10931152608a82d905ca0b4416a90b91a164b9a158c58d0e060f6c03b84b908363b4417f8f71226607742c6870307b61af4340867f0562080c25681cd07523da405d91308563044c99680eb1afd08d61ed8441083616340089007093243bc15882d905ca0b4414c935501de1524a0a8c3b046a1732158c16900220bfc118805305624ba49139324a00f00441ed804b085201448fa82ff05b20b4416a82991a16401a8fac3db00964b141608295244d430e1ec867f087e110425c84b70836163486186fd0ade47d43778023244e4d5431b829505fd430e1ec86810cfe03d42c6870305d60bd4768943702ce404486191c903aa157418680c9215614440248e19136a38645e7d3d7244a2f3aa1bced1087e01dc2c690ef265a12647b58e1b286a42aca03543587b205ac02581eea0ff08ec83f420382260a3c1019024a867158c4c7430f861e4e322e1c5b50b85195632a8432a85f003c02780510ae20ccc9c6c3b306224e32999c3d926660cdc19a8219261541fe663907f067147f68fe8338a3eb076c381942f0ade47d4377543187ee48f2a17c1db0e061af42b7855a906f086410d828a904f20dc1c48826a85b265c4be9233134550ae0688ab8a853200c5508f271c223cc47a186011cd1509e11080f0a47f22449b788c097630fcc5d84e7d861e39f2156c5b1247d07f62bc82ad03f950964ca89af12fe0f0486454239c1e11bc78c50c58ac2157c5034e1d9e4a3c2474e90c4973b387474e812917390036006800b023d387656980d101a62b22568ce1d15a22f8406889b0a843133466a54039e7e500c2fc8f4291871444461541f83aa074c0b081aea83b15842b18b30a8372f5c1ba8cb4926f146c49b54198a362c82978c04725e1505e3a092329b073f0c7e784631c85230e52381d502d20584013851b118535fe79f8e11280e09c47854d7ba38a0cd2685cd7f1b0635c46bd8d611a16349c2e7805b04e213fa19dc04106754f369e6838706e22cf2a0ac16900a5504e1e083bf07862bb2a08c3e7203937fe6ff940f2822399a996c51f265950460918e0ea81f04940938df6a81b01c402180b09bff3a8472c81291bfd27ee7a08ea31e6239a478d8f3f094a049423389faa7fb15e415681fea65b144c556532980864cb27cecc1b13ca48445854f8394860dc45224f6b8fa64ca424c4e1da7fa26c270cce1d04f209bc70c4e1d9c3a099c1398e189c3b3dac1368e1c9ed305a40b086309c4b133c26489b29c373e0c70d826b04ee389270dce1b04e23da27c1cf831c9e09a47ce4a478a3e146c523538183ba0f5c81282af04624e02a05c5f10d3d4b161eb804b009e4b12a04c7a70669501e7348f3f1e623d0c7858f411c22173c02d84fea80b0f9c95b54039e7e3c6c73486351e6150062898ce2985f2c7c7f78c2e89bb11342de84dca7ff05840b4811aa7fb4f5c5f053fb8326149c2834b918ac2157c5c853f98ac24c629fbc5610abe33829facf3f0d923d1a9f9c3d903b64b9e81292e707714fc60ea81cb09ee14aa9f7c7890b2902a6054843f27d7146c4fe53e58b7a16c434f53158432087c98a53e18a3e28da9edc695256f0f0c95b9318a7b348f49b783f307de315a9ebc4cd24114c562e585b926294f4e2bc83e924f14ea64f28c1b275232d25a1cb43099a26529e8c51f15294f3e1f9923ca79b2cfc1ba8b72a78f46b44d4473d8c061cf2636c4cf099a31b29d9c51b19ad4eae2668be0a75313340699208a72f15842af8cfaa6eb144c52d536f8af20fa43a453698aa6131a9b3c3370d164c3a9b2c3bf0786272a5f2c5130a362f92987c247261d4d7e2ba84e8a58700549615357821a48629a8c017001605ca9a5c10d24354076919901d125d4d262009284a507162c1fe9282a6870c0c98d5341a19640340f7435386a6416299bc6a31ec24cd668286991955427689f909d0b990a7614e8bd5178e0d945ee533181ce4cbe0b281eea653010c05652f5803a005c08f509da13a008408f43998976123a18cc18b07310c5e2c492f483d7075c18b831903d54b361fe8728a07b0fd496646f3a07a46ec37446078c06181c37953218c624f5c01350818c2e420298fc6990d463d8298ec4cb02654c6e14683c50ed1389e1fb8e27230d4c1e8f4922f02e14aee07a92ba849f0ffc12783f70afe4a6499b835aa5f717c43524747878e1d1c93b513f803e006408f508987da42222d5d13f0b56325a89fc37d06d632ea0c3c541227d060e90b86b8800f)))) (q (q (q (ReplayFast.packedGroup 6 0x4692988c3a720014bbe24e84bea5af0e9c1ce8334a58b414429e8802a5030f6c2a2849d0dde0a3c19881d0a4cb15dc1f583bf0a7144c61ed934d0ddd430e29992190a5542e62bb83eb0a7142ce00e800f01d93be62538e669d4b15bc3774e7d8b1a1c0a061c679018538961f59068967b489459e4e1b8a9e155c25e4c3b879e30b25e7c4cd099e2c7a5d4c219043a44c24ced22513392b4628d851f12e52a36220861c93cf42cc91289e68c8b11bc7d64325a44a26fa184c1dd15190af670d8324823b20f426488388187030c17a811c85774c2c0f9411d818616343818659023a03d434082f105ca0aec006842d057a144429991eb0ae24e7418487a4857b003421680f5057a47ac2b8939d15a24ecc5e78f351e32399c9e984a717150af615e857115a22f3c3224ad186123cc215ec3d7057a47a41988ea48577030c17282f10d02163438186bd07ae047407a858b02260aec28885330a5640248f5921723b20ea45d49131019203ac0258c3b1e66383c74e8f1908de2b425d4c58b24920464089821904624b144e780268577162c924811902260aec73e8ef90b1a389449b8ba8a0ff38747854ef9843208c414781d29cfb39f4752ce25179e291c79992d71c1d38967088f3f1e623be413b8e249cfb03d42179381080247649c38a4721710aee0ee83d726f20af48f4903705761a6c98583310802086c2e08e190d6e4a02636c7570c8d30be1e081e8979f38749f54b878abe336a4d0d225196526562af8c708f4b41fc5e745dd8786195a25cc5ef0cb90c967988e111e7e11d43d243098612177426489a126de27c2061c4b90186099408e9133132a1bf48f5857101de19fc34082e7179e2e1c4c5832527652f3e79b8e0f1cce3c647998f350056129c23785f922b240e49324ba98b1649249628ba90396064c29549cf89b639f24e2c3bf0cad262e4c589cf138a13244e149cf87962f3c26489f12822273a5e7cbcf13e5262e4c684c913152e1e26784cd18da30bc66a49958186163417c87028bbb50c44d14309899e1334a188b8685b3157c50142d1a77e2652061c4b9023a03d406183db0dfa44cc33f868105fe0b6416882d523d603bc68590b90a220c240ea432987822f3a192c9c713a6280ca08898e818712e408e858d0e060f4498a91330cfe1a04175840b21863a94977851103a6075403992c5023e0784061830981de0c249c383b91c4a0c941948f331e32383c79c8ef708ee1772977c58d1d4a44cc07a90b8a5bf06649d352c58b1649247b450b9a70e389456894231e653a96808816727e216a254ecea50a1d12e608e858d0cfe1a0425c82f90e0609942c68533226642e4077940327d638747998f191e6a383c73381c108ee129c54e50b987b642e2861d0db218512e6340867f0b1a047429984b907b61bf417f82d521724e1c07791f5948e501a25cc6810cfe04742c6870307a20bac20584b9148e4fac70e907f9e6609e470744b98b1a14cc25c85a925b603bc8fa800d25ea05b483f85b5218635fa8fac4b90b524b6c077858d0a6604648fa8d7e89734c542c685331da212e40778d7e89733b4403b81db097242b408f81f503de501c0618e190a8e4e0a25cc0770972106c08984ad26161fe40f790ab0092386c940cfd51c4b38949d589b0a3fb4f1c4cb51f584be16f48615133885e10ac38585f10671430e03a825f23b216c4186869f25dd42e62b79037017a4a72859c4c913d348944f450838bd6420c32e50a1a5de16f434f500f8bca17a419a4f0b8aee165261dcc3b13fa13245014c3ba7ae30ea70ec4cd1877133c676477b8aee1bb2372d435085919169d993d327c108d681b922f2155047608e82f104690d3e1f8877b069d08d608e86290c8a125c11a858d05f21c0c1ed8511092616a407a8c3b168608bc2b8830d0dc930ee08e8645046a163417c870307b616a480742358b1a047417c870307b619fc32285a90dde1a7431484970a22124c17380f50a5a10cc11a800d0ae248843724bcf8aee0fac2594ba99ed207525cec3eb256d191608e82e70cfe0be407a858d0e061af4322851121de47ac5ce85710dc92e7628883db088201dc25c841b061a402489f811f2622030c97483b9244e0f8c3778337066a15740e2827b23ea0d7a372d2250aee164c3eb879327520fac259892f07822b82322c58d023a0be4381843f05ce19fc3148265089e126432281d50dca0c941869051051519162c687030db64cb479f8f311e863d042fc862f0b9e188c3f387ef0c8a129490e80ef1cd11e9679f8e111e823c2c77c85cf24a200bc3d246e587b608bc5ce86e516852e761ed8f71066915c62b1855f1649014602892c4823b15c417a811c961f1abc58742038a262e4a08ec11d040616a42c687030d022d0c2494ad38abe251a2b8c58d040616a408e8ad30d02124c5a1870307a2507424b85110fa6106407a8433262a16c42f88335061a193496f8e190ae22e745e74b4387b61954377869d086515c62bb941d0ae12ce62af922495a7047410185a907b242ac0fa49518a26254208ec203023a0f5c11886810926012c0279131075e0cca349d225130d0476101801100261a042498429009e014408e83d10dfa47f208ec44f01ea163438183db06660ce41d783110dc64ba42e682ff0586047416a93870c3a38743559137168515c62c987cb0f9a) (ReplayFast.packedGroup 6 0x30e3e69294815302a417b867901850cc62bb90650b250af627b86e2818719fc31b83db01520bb417d8681018616342dd82bd098216a424b849301ea043409b8511175e1f4c18690cf066207d42b842bd862a163476890ef087e126499687d3057916ee17682fb062a163429985bb0982061c09e8ed127064e1c34e8a471f0a0af22ddc58d0a660bb417d8109026e16ec9c391f48b77163429986d51dd2436c76891d904be16a42d885bb27064afc3bb835526a62a84a148f3f04f2384231bc58d01520bf438145499c62119c72744ff8a3e4dd224dc51f145910869128b12880b0f3436e43318aee2cf41fb8748864b130c24e80f0818719e40614311a35a2b8a119c3cb1875088600a800b01e1030e05480c30cfe1a0417d82ed05ee16343818233061a4d2c188858724020664158924923d6074c0e58571044214440b480f5020a0cc401382191c3248fa188c23326960c342c6870323d615c411080f50212041418881d502d205841989387064a25445f29243004d0cc610d9148862303d42c6870323d615c49a5830d0a2214ac1888707064b15dc2c987cb1ff2205c9c38b55168e4e1459d431187b616a424993831ee21082110c58d0e060f6c18a84c1030e04f420d8ed127060884a1386270d3a08ec00f80bf06224ba491384ff064a0af2119c58d0e061af4119920126ae096c202849b0662041409b858724920ac41ed8d0b204a009c0b481d48663161c1ed84c1030e4a9422383308937163438186bd26ae10148f585710a22126c07a93d92799126e2c383db030e4a9419283318ab2126c81291308467163438191eb07b608cc2c5810d250a4a2c26183a7093a509a119c58d04661c0a188ce19044208ea119d1eb0ae208cc28883110212507a188c571046614441ed84c1030e4e0c34e90510ae208cc1888be51c3208ec198800f00161f12188c41b08824abc24c8311084108ce2bb85930f961f343eb88170e821e4c9e68549168608cc1f9892f270a2f6a2a4c3870d26506c1ba8443a466306a210d1c506650ac60b089ce8537205c9c240c385fa02a62c680c3015219e426090ef0cf2030c0c390110b1a030c05486790cfe0ac43818325030e4e0c34d869d07b635ec260841b0d021524461829a864b13049da84470a550a6e2b8818727061a6c34e83db0982106c28882ff01de20dc6ff8325061a08bc21987a5131611042938443061e1ad424d863707520a6c2108ee49af70b9c33c867f05320b9415880c3030e130434080a90a2215242c687031af6061c8084d7b883615c40778dff284a433c9c382190c360c3a158c0c30cf2061c2608681015215242c686fd05ea0bac17c840b21de1444808941d01de3b449c38dff05612ebe877853309263dc46bd833293d303e49e7499da05646b2409c6df10261e2494a469396162c649c58abc864b50cc4ce83250af2483a192c3250d2648cc4f44ba981f24c9a5a1cbb527162eba49bc58d0a6502a605482f50152030c18a86790cfe1a0417882e50982061c20d8ed1175207540e9816902c201ec149938716864ba427fc41b0b1a1c0c9c183311afe24dc27f8447061d35fe20d8441087e25441874ba981520b9417886790186130476886810cfe0c549c38b43148e10fc9964b439afe0adc15e48c391860a524fdc54f0aae130a4d8c67509811d362c38506815319e434080a903aa05840b481d30a92030c260841b00f61d341e886fd262a009c0f0849d09864a942a7941f061a0fe417582f90772474c768829b276a12648a687d3281113fe40184fe8e9b163406180a90d0207540b3874d030e1304381867f27061a744fd474d830e07540b4849916861c0a2a5c54b26d11b8e03d844c8cab186c2e64311843e0c4227fc28b17c902a633c80a885a347cc0fa42b19da20ac2054c4ff01864cb426080a9088e10fc6ff80ef07b21d32158c2d1056113fe061831509821a0427f865509820bac17c8ed1251e1b8a3a6c18703ea13043a691f3104f4a9422646e39e7e3844798938708ea26c232ac67f05d60be47688ba889ff1a04061858d0e063cfc7088ea31e6211d40938279104e13fc4f8838912e513fe7518e1100ae3cc479f84c10836061c9da8443093213fc371865489ff3d0c1ed93831e82489c2e7849b0c6e13fc14d8e6905764d3a188c3af06224eba5d4c43f08863dac99682bc93f703bc21589fb1bfe02a232ad3b50caa12623c3c55f17d5152633c854880a3014421642958b9a0a549d84549818616342a490c30f0d230e05d8ba88f0f030c26080c30b1615243c392370d020bc417284c3258a12743f5938700f61fe446193f4a69b15dc1f592c7878214e2940d1a119851526061858b0f0e16349da84c3098215142ab849b093a4fa41eb858b03ba1c0c32c93832262152434e8ba9086603ac34091eb21de12627ffc5b108991e1e33f87868cab0f6c32a8f710022013c96392288f0f030c2c593e90cf2130c24d85570a8a48dc34081dd0b1a1c0c1ed93830d3a1a6c7ff9281269a1e1c9da852aa503077441b902508060bfa7ffc58d0186162c9f487030cf2130c2a293830d361a7424d84c1246e1a049c087eb20a61fe417f8fff106e1e1c55093f49fff0bfc962883705163ffc940538387b61bba9c0c499276a15242195379a7de208293fd27f0b294dde3218e8ea6ab1d3425f53258aee)) (q (ReplayFast.packedGroup 6 0x456a69ac5fb22b11f4e3e98d72800b00dc002467b8cf637623e9c7d31a9212842518d4b1a69369e2f480010f6634ca6a5c04d000217a43d9800124b234ca69ac4a3094200047bd8d3500023dec15f8ee91bc934d669a86cf1a6135260008bea8fa700046a48beb000212842518d4b057e34923b1c4a117d5187602e802d037a0232225c6c10ec6377a0f2c1e50f2d02461368090847b113c11e842f0896187422e84571b5d187668b84511a25112e11e844f085e112c68a8dab08d236fa286d0871a2e118c6df423d847a01ac2a7844b0aae12fa263c54f0aae131a11ec0430896000430e84190b6e16fc11e844f074a0ecc2868f851b96439438dcdc31b6611446e8461d889e00041d283b30c3a1f4c6dc871a8c3b000422780430162187400e844b074a0ecc10c850d2246369c06e8627046d369e0008043089e155c1da80b1233e18760008043089e0ecc2aa8219004e37a430e47d3889e000402180b10896143417b87d28c3b112c227842f0a1b143430e8dc108a2373a30ec46508a636fa286cdab1b5e11646d8444b889e00041da85570766155410c841b089618746d38043281a01c4286813b0272031c2178027205637a68749123029d36e68768dca8a1b01942868db28c3b36e4032844b0c3a36ca6dcc44b089e11dc2178d578dae36c43648d571b75369e225861d1a25112e20d86d90dae08646dc85cd089636e46d3846708d611bc2278d170432106c00083b507661554021940d0476373c8749123029e009c06e919a9b97448c19b4db99b4e119c2f986cf1ba9369e6be8065843217a403246bb8dae185c35d4d9da08e48e4401443d80b206e421e4d878d9e361a6cdc0310131195636c86d70836195221cc4390119000613d80008c3313e430c4d5b8dae1b5497e46198dae186435a4d598dae355e30b84f50d6935566dc86cd1b61321e2e9846f220517462378dae850b1b5c35a86b709be0cfc2e8400180020a146be460d990e32cc1b58c8e8ba343cc5a140658db21b5c20d860c800300041418f710ba234440328d129aa7012415b85f5826e42aa032c2831aa634543698d1909ee17d436b80649aa717f413284552311353e0a381c5035517467b8800104ca1b5c36a86d30d921b3c97e85d09a8f1b642ab83b70a9e151c6dd8dab083642022e8c6d70ba2377c6f98da509f244bc02d86b51bde185c6e48eaf1ba91e5636986cf1bbd1d8e36b86bf8daa1a7a2fac6c91a4500ae01581290115019630b86b4800b129c2124001850a0994000800500ca367c6ab805b012206e43b287230bea36cc018808d08d237422fac2850dae1b542fa86c50d3e379a032c6c90001001614282830d92346a000c28507660eb41ac828304ca1b5c00080052792348a002c41b0db2155c36b83b70a9e151c10c80051b3e354c6d380590372185c8408f430d7e17cc6cc84f51b4a10f46ce80650e41001602d80050c2e37a46ad8eb103721d94391843d1b76353c30ec44f085d10f62378f64800b016c20d86d90dae08647a185cd0be6001483286bf09ea1b5c2a785550d6e1422002c0050dae355c6f48db31bce06e435f8031011a13d43908ddb00cb412487e40058dae00146f48db30d7e11b427a8dda800b1b5c23b846f1b761aec6d84001850a0ecc1d68359050609940008f43000a3884032846308de36aa032c28321863452002c0650dae001435b8d22800b1874002843c8c3b1b5c35b8d5a800b0d0c0dc80050f2a3ac46e140058dae1d8c3b2833d0e46001404684df00621afc6dd443d8dae3daa000c28300ca0a141d983ad06b209942fb861d1b3e34446a98d9b1b4e118c000871f20f6442421e40018372118c000808d1a5600b415b8d4723f23d0230ec28300ca0a14132861d0c2237a46918d5b1b96118c75881b90eca1c8c6a7c001011a1b3c69b802d1be60adc8fc8d4e8c3b0a0c032828507660eb41ac861d1aaa0d0c6ab85b10dae1b54367869f1ab135562fb82850506099412587630eca0cf439187a90d72137c86d8dc31aaa34540dc8005089e11bc2178daaa1b70a0c21e844f2186118c2178e20a187113c1418d1b08aa10bc6894c5d8d5a3172815d02b1b62119c6e750998d9241963678df2a05711ac2388dae8a1b17d42864ff38d92375a6fac6c91be93e167c2845b08ce36aa7c2cdbf08aa36ba7b5c6b71b4d1f8624184f7038e1f827a1c6d90dae086420c85f50b993d063678da49dd31b3c6f64e219b8636cc22b8d1a8ba3174c2e88db889ab12842ec916509a909f6037804304fa02c26bfc3d303dd192631782a10c9109262fe824893170fac2b0898a859b10241c882cc9af70fa42bc85389a1716141fe84ac99a701b402091128eab1d547734c3ba6fa09b41338e2097cb22fc460836511792ebe03580ae974b00bc5d24b4787f647025a1c60921312cf69818fec8bbb0fac2bd8ff30bb92cee9bc91a4873f0e741cf87f910060d62550d35123b9291e2bb927e939f0f4496b840e87df147c2cb431787fa0c5a0bcc17907de4ff24c5d295200e1f3440689518d8a4c62461c3f7230d20de2ba85130b25209e41384c08f8b0fd48034233878208ca3d2c3ef25951d2609d90fe8d7b0f4c9e1466d8ac24baa1f8c3c72461045608a8cd2853319b414c435784e20d5a1a4c3f1069113ce2c384f28d2715fc903463780f6474a2ddc3f118ad) (ReplayFast.packedGroup 6 0x12e41db841b083a107c440891b0ada45441f5855b114a15cc2c091d1127a0adc41086ad0e9e3d1c9598f2c8beb197c2f9c583249117be20d841d0a9e364c33c84bc8aab076c44543b7883610641db85f30bde49a46b684510aa917ce20d8d6f08aa11443288d7c8bdf17bc1db841d083e07942cd859d0ab5079620d85f50ca207922f7c3b708363cbc2f784530aaa3d221dbc3b7083610646b48f231e2e359c22c84b91e35009620c85f31e3200942f986510caa115479946558be6106c79246518d023cf22fac46508a23c9a2f9c0250be61a042f745f3883610642f98f1708b63c722f9c45108ce3ca22f7c41b08323c8c2288f2e850f0a1c20d84190bde38b422c8e2e8bdf11942298e3a850f11b414344c5933a48ca061c215042e1da2012c4c512b2030c01285559ae235cc25c8f3c804b078c01280131276155420d84190922029c0b680c31e62218c0df8ec28bd3160c80c45558026078c01080eb0186251c42180d11ccd138e1e8830d22d913860538490898b251c26284e10f9a1d044069245094e4932270c0c30ad23c2a268c0d1207d131606183b788323c6215bc5bf0b921ad2061c93b056e030c1db841912b235a47918d67097316742cd90188897106c20e858b0895030e1db85110ad2251c1a680c28897043425f42b7856e251a1dbc41b08321244247844b014e18a41db88628897004c0f1802101d61064421894701a20adc7314425894a3c7a1dbc38b11910ed6289851f129221a426680a710890d361e78741101a4d8c92242bf8a3e218a15cc82f099a22aa15bc4a309420ada08bc69502a2045a15bd1e524990a1e20d841908e611847d2408b80ae049c23a808a8373016401781b904e60232091c0b90246443a0c1d14b030500162ec800483cb079479f8f3108b63c9a11ec23d1db61394796423d89c6138476f41e583ca3ccc22f8f2483cb11c422c8f2880cb11443cc93ec80033dc40008d3900ca3b4403e855480cb0a1c69c806503ca19ec11e82b71b6600c42ec84a1084a1e6c3db84d11a7201940f2867b024e04a469e8d531a610ade14381e50cf608f415b8d9904e249443f2875f057212946968d531a763bd46db86791b790ae669c806503ca01fc11e800117c212642888d56856f079413c823d03ca0a1c33d8d9b20921f9c92891590bf236a433c8da2850f34e4032841b0db21b5c10c82b91bca0a1c6f586130b9a17cc7744287857234e41438da100023b4432f844a850f0ae433d82871b6a128c6998d3900ca37940f28031047a09c476c8d531a7d0a1e14382b91b690a1e69c8065056e0794018807f1a72019433d8287093241cc3cb875f05720afc69c81e5069a36842fe805b04960cfc35786bb1ead0d3669c82190caa17cc69542bf84f20792143cd3900ca079411e80010aae2f8415c8de504e23684768861b00fa419c16a882683cb079426280651a2a0a1c14f8dab0bd219ec11e800105721ecc6e28d2f0bb21284002879b0fe2442c33b8dc683cb13146b781e50bea0afc15c8d1c857f131410c8b43057e106c36b82191ab60d3436686c71bda37cc25c86170ca10d3620d86d90aae0edc2a78547043237746ef85ef0d8242046f042bf808619ec11e8001075a0ecc241913d076a0afc87490470946354465f8d63069a363215fc0011b020afc69445f583ca0ade15c8de483cb07946be8d6900e2000415b8ed10aab419c225c2d513f50ed6241913d21d20d7215bc67b0942358c000826f17d507960f2841b0db21b5c10c8d1b1a3e184c2e685f31a421b043668d231ab234620f2c67b047a00040f28d1b1a2617e415b8d070c6a455c3cd87b70fa634241378d1105aa3b4215bc65f1aa627ea0f2c3b50cbe0adc2d885f30896120c0f28d54889701c40008557281a113409c92a483cb0adc2f983b509061b4c33d84a1082217e42e7862f047a1b546ef84231282079467d42b7876a010c000823b056e131410c87630086000411d829f0a9e106c10c85470db2155c1db90810b9e01c433d84a122161fcc3ce9157013234dc01d86c7089634942419122876b010c33d862f047a00046d985d909420ed411d87b3053e17d469843b580e2010c20d8001076a0ecc2aa82190be6351c2418de9281a009c09d919a9a8f379c3688dda9a7313146b74d2b9bda1b046ac8f56968736d42f787638d92351a33dc4c51b7e01946e8867b098a36fc0328dd108361b642ab83b70a9e151c10c85f321023fca25cc6d90daa12e233dcdd50d821b346eb8d591b9d17d69868004898b35cc6a48677098a352433d84350002155c2a787630bea2d0c69c8d5304de34aa69cc26f1a712d0e21a85570a9e493a2fac4350aae153c6988049056e17d425f44c59a9235a421a823d0002155c2a782b90cf21d8c2628de51b3e17643cc8004898b153c2ab8001086a35243b18d6922ae1e5c83d823d0dae36a45a184df225e37d2031c063024a13126a4c4351c351f4e252812509a10ae636c86d50bde0ae432e467b8cf635a23b1c705097d19ee33d85e9047a000410c86d90dae2f8c4648dae8cf719ec3e9823d0002352c3b14d35813240e469a47638ec6374233dc7d3047a35246e9867b1ba2352e2fd915a9a9308f40008d491a962f8c4648db11b4e37926d8c0010db21b5c10c82bf0bde34c46d7c6250b99352e00084a317d535263e985fb047a))) (q (q (ReplayFast.packedGroup 6 0x36720d4c1a906ba096a386c147038601043864847800209d41378d94908b19743698d78907b00046cb82671b490ec669180011a1e0eb41d98d1106b6099c1d84321800220f46cb83211a8920f618f8d4c90730d645e6483580da02cc17d80ae906709fc766483180b62e92416c6111b0920ae16380610491197632e8d7c8ba3174423a84671a2517462e88d168f2f1b5c36a940a8e373e1438d46f18002357a32ec6811b2519562d886b48be70eb41d986ab06b641e226ac14b20360e740f9441f87d20f042b1841da60607a220dcfdb1ff640f2194c44722550ae600980e1227107960f28a4506fa29020f2c38307122ef2012d26725f61bba010c1672339004e01080130ca9008635580210d5e243a010c021004a106c20f819909a9008615c8021065210740f288a4883b1074009d13701ea004c20d84c0883b1ab401082b903ca24f215cc0130836130407a82b9276e195215cc013083a4e5401282b90be60e1c4654655865222ba1dac577234d0ca6009841b083a162c25e42bf861a13f2012c02500422562012c2bf004a249c19483b51316195456992948cab0fac3e58817230e19543cb83890b0e21a232ac38910dd0ca62b182bf065217ce01289268bdf3fe440b85990caa46922e4c3c3219117162a3854f0b4916fe1fc8ee48b6f147c1f845558aee17ba2a8c51f244913862b991a086a70d4c85a44d58b0e143a25cc3f72519112e9a3826904ee3e8220cc0cf1ce90ede2899210859b40cc28991528573106c20c86290156124a15bc789106d047628f8592804b0bf420d80130982107425e858b0b8a16fc2db85c905d64272010c0130be5006e81491ac8027004c08e82b712b1004e4af811d12b2004c2c187968027251c01282f5023a256444582b9004a1c042db801b0026106401080f105fa19dc17c906704760b3406883b70de2128441a84e0876f004c2db823b0b8a197401080f108323a3c416882a859b004c2db823b0b8a197401080f108320b3442388331062190c41642b9823a25648e18025924e0ae4225811d12b2009425c83b70aaa434a25cc4b9004a4f14227811d024210647918ecb007613543398f58804b04744ac86fb004912e608e89590aa214a441c86fb076e12e241cc11d12b2434c2a88529076e155241ace8b1d0609ac73c482d905a20d41358f7709463a0241acfbb09463a52416cf9509463a22415c013004203c446388751d2e22e2378c0130b6e08ec77b841909c21bc415088dd094e3e4c1358fae8de33a141358e8c89c3231c46886431171112e08e89590572112c2a883b7107214a41c4882a889704744ac85510cbe112c27085250a521bc41db89348de30f041f584cb24ee24f439f857b231d138608e895908960f042a8865f07122174265927710b61cfc29188170de221a2225c11d12b2154444284cb110214a41dac38910910b364168021002603ac423883d0b8a16dc419865d01b24dda08ec11d057319e479e411d823a112c4a382b90cd615dc32f841b0abe13244528b5b23a20cc441085110e9e1e2410081ff01ea05dc703883712790ae608e865f0cd60ae445588990abe0fd4198851109c2147c42642b9823a15dc32f841b083a47441fb88210e9e080407a84bf0b0e0ae4569833085731444270891a823b15dc32f841b0036107401082b9107a157c335883507ea1bdc4108789023a047c25f8587106e211208ec65f0aee0ae441e866b106a0fd437b88210f12157c94a811d0836006c0098419083e144424784910c5202b43cc83b4857315dc32f841b083a133433588f107ea1bdc40f882110461dcc3a78793207a0ae42c584bf01ea345416689209a2b133433588f10cbe15dc1fa86f710421d3c81e82b90b1604741fe84ad0836006c00984190cee0be4249848f038e02b208ec11d099a133c49a4763899a3cf21f8c76307e1342625184a11cd9341e1f4892e997f32fc36786c51fc932fe7f486c91fc52fae1f3840897c33c6477c8f34968703d45aa49fb8ac60f046bd499d8ac20f0c6bd49498f621f420f2c52b03c925060698e74927f14b47a4493ba1ee1f3248dc51f0a2621a2464c40103223b923bac7751f1d210e2b783e1108646ba374c3df0cb21ba2431c3df22b9210e32c929c905f1bf4413c65923b51fce1f081f68fe30f448cc47d387b60cda3cec4571c251e6e356902724f51e662c493fa8f2f1b540ed856f20311d8e82185968db30fd4198402592be0094445467b87d6401a32ac1770ca31aac28545f5899a14e22f7c4cd0b2917a637a85739e0e1642270c41b083213822a8c5510ae6169a2aac56b0ada24fc01288808aa307942aa85ef12360fac20d841d0bd207742a881db114a22041e084090d261e2a2f4c5f50ad61b542f445f583ca12e42f7c41b0832123a2aac1e50836106424785a70dfe12e615b893e850f0ff47bf41e5850e155422c81e50ca212e22aac41903ca106c78b44b98836106425c8fa908e23e9225cc45f08b23eba143c4b9050e0a2479f855508aa106478d455588363c9a25cc41b1e4e113c2df85b70c56106479f84551e350a1e143841b083212e47188e3d08a2390a25cc41b083212e422e84691f4d12e620d84191f5a115c7e142b7804a0adc2b6888a856f434c2f780250aaa1c0425c85f5056d12e601285550bde12e420d8419091e15ce33a85f2856f) (ReplayFast.packedGroup 6 0x214e29185a68ff30fa41f2889e8fe715e428f87778ac2164a3b2c5770ded1d6e2b092b68e57158c91247238ade1fca35fc6af12291aee2338ec08d3f0ff41ea9024854f086c00c8023043e069c15381aa8b3f21dc069888287470d9c1bc890683f7160c2cf40918242004400c801f11e221cc1d18695012207ec3b280e905121b3c73541fb8436087c35d869f012201fc43988f111aa07ec93e885305f20e2447e41fb843e226c127889b043e23a447c828d07e604ac0fd872a8d771a7c048807f07461a54478821908020ffc96b889b11f223a4033903c8d3f0e8c47881210432243c34f46a183b61b541f090248d3f0c7c72f409187461a5443981210436087c10c809106b242d41af840125ae1aac89f87770d3e0fe445e8699078a239c498469f913623e489b4091843221cc10d828b074609944788019067e246c72f8e611bee177c18f802f04561d4c3ad875f0e4643ec0488e651ce6418c3fc8e69089e49021d1c87311e2249c1d1840107fe048489f839d0d421aec2dc80110032172c00f869f0d4a1afc3bb80af02ce03a473486d3051239aa3bbc1210436004410c801f051619f43408dff235e03a235fc21b04321afc314828a8d7f007c0908011004602ac0b680ed206d1aee09085b90022172c00f869f01da0044011903702da07246ff46a1824244fc2dc80110b96087c10c801f06661a848f480e91cbe396472d831d11f10e8e49388f1024216e4008821d0b96007c1d180e91a52349c3bb43a38436087c1ad85b90b961afc0ed85b90022087400c821f003e1aec1dc83e10745249e0908011003e23c40768e7091f3226c07c88e891cf10041ff88b5116623e245ec8d50d32239a439c8f1024221cc49e88b690e723c410e821f1286246c6948d2710e623041fc83b907aa0f44493487391e2246c6938d29128604842e085b90b96087c20382ff07fe03fc45e8873128e0f6c83a88ce917b086472f8d290b72004410e80190b96007c81b86bb117a0c7c3538e70928f0df445e494391e2048449ec011003e03b449ac21b0432397c1338e60924f22f446785b90b961a8434c8e709243256c34c88fe92370484487c011003e03b2478c8e101a6250a46ec8b7019e21ca468c08f13fd232e00a800b01d5231e1fe83d50dfe103a45cc3e925fe2ea2457c17b0a2a4ff2455c10d0fd5042e201810b040922962af83e91133190c41c488b8f2624ba442c4cd24e52206266855f1af521d670384c110df05dc32f932a90bb1794827485b8a663d22098c7310261213628a8592908f0f4c2b68e23108e07ca424c4db033a1422423cd0b100a49aa422c579175120e61e19013081120d621f874c90631f2c40b88c2905b05443a090149027028404b8026900b02f402380128c674004308c39d03e905be308904b0c6605ba3f0cf3b1d52049c70a4033a02a00cc92247ab95ae47a45fc47978ba617e42538ec08027004c402431780260c5a15dc01305751d960099332852b004c14a430f80260c3a3b0c0131ed11c6e00993fe8daf004c97346bb80264fca32ec01325e11936009930a8c63004c624461f80264c82147c013051d17ce00993b88ba3004c95445cd80264e6a2a7c01326b11436009864c8237004c08d44c7802618c2088c013022103fe00980fe8767004c7f843b1802648b21d2c01324510d5e009922681bb004c06e432180263dd2149c013052505be009816e850b004c2e640278026009a125c5fd00b609cc017828504960c841bb808c864317543d58720850b016c2ea8273005e1d843b2875d0e4608ac1c1808c8493016c1ab88308367049c84541838cba21140d98183108e187c0008557074a153c1d683b304920a143fc82bd09ee0d6c2d8861309861f8414585d11ee60ccc3cb832117760ec45e284750d66375a142c249075a0ecc1ac86bb050a1e5c3648dd708ce36ea142c249075a0ecc1ac86bb213109261d9850d0c3e1c6c8768045075a0a141ac90990dae0922142c1c7106909268b086b6830706cc422865d0c3e00040c1828b108e00046b98d631abe17543648d8d227a35bc846882d0509060e0c1865d0366211c2a783ad0766358c8008249168220841fb857f0e9e07fc0bb8838849319740d988470306153c1d68d63200217cc93d8b40830719740d98847108a144430f80010daa131c1458be903062f9c2b08d631a1a357c02d85d50be61f1412441838cba06cc423861f0002131c14580f5108a153c1d68d630be644dc6c68b410306447c25646198ac2204a263c06b00fe03d432e81b3108e211400083a50a8e1b541d98139222e0ccc2638d5f03e6350c18e8ca11602323c2b486cf1739131e00083b3074a0ccc2a386d51abe07cc6a1831d19422efc58089db05de1cb460741b3909a211442483ad076606cc037827f22d206a426381c720d506ce42e885b0cba211443783210366186484c41b380020ecc1d283330396354453b8d0d0366350a437c00107660e9419988490c3e1b5c36a86a10f2e21ba42ec85b0cba2114424861f00021b5c1d286d5076621a442e83351de61a7c437c5eb219e00046b78d5f1a1a35a46b98d81005e34d2434c06f04fe448a42ec65d0daa1a8c6c3485b909a197442288490c3e14341d683b300de09fc0d4912d0e352136422884905ae0b5426348498766200c27a83ad0c360af41ae905105ce)) (q (ReplayFast.packedGroup 6 0x8f40dd843880d301a47898059006a3d442438f4708c200bc03f807903820a0475487e1011101a679d802f00b200d47a884871e8e3f4c3048edf03663aa40398068806b3cec01a80a39ee23c0a01ac0351e2611f479685fb04ee00bc0d98ea900ea028a01ac271063a01648e28f5f0d9a3d1c23d8f711e5a3cec01a8f02814709e423e8f2d0bf6086c18e844f00b2362c0518f5b0c2a0b5c833827b1e0600bc79d81b31d52180409081291ce620141048263215918060179234814711f4796805d1e763abc30085cf014511f618e847b0ead0c7602c8ef3127909263668f46806b17f4017803480b308447a8824900b209d423e405984223d4449e824900b23cb418e82111ea23b248768e15085e118c30e92551e05092602c8f2d063a08447a88ec9089e122470a827900ba092202cc31d08f6016423ec42f1e05016618e82111ea201644ad8e1480b308447a880591e2611f412540599d9206f41088f5101e61d4c39b831d08f63bec4018edf09be01640a08185067e411c2edc2e720a100d601a81b31d5111f61088f5108ea3cea18ec2110eae3d42124c7a10c39028e0518e72836711740d9408980ae022438f907b21363b3c78990f51eb508463408f628147499c7ab4069806a3d440348e1504d2028c227845d08e63cb47a388010976121c27b84df1eb63b2439e8ede814700d47a880691c2a0844134802f00b60234390871f0eba3b9c7af82491d923bcc23e80a2849300d47a880691c2a00bc02d826904220234390875d063a08ac2ed867d1ead028e0518f2c842307040de8f47090e3b22034c06b02720a243934035806a39cc0348e15042211c44ad8f46842301ac09b804b04d617f42ea86230fce1f943ae875f01463cb423f80af01e63adc35d4069806a39cc09b80bd21e23d5c025826b005e11d492887e70eba084414f90aa806b03d46c480351c2a016c23a81292496092201ac03504d63cb403485d51d5e3d6c33c8f6292b743b449ec6cf1ebd00d613584bb1eb600d47ab85ed210a1d5a35dcec903863b7a196c4bb1d5100f62fc826508ce45643f390490ba61aec01e80311e060a0c70a432784f2385204cd1691eb609fc13a8f03008649b47ab875709123c8479d84a10d9e3d7c7bd8eb5065a0c9c764869700760a7c04c904512791d5e3698f468c932014764461187c23a92102c207040a150430841ab801e002c0d54035894a176c01a87570c9125661e084b292971514869443d84f210f249ec5cf22150e8e1d18be4925715e470148498b122122489c0011b2d07ae1e581ea848b084c122490587da49ba325c1dd0c952396961925280a3498402842bb87b20aea14ac5d1052922c61e692aa810b034c042450d843e1432453c56117e9209e1f48bb08e33147c30c46a184363c5410c8f05058e3aac17b82fb027204dc70b8e751e7a09a402d924b116e3d4c150867d1eb103ae10d8f150cf23c4205dc83f01d6248c05d86a101d646ac38c808f120a0d94489840107fe22c447a471981760f842b78121003e1c640fc92dd05ca209c89f84cd05e220ec34f88c48e331c6441384cd01760f84350856f0242170410d85cb0432007c96e88a7230a100435b890b0d020bc43578f51118a4084789482781760f842b781210db6086c0088219003e4b7414f91850cb21bbc85286810cf20bc478c8e9d1e6e3bdc79a85d920ee22ec3308c6c8e3302ec35083e305ca100c1ff8893113e24bc8d1878a824b0f041f4857913f6102409292f88b3f158c9a640bb81d646ac09086d50022087410f801f01760b9407487190b3e349c173882707b60ee42018e67099a229c441841f123d23362b384cd267e223e2bb920a904f0484008801f01d2024449a8be48e330484008801f01d20864447808f120a23940678e5f05ce088c46640bb824202ec07591ab0e3202442cf8827127a24ac047891306ca241249ec4cd1ccd209e49e894a8e33087410c83df0cb20b0234fc21904363a6c3408eaa81d746ac0908011003e1a7c175913f104e0bd4075859f05f2396441d8935119a22ec38c8890928f086c10c8e5f1cc239647358e6f058e09ac45d48278dfa0f542b7882725b922ce1e08b3c8e33133438c48b1920a24ac45883bd1165250e1df88b890f721ec06788d68eeb0f842b78774927b236c48f888311de24c62b18fee924f0fac97948fd878e49da1d1c3a311fa0db447d491b8a4641c22cfc8f10b3d24561b888be922314949ae469f83ba1b5434f4907877a220238cc84501f21c62481c21b04323c4477f826b1e9923fe1e0856703cd23e63f585c10032008c09e84c111f206ac053844c91f3004400c8193087e02ca45ac56b21450d6e10d821d043e358478a8d631f0105b61ad86bf0b72004401185cb043205b4984435b86b61afe35f88868ff30df447f46bf92b60fac2b48921256d0d6e1ad88870782086c98a839d25be485c3fc88f90d7e22d247cc21b06b64c541ce92df242e1fe44438219105b15a41e08409105a4ada35fc4090f161afc5b148f1819e034446d48e781b2400a41dc8ef114e03e441d48d5843e086488e482d8d2a1e3441683389137043484a4117866a045c199435b91aa0fac2e585c10d6a086c10f837d06be0d6c0bb839d08024c5444d8903230e3fdc8ba48d586e2245448888bd8d5a177243bc21b04323862439d041106d) (q (ReplayFast.packedGroup 6 0x3ac782826b1ea502b600c82fd05f623040569349122902b605c80ad0f1502e600c82fb05fa230417b88b7077e0bb45f588ba815b0064056868105f622440ec82ed11760bdc45b828d05fa23041df83e71ff2205c3bf857f07ce1bdc330927b0d1217fc412821b041e086405c9175069603f416380fb028a3bc478685d50f821e1438882250e1d02b600c82fb11220bf446082ed11760f9c17b88b70d4224bc3c58817239d01a60568019021a03d417e82f705f60bb403488b71122209c05cd2d3125d02b600c82fd05f601a446040a3879a46b432191448123112c9a38f6f04e23e42034c0190272019610d82192711015e3408e18806f15e445c401f902e3fe42bf803703fd006605d85b90436172c00c80570d0210342058679003e076c8128183089e4c5435389211bce37544898da5107a37bc12585d5211a34846e484830f29007e00c82f50022007c07480570816103417c883f06b601940ee90250de234a413388dc80cb20fc00c82f50122004400f80e900ae19e434082f905d602ec2e385c10b72172c84e80a300ca251a02bc01905ea0bac41f80bb0b8e17042dc821b0022172c00f8069213a028c04880ad01d2015c49a887b25aa495a02bc0910436224c44b887100ae227a056c83f00320bd404880bb00d2172c2dc85c705d6170484e80a304361a7c8db80ad01f24eb444f40ad91d603cc47a40a385ea0be417588cf117622440ec88b7051a0f3407c8091117e241481e406980320bd417c883f0b82172c0488069117e1adc045c6af000901a641f801905ea0244008801f0d7a03a449a806586ea21ea02bc0cf0486398200cc9230146022c2b080b9107e02ec1e1806905e20b9402b8887003222ec1f392b7167a1a5435f815111a9006603482f101720864782821b1e2a004400c8c3b04d63cf47a9867d0ece1c9c7ac8f2f00ca3c8a02bc2191e0a086c78a8d931b220f0c2b0801100320f7481283e3081220e43c786390e5e015c0648101187609a407980ad1e7a04ac26680f51216486c41d4101918a133485c40f384363c54121876311dd01a604580a30ac202e441f809101e6040403483e5025220e2034c2191e0a086c0088019117e235c1118c3b11f601a405641298022007c07682191e0a39d4150836d116d0406008801f110e03a44788e7481e720fc04880b90432028c05d8011003e03cc44380e91cea21ec1f2882d0d7d03ce173883f012202e404580a304363c546c98d8f1b220f0c2b080f311c2040447488fb07ce0a347ed834120f90406008821d0032087c10c801f07b21b5c19a83e327b503ce173883f012202e410c808b01463c142b08365063e5014475408b8116255205cc08b01761c0a051c83f0176022c4b187031e7a13344a7408d8d5a0012045c08b10be0e24491408b811602ec8f7808c813343ac461408d82da248a045c7f9124502260bb839a80d3243c8e4405d84463c0202dc21b04323bf47878ea704d60b1c7a586771ea9015e10e821907ba0b0201ec561107100de8ca927a806b49dc9098c3c80630d541a883b88057017c05c8100800b00d479082111ea200142338f3a800b00d479082111ea2017470a8f3b000a1c848248d9b00d10016108803500ba00142498f3b1e42385401880371ea2174c045843d1d523b7c015805b1e26086c30d82d52626015c13d8f5b1e0617e401e84a30c4639cc3f388050eba03cc764402b8422001401a805d0926126470a8f211ea210f476f84f7006200dc79d808b1d52023401581b1037a39cc153864880c742cc983405780ae0cb202ec037006a3c841088f510ba6018c7ab8f3b0942017431187e72092108a02ec2111ea217f42fc805d1e25018e03186731eb5018e01a8f2124da3c0c01b800504223d442e985f90c461f9c3f290490eba41ec3fb9077053e3cec31a8e73007e04ec38991f301da3aa400f910710563cb478984830c3609fc9b68f4704be0ffc366910d05863d7c76486650bd61c3431682850d1e0d7201bc2111ea200dc1378f12806f00141088f5101320c9a002c0051c2a08447a880351e4200dc8248c86806f001470a82111ea209e43f38721006a3c841088f510ba6188c2fd85f91e5a3d6c01a8f21000a385401882111ea212ec754808b1e75001601a8f2104223d440028f1322d23d6c03187491ce600dc3cb80699eae19fc7b1406384223d4403182751e05018e0348f2d000a3c4c02180351e421d243e18e731d52018c79d4069800a3c4c401935b00de086c01a8f2104223d4413f8749208e3b4408a80891e8e028c76484270f3e1c54094804300d104a6037821b1066009c0cc831323bd028e0208cd3004e052c28440898e9209fc768811505a6411c19f861b22823aa440184df00de086c1088f5110d213dc7648edf0282017c6ce81b506260614013873900861d74034c0f31e0500161088f5104de01a4781800524da3d5a002c0691e0608447a885fd006a3c842e986230fce41240028e7301123cb4141813b2819022601a8f210422462c7a8406984223d442fe80351e4209ac03487e722b101a682480350bc23c8202ed1691eb501660dc82730ea900d602c8f51006a122c70a405980b201748e28f5e80bb0c7401a8e150912092201ac0a300b200d47a885e7009e01747758f2c80bb09cc02c80351ea2121c7a3846100ba10d401780691dbe) (ReplayFast.packedGroup 6 0x4ae26d819d02c645ca072c8890766251407288410aea04ac2088415099a157c0bd903682572574095832682f70324255412b825615842b2894c82eb062c0ca827e81cb05ec1f280e523d248bc0af8175084b04ac212895681cb03949cb83b281cb03940af816502e9081623c820482eb04ac4ab88ad09a22434359817481cb04ac20b841312ae257445689450aea03940f7810107ba05dc47184eb0f7246b2072c0c901c2036c0728487043222aa243c411082a225424388a888f3041c23c44d1a4360e5c23cc103004d10e61fe81c082f705ec4304397820e48520bec417082a076429841758aea105c209935f02ea1c5c1cb91ec82f710e40be817b08f213b40bb88a11212100439444c78ac221cc81944ab8956164223cc17b08f112ae4a484aa88f305dc96688ac88730ecc20984170aea13ac38b87cf0b2610962af8944876704ac4ab432788f20e5c2684175882e104c2aa412b82ea254c193812b127222b41fb84c6864f0c9c21c8502864f109449283b309d2153c0eb84130b72145c23c8327115116e6095854f12650ece27481d71a1605dc1d9855d2511153e0eb81750ace254c2a7812b082e10542bd847907661de428b81771036342c46188a28a9f05d4212812b123224a428b84788767105c20a857b0e4a0eca274c17512a511e620b8413082a15ec35687bc82eb140c23c928302e911e6281817508f225142b381d7082e1054456857f0f021cfc91982f311c505d60ba884088f3140c2c088890ada4a1a0bac94509d2153c28185b90a4a1444208841510c211e43d687af0b8e222477680c9095605d42b28639205a25722e3c411082a03442b384aa8a9f04ac2a789448b8313e400245b9a3ce140e212892489ab1bec8db4425884a2512263c51709a1109609589390b72131c26a85c10ada2224212884109da254c910890d0d5e043445587fd0a063d1a2e0c4d52145168e2b585a2898f16e40958939098e2104290851710c24d5c4a944c7825624e40fc84d5084a131a2dcc4d5115a16e485388888b7315fc0ec812b1272105c20a8567084a1e04420873f24660bdc47145a38df6168a2aac32d0f751096265842488f31044209808308f1153e265893881730cfc05c453f8d72001229bc42d0856002c7ff44d587122184288852509a913a609589388897057c10d443d887e1ff2095c44b09d222d421e812b07120dc4436914b122d13b61f584d089d310f4288852309ab0fac268895281731ae405c44d1882e104c268412b887a105c209812b0a22148c1f5895309a31ab48c3857b0f7d04ae26a84d109d210f409584ed115a254c2d3842903262182214c43f0e9a4d4c70384d909b619d41cc820f085206ea276c3eb03ae105c20a857b0ef24ad2274c3890879135609584c689a304ac2b484c79112454445644b1887e1e6221ec43d1082112c9418924890f46b432188110f6212c221ec925087a078c090894508fb034438082f524e1112e09588ac887b04ac456843985062222213c5850ada1692212c411082a4cfc2b384d08767105c20986ad09d904ae095856b0765108e0ec8417082a14fc3a881fe881b10fc84f939487631d3c41086cb234904ae1d8812b0b4e1c04492412b8762169c206895d08460ec483885450a86254c21f939521ae1ff433a86690cce0e6409587c688470ec4838855d03b2105c20a857d0f02202c3689318881b0f941d8841312a610fc793440b887e21d21d9c3b120e10c9e1d983268763144429185290762219c1f2c57d082e104c35683b309d10ec629189530a2215f41d883b38e2e207446143b1882e104c0bd84ea874b3a8c82e80048747165c398922286b739541368fa086af0c343e9435585820d4682188fc868315942aa432d882a105c3bc43278a6e14d435684e886430dc41bb836b14e9016e03b88008033006402d431f82be09fa18ec585043a12b218bc56121f24682187c3c31316158436586d121d64c92169c1db09aa156a160c55f0aa90aee32c80a9235d0ae60c385a4854f234464f42a1852e031a14ac3dd03e90a3e64e8a9f02ae2c82008c01110090a16008881282df00440b742838022211a13fc0110571004e008801284f7004418b427580220aea133c0110529098e008830e849700443b0424980221c6a11ec0110cb9087e008864c843b0044318421b8022187a10cc011051d084600885f2841f00442e84209802217320e0c0110a9d06f6008864a8237004408d41bb8022131a088c011022106e600883b0836b00441d241b380220d5a06ec01101b905b600883b282970044190412b80221e9a094c0110509009e0088026820307bc0f8839d01e7150425640eb8abe03a61de90b881770fd480240b98d620012056c585218d01a628f84b280cb1a0433e91ae80b73424731402381b246c4919401997c23424212401180320bb44798011015a006410d82191e2a3c14350826b1eba19dc7a9401180ca02b4034801905fa0bdc17d82ed0436086433c867f0d02061c05c813b128e240c74e8e9b0022008c05d80e901d6016c16384a51de20a8446d40eb91a6407447740e987ce0fa444b40bb80320bb44418879094a016a011c8d910fe036448f40118022008c0fa81f1073a0f643ea821b043e070c1ac83a281731a0443b80ac80cb00649a480ad00d20bec10c8065027623e432f86790cee)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5b6671805d01022cb4504816d1726106c63c416d941247bc0b6837d0cb905b62b6863f07ba05b40f9801508951a862b28cf68cbb314c65291e11829192634c8ca880bb3404187805c8c7f0f74998463587a618d22f4c6ab0a2217a231ad0090d0a486a30fc0df0a86086c10c814e80bb01741758ce288fb187c31a43418ac2165482091ac856b1abc60f42af84f238aa0bdc2af056a0ee202ec0811412197431f805d0cda05ec63f8cfd166611f45cc417b94120d046398b27171a211407c83f3226e1d2c91e880d02f5017631f8a0907a619240478caf266a1a8c17c82f517ee4d0402e8c448c93282417a864919ee15e42b084cd1e161f2c3e68ff9101a2ea48d68c068d3f1abc62e463f8102282431f869f011e33f45998747195d1a7e50482f501de199473384cd158a022e35c808b19891a3e3578cc48c7f020450483d30c7e172c90d900905ea1a162a092da8c7f18fc67b8561099a3c2c3e587cd102e20348d691a1158a307a1a0c3410f961f347fc874127762bdc4228ac28ccb199406980d115d1199661c80cf164d19765048ce918ce33742b084cd0cba19345c0465d941233a4633865d0c962c6232ed1e1185213342b094010b2e1f343e8880d0e5e40cc64a91c92742032406f812f043203d43f5464d8af21c74422464ba7761d043e683408c932d845c691e116a518fe1fe81c10c3b05940738d7e8103340c30e8a090aaa0204553864914722194325863b8afe0fa42b283c310724adc204863f0c761e2c40b91a523a217fc015c6850055192e324841b1471192695c8a5b0c920b945364649a572296c0258a2507ba0c74206c40d151500ae33287fb0c910096012802a806700940194245804a0912004c0250011192601287828c6b00943e045af804a16ba318c0250f0918b601287d88c3f0094388461d8712020230ac3e907ce2d822f9c3dd0639171e639841b171911f69ee93ba81032ab42f98ce30aaa2cb41758a0908fa31cc0408b8d0b8e4f7492245c7819e171a040ca0924d603d417a8c390e5a020417c8bec88fb11f4504401980322f82300c2f515d117f614688b08bf3020c98e45f38aaa453c67145e59ef21c2c86e45e387b20c722aacd011a0628242aa85d50bc3133467b45d58786158485c45558aaa338a2e8c49d277917362bb83eb00d1172e2068cd08aab155468045b98d463d122aacd031412155426685b90b8f0bd461c45b98aee158499685930f9a20342028695265a14b47a486810f8d1556996854f8a5a3cc22a6d39f015114c63f9841f804a0f343e587cd102e20348e8927b080a1b7c34285ff0bae18f43ed4125824a107a28bc6af16ed140e8ec825b00f245ea18ec56d1c4607cc0238401063a02f487144eda3d2004481b40f3a74240448e481670a86037c10c80f3074e053c10d442581be112a211c56f105d045e1eb822d061a045a20bc3e70a711056374865927821a6c10782670c4a1a0a209c7cb10161ddc36893f886970fdc0ec8ff9102e0d2c3bf4411904203d43a78b54849f0c34127440d8d72022a1d9c74b103649ec8ba86ab02ee16fa196c27f265d0c9e39f87cb101649149b1859486471444254417b8d86402a012c17b06460ecc2bb80250ac6105c20a922b03ae14c4288874b1036103495188ad23a22d548ba927b0cbe0cb20bdc411004a0ecc2b18417082a48ac3e6881b106e4684433885502f60fdc1fa884b064e47fc428417b882200941d98563082e10540eb85770a62146c42c922b0f9a20dc0bd886688230ecc2bb80250ac6105c20a81d70a3e14c20bdc51102f50cb607a81770d5612a2191c925076615dc0128563082e105491581d70a62206c0bec6cb2649012e1f392f2804b0ecc444804b004a05f213dc16f0a150096025840d084a012c191895d004a09ec208841323d240dc917815f065a486405e802700ee3c5a196c5770a2222b40ec83f708460cb40bb881b0e9649ec8e88b550d56197c07a84a98a9a4a92012c04b064625741f0856f0a221044209903723d610fc25488ad0f3213640128f16895315dc0ec83f708460cb40bb881b260a142a13dc4a9252e09ec39144e98bca178c308432380960c8c206c51312a50e4e05e81cd0fea00fc0134323864615dc2b08393061e24921c9c417082a4a8c45681d907ee108c3c0877902ee202c40d90330dea464c48086ab0b7e2432191c04b02fb147c430417b9036039637a86f70d56197c206404b81ca22241d9817d12a615842bb8411082e104c20a817b09d214c42c983930f9a203436e8d651aea35ac23d86e5085e3574385804b1a820c8c44e44eb82d606ea274c98b1249134649d859282fb03944a983b3111205f44ae848709d222b20bec95d09a20ecc44484eb02fa2492254c04f1de6465c308417d8aee104420b841502fa25142af85910f961f343c087af095218e430891c51b5905f64a285770abe13340be8389105212ac42544eba3d22222268c88901ca13444a9895d124a13ac24388ac89d70ecc274c42502f513461d9888901ca254c26891e912b913462bb8167120210940be88ad06ca488448644ab8b120f9213dd2670c21012e2c4841108260a1c1fe8d7f017a12b413d804b1e3613dc78b44878b120a1c1fe903723d2004425643e58ade04341038633245e036c0dc432783460664425417b882e10540ec85790a61) (ReplayFast.packedGroup 6 0x201c1de45ef90120ef22e8d0ef09510ef63a6850f0a220b4e355867a857720242874293832e1a9a0fbd3b3087e0a420d0c1f700cf037c35d402d8b1a083401681db03420a4c16983bd0aba157c9cb8295154a032439a8cc3202e31c415d807f00cd0ef69d083f70af216341de936f0b26401c19893fd01ea1f2c355865f02ee44ac87785d0877b0f7428885ef0ba2150c3e5829503e63c2c70e843f0816004414842d385a6157c2bc8ca3077a22e41728c7085a7161c1fb85790b1a0b4c2f78593200e4ff43e586ab02ee4a84877850e8bdf161c28884ef254210fc3e5907e8527068401683f70b1a0a4c9d093d1170e401c19893fd247a1aac32f817701ea44ac8778449087e1afc05780a885272e1c14944ef8b0e1d34902850485270fdc2c693d105a600ec803833127fa48f43e586ab0cbe05dc07a8587225643bc95041a1805a15e431f81a123d6404415891c9272e15042a280df004e0a4c22485ef0d26144494842938c7e0ac48e480df004e065c8f5939707ee11241498291099e13342938cd4834300b40d084ef0d9b157c361c37d194513be01681a10c7e0fdc36191e9206e057c06f8027032e1124148851126de401c27783308d8b197c89546c3805a06841fb858d0e061a8c7b085ef0a221b1480345ef8c7e0fdc2bc85d10f963c2c70e85e98816104620880e48ba3161c2bc92a10bde150c26d84490bd1068631f83f7170e06848f4903702be037c013819708920a442889007066248f4277c6ab0cbe03d489542918a161aac89b80f51c0d06861ee8b870c7e0fdc2c68703034221145aa917518ca03d40bb82910ba2161c35f8511200e0cc4355865f22561124277802702be07cc0a78545074e0c4c16f90ae8d7f3d2420593b285a70f742a184db052a07cc073817083433fe43e5803a805b06840168b7f05a64f8401c92950fa21cbc4c58389146a28f4266903701924614099840380fe02a2169cb7f06fa0e2451841a18d7e00b416981a1071229ea169c6bf24421624016858d062a1b0c36686d50ade4c1c26d819d05a6081c25b84028d9b0dec1b28a8e8d870c5436d8703263d1afe91081a10b3d100e287927503031964308415ba44a32f2088c58908064004256819d02210156404839a80770b0466d40398abe2e2a016c6530c7e06c40f1858d09be1afc5b591eb02ce0ac48e487031d96037c0138055032e3b840a081810e721ccc0ad802d007200ec70b8f051e46025c21746bf86fa2dfa358c2c117150f8e8f59397242e0f8c90c81930b1218fc095901102ce47242a180df0726009c28880770736401a353c18d004d111622284908d3f28344ef831713d51a3e2938027050a47c2345d0bf032e4d4a2f4c02701be0a52149c5870aee18fc80882b12392150c06f8027032e112428785e90e99068609593a1042206ec0d081b905261742329c63f0b97485c1d392190326044c10d844b23bd167e65b836b192500861ee80208a2f0bd401b43efa3423c1c1f743a580ba00dc1ea8a090ade167c1d290110c2a476c7c78e050bd61a9434582eb105e434c2e580050a2e0ad434f892b0d1d185602e86fd006d0e9602e803707aa1bf4702805d0ade00dc41786fd0b3e476c11a82eb141218542c6852d0cfa0e9230ad0d30b950e9635c8005074a145c07c869e80cf211407c80668bc346845454149803a05247b3459f80ba15bc01b86d507fa45f491781bc85334cb468041bd8b163b8c0de403780ba46ac01b42538532098a01bc0371a0108b6971903c82fb4cb449f40eb8782107201bcce314121afc1f5803701d6194c11684cd02f908b661c8745164d05f6932859e81d70fac504822d04a603ac2af8c39171a24bc3c58ff9102e166499281770d561a3c759837d194903ae1f5857701d6133461c83bf125e12cc3c5881702f903ae2bb859524ca1f2c0758b531ff2205c2cc932502ee1aac75982b484a715dc2f0855f099a094a2f0c6a71719094e358926516a508b602e856f03b61b548f4858b02ca112c81b8235044f1fac060814d0ee900de67186bf045a28241728653006e17842bb859521721f2c1e08227102e4c9435588c9161d08b602e8a0905ca1a84212822d099a31cc5c680f9226e1b2c9b7422d884a196430883df07d615dc36d90b90b2a0ef43e58ff9102e4c94116903d18a61a7c1c3869d0d36007c5da825304cd08b60f18b6d0a2e059c1c3830d066608b43d540378c2a13345938b8d18e60f0401b46bf8d7e338c50486c3058233da361c3eb0fae1e4c497838914b503ae61c80eb18291afe6718389070e0bc452446bb81ce009a113c3c1077a2c1a112c225044e11f2350c55f19ed10968f48165084a40da30ac6150ca61a844fd92f317191a8657b86a115851ac69e98d7b01f20efc60346a79872250c63946a181f24f4a332c185067b0cf4004465b87d6158c3a2459f8b3e2ba2329c5630abe2c9a094c65b0ca604a232ec6af197118063578bd2811721147fc87cb0af2221202ec05d1a05020635c869f00090176045805d01021c0417a81e30b8f28240b6c0ef0cca39d2045c08105d60204504808b15ee2c9c8f08600811701748a780819412338c04083eb0cb90206671808100ba022c161905307d605b48f786a10c924ada0b6c88d158618ec593408b80ba02045048ce302da0fac97985c72296022a32ed2f319ed)) (q (ReplayFast.packedGroup 6 0x2a42c385112866163429990ef091a0fac19890070cbe1aac7f585a9097a130417882630aa6156424e8a8d0fc60aea0d0c2311e920b24029806f27d610fc0d081932432092c0e74231859208c404bc06f0b0e02a405084950cf2025a118c2c90022014ca19806f0b1a1c0c9f582d327d619642c383910332182428582310a110e46a1989e71e610b26008805328660444169805302223d24164806f0b1a161c21f90d70e06427c2a184d90cb212f49c1869d041d0b26037829181520bc405a4051885617c402842418162503401f92ac846313649c184470d3a099a098c43f26a5014e172813100a604941e0823117d62d7a118c0530f1a1d040988125267e2e2a098c05302620f0432b413180a61e2c3c688170e824cfc910928080a7004402982910f963fe41728ac1108a2bd2029c0110ae20a443eb87930f961dc440b806f20a6014c57a83eb087e162420483910aee1bdc99280e50cbe1aac28884c11fd616a409880f50cb20b2413182410c4a2a32029c01100de1634a0c8bcf07be0ac4029921882634c943558af51fb648943e48b1280a703d412581bb0462482409880c900fe44cc02943df8a663cc2148c0110ae2004478584cd16490a3e2b18b1683ef15dc59d40e98a3627c2037c0e900dd06862c38511022226940d0886f052103a600880e909de1b542b883df05ca07dc25885770b261f2c3e68ff90e820a3a258c43f0ae2161c1f583310cbe4e5485f85a90982154c2ac80730bdd07de1ef82e501d212c49e88b7f0a22161c04b886f03ed12c6288843f0aee0fac07288210e9e1e243588b4310e9127e288843f27c215e41f4841110e90f7e00880e907be4ecc35f85970f961f347fc874105ca0a3e24f828f157a40f4578449f96ca40f462543df802203a424f83df05ca165c3e687410f963fe42b8837d096240f485c83c1157512c6627933f15dd127e008865081d313bc074849f087e194c0c985270f3210a42a18862893f00444fa857113fa0df44ee898509924d32074c4ef093e218c2a18653096203a224fc0e9093e149c329d22100e9135e2668cda893f10a40d1819300e903a600880e927661afc2cb87cb0f9a205c3a08c93051e46849108b0a851f23f466d40e985ca00442b8858d0ca20f7c2cb87cb01d21dc433d853303260df49a686ab07d62bbc35790b915fa0e4429e934506bd03a600884ef0ca20f7c074828e87bf1334267837d193503a60c983df0cb215c42cb87cd0cf61aac86a860909ae136437786a50be215dc7d68fd11b9a1de485c80e9093e0f0458146518ae2387428d90b901d20f0458044ef8d4639f47b0908f1cfa1a8c0088f6100d60df427740978a4e025a277cca3195a192c58244eb899a193224ac43f0b0e10a40dc811325dd0a3e05b8ec51e62133c147406f80de27d220bc417092a11543ce44959e5211bc70644179e2e3c742318e0a86ef011402781cc864315dc81a927e852b0f0420b4259931e25dc0ab89de8343144404b93ea831b132479e41818af249e2094c8070a1d00860cb818d004101f62d9861080eb01f403a4097887e1a2a03ec32107120df4539407586422a0c1c18c8480d74304649402d86ee2f2a010c067206d0046008921d005a0604010851127d604440358425134a4fac288843f09de136435284e9091d01ae2b781670342065c04b81d0804300b4010806b00df0df44ef406b802247ac008858d03021a6c010802d05b219ec355921d0ade0f740f9829502c6019c357806b034a0d7c037825900fa04a428591af0a661a04249406b871225ba010c02d13e9004624a80110b1a1c0c01690c527d613ac90c85770b261f2c7fc8817134a49ec8e891750d56197c0bb806b00ea3acc186835f00423b4489544eba7d61634381885a892b004401681db092a149c90c869f09d610fc32886528d3f10fc00881db005a125490c85270ca61aac99c91110341194e4d290d902ee0a420d0c3dd02ce0ac40d046098a863ab224ac58d0e0643141cd820d07c6405c03a43e3a18a0e6c29e81110aee164c4d287cb102e3fe41ad86ab087e45d48e881770d890e6e088806ba44a279418789ee802301ac07a858d0e0600b4008839b00e901ae01681110b1a1c0c42d8011887e00b4008806b0b1a1c0c9f58f48873700b486293eb07c607f2035c0f5005a4314288806b0ca607f62bb85930f963fe45aa89a480d724dc008c0f500d600440fe802d0c1216243cc900903260e6c31f84d909b6142c06f86b7050a1252304c9a5226e1aac28584eb83321a7a1cdc7990a860a520fec06b03f90046035844f0b1a1c0c016839b01be039c00881fd05620a4c1c944958b62182c219849483fb1634381802d03f90e6e8e4858d0e0607f67a481118a3e25da035c58d0e0600b403580758d461c32035c0f50a2200b416c84eb00ea039c06f844f0b1a1c0c1ee801103e601ac2a18541073501d601681770dae07f2035c35b02221bc2008c011043e3cbc770806b00ea385c78a86090fb913ae27586a30b1a1c0c016870da11e3d82275c3dd03de00b416c851101ea0a542a1854109d61bc4355850f02ee07f60fe899f061e26a2378c5770b261f2c89283f70cf6267a275c16309d50d6e33d87c513990abe157835a8dcb2e1c9128c56826304c42cb45bb87ea16ea36bc0df01ce06e235fc4cf28411aee2a280c68d4f) (ReplayFast.packedGroup 6 0x401c91e93fd0cbe1aac07a817707ad0d6e2bb835b0a3e15641fa83f716b115662c983310f96197c7fc933b01ea08045bf435b94ca28cc1fa93d1064348f419881f781ea0c820c6ccdb00221324266818d0abe16240fb89cd13e20fd428f9225087e12ac1ad89e50cbe1aac0d18a9c83ef004426484cd031a157c086853d03ee043429e8011099213340c6855f2676197c2dd84ab8a3e0cc2133c3db03661baa0fbc551196505e61fa8178831b157c532897115220fd408684ab0a7a098c99d8a1d1506197c0bc886314aa48cc8d1873e82f3099c0c6403b970e05e2008c011071207da008c1f7007629a42af80110bb114ee2b1855f15e507de632803b83ee0e245c3803a89af0e4426b450b8a163e6a01dc03b07e615dc2ca87cb1ff207fc0bb818101ea19348348a470cbe0b1c35589f522563c24285c2fb1da100ee01d8b7e83ef12c4285803b0a760f9c2bc85950f963fe40ff817727a603d42c685871c4a07dc353865f0d56174229dca350abe15dc2ca87d70f2627140088a2c8a1700ec2bb8a931466161c2af83f520d216540c0865f0f9603d499d80f7126e4a82008c2f7002100f61f3803c89af15644f94495997a46b460d4053937617bc4e8403b8076135c1c88053092a43149b290b889af135c1c4803a89af014c9cb803b0baa043429e8a8f21720d941e08a81025628a201dc05327ee00ec6318c6b09ae0e444e68c0109ce12be1a091ad0c8614ec25744d7821a14f462b85bb0b590f965498a9b0682295214ad3f719c22c743118c2c8077014c9fb8295244200ec4f283ef12e10a5602993f70b1a043429e870307ea41a432f8ebd098241441638f9a80a70a5402983e5092a0e244b543e58b1204341f2853d07d60e2450b8a630ac616b224ad22100750a5614a805324421252258c55f154912561c8803b092a157c28544958aee0f9c26b448d86e2286a14ac10d0a7a16241f2805307120a545108a1b0d5e157c0fb42958ac60dc42bb829480a71234631855f0aee16543e687d10e821cbc24a8c0124662bc4255805313991256631855f0aee16543e588170022043429e91a118ad12362469221007627944f983ed09611236086853d0b120f942fd84950919188e4479232892b043429e858907ca17ec24a851f0ac6165c3e587cd102e1d043118625a44a32d2311d1a1088517ee24a8a9314aa157c2bb85950f9a1f443a0872f24662874255897100a700ec0698052891b2c542af848c892b0044086853d0bf612543118b15196a158c1f746238abe4f44008810d0a7a489465b45fb9526157c1fa85d3148d110e2218b0a8bdf15dc1a0403d8c8600f22ecd265149d0a5614a8a1a8ab327e41a089c086230c4458e4495a2f20042102c1b9095904ae2c4812b040a038406d84790372081a102c5890256125410281b908f208fa24ac3d902d607ba0c6c43f021a12544d8818c89c30fbc5b9448d96160fbe28f812f8aee138201dc391091a15641f780d30b76157c1608a4720d21f4432f872f025e03d42e985f9267600ea2e9c6af150516b63578a4687df123465a83ef1525156652a8c1b184a147c59c448d87220fac246892f0f221e2416083891549123624682c10f96205c1c48557a342294a246c38914ad10ee21d92650baa1232285c38912e913be5498a6523c22a6a273cc0101a6318a26bc539077e0e244b444b18d5e157c523443b8ac2157c21d448d8712297a21dc3891555105691989ba87c725ec4b4877b12e908fe80083a90d7618ca026c23f009a0124391406387c215bc03181f487bf161c89a43d78a6612a2119c23303d10ef64d4897b0e6a27ba1c8c2f500210c8632f933a85a714cc2c390ef217e06849ca933b0b5201cc15dc55305750b2619891d107ea2662148d3e5197d01be149806e84df16d481842678a220cc2096c5970e6204b2131c43f22750976651903319f506762c384ad033a06ea12dc045214906fe799826f1e1106b60d68e01037e3842120d0512152142a118c5610abe2aaa0fed05123b2464412d825d26c1073e27b913a82e34bd400681708343155c9ca8182812f15842af8c7680df149c41a4053a7aa14f2028c47708d638ba008c053002227d201dd3b313410046008805309ae3cf2008c2e500a627d42c6806f002200ec3818659015206c402983d70ae2025c29381c703921afc02882f1048208c49c889b11d863b7478c8f251e66050422a84e70641025e01d8053012e4ecc35f8f308077014c4fa801100de014c9e882910ae2163414f84df015210fc38186db0cb206842668c63007648943e58cb51ff248844228b7e8343113c7988f351e4a12242468f191e66174c2fd84370f461ea43f787e90b5a188c00c826526d506362478045092d014e17281a10022014ca19806f053e161c0e781fd0a4e0144791818d0db619649e086e910c63d6434d85430bb2099c10785f7088e3d74797862f0c8e1fb483d843b1c2e071c1de418d8342073c0fe85270a220044029943304c615dc2c987cd101a26941f4900712a2281c0c68a0084c7149c288922113ce3cf20fec1cf00de0684288801100a650cc131841507360f8c91080f503f9098e49b81a0839f163403781a1041a161c008805328660f5c05487030cb2073c29381c703920bc4118824127221a9a120c449048108c690b9219074e4ca419941cf8cb2))) (q (q (ReplayFast.packedGroup 6 0xb6a188c6810d923cca14ac3910baa0c4426b864b0529095e175801084ab0dec5a641b38daa076c1f083ff061a0ee414b8c8304ae09540d9821f23310f7e40b927b0d56474432f8ff922ea05dc5aa80f50ba202221d1c3c307822b1a171c2e30021014e02991ad09350c9e176801086430efc55c42f3970a1bb45a742db83ca0b4e1bf86a884c7043c99d420f879e157c19341a387da47520b7c6d50b0e0f7c346855b04ce083c223854a825310fc1f9820103fe03d40bb84c104c605bc09440bba466036447b405587ea4d0a00fc2230545004602a89950aee007c28e839100aa300c4e888ed14d200442c6851f2422164c9128af30f9631641e9922116ba107c0448c7721de15bc37e80732095015600f8aa5002201542b881a30a3e02ea0d1c487272d02ee28e805505b200e400f851d072201542b88c37051a076c1fa85350b1a40f407c8ff90e9e44dc05d87cb10421aac32f8597099e33b416980e480ab007c02a8aa4834320840724055803e1474501851f0aee164c3e58ff917522e2c91092251985007e28e81a3003e133402a81a113ae16ec4b541a18a3a068c00f84cd099201542af83f5057625ec500843f0b0e0fd428f84ab0f8a0c84912865f0d5626a40d089ee857715dc1e691ad0c86202c30c88170a22039456841bfa82e0c8a0d1c01f099a13242af851d072226ec4e1896907ea161c21f83910a3e12ac3e28321244a197c3558997137e06860d0933b272a16a40ee81a3057506d62af84ae80a7147c51e401f803e14741c880550abe00442bb85950f961f3440681b500a60d0428f8a7080a7015428e8391003e014c2bb80110abe16543e587cd101a06d406986ed14e20e8c17c8bb8836b205c8d08c0b17fe478c1fc8bfd061a13f49108b4a834b2b743258c0a80a7014c4eb4171877a39d2097c5970f9a1d040d2412d937e1bb44f7401f8a3a007c09681110aee0fd416087cb102e03941eb412d9e62007e00885870a3a0e4402a84df0b1a144400f83fd025a0f4c9f492db0a6643bc25692210a8a113c27c8f3d272a3c9400286750ce20b6c30284371e663cd40df87a90b9e3e1a096c391025a165c3e8872f0f9a1d042af87c50d5605c4097920323c210820b8c1a30a7a16fc07a92bd02e22bb41aa8c1882e320343a093bb23c62b7a097c55f025e192c9128c22825f04bc570412d8b2e1f343a083910abe0f8c2bb87c50d5604bc09681a30b7e05c40d2d2330dda264a0b8c98107e226f2096c9bf13de13144c3401f803e00441e985870a3a0e442c6853321de3cf49aa92db262e16a46bf867102e2006424480a8803f14442cb87cd101a004428e839100aa157c077801f0c9a06d41fa87c520d21aac32f81a505e60ef473a840302590ef6069942a85e70b1c78482f903f906962c385bf034a13dc85f401f8a3a165c3e687410f963fe4008839100aa15dca1683e320da007c1de8987098a26fa00fc3f305f2007a164c43f011106d60da91ad0591007e3e5801f1da20222164cab9169a16dc51641b5947a2dc41f88ac680ab01541eb80110dfa01542c6885a80e7161c04492a1088e13640da4055893e145c02a858f0a224f8420583f70821015628b849f099a10fc2c386d50abe0044179851d0aee164c3e587cd102e1d0416480890cbe2664a16933b272a16a485f87c503b6154c03980548a3b0bf400842f389be0bcc0bc45178022103e1fe86fd07aa103a24fc0110dfa3cf2044c8171ff2161c349917524f6154c0444415882a260a225c3f5145d0f5e28f851b153d0e6e1df83c318790cb6007832c831b059422540b989be02e202cc02f00b105e61c8851682bb160c0ae403d87ce0fa45ae4011831a0e24552801107120632008c01109922a7c008818d099a157c01e8179013a259a0bcc18d013a0e1c17d8a2a813b0fac24f8320807b157c00884cd099206340bc803d021a02741cd403d872225ec4b4803d12d5027621f83eb0b0e043499d84bf0d4e197c24e81b9066202742888677092d05e600884cd099206340bc8973021a0e6e29e8371150905e62af8011099a06340bc896b021a14f41b88a6282f315dc1f58179072225a41df8111096505e6086853d04c64cec32f86670cd205e4133807480d30efc034435b87860f04595418d831a0e6c2a8835b18c62df45498cd50a3a0fcc9fb858d247a4ff407a817709561f1432f86ab07ad0d6e2a8835b00210c8e2bc881b0e961f3493d91d122ea2d542c986ab0cbe05dc07a83228aa300441cd86bf031a154454989f319aa14749fb810d0a7a18922a8c01107361afc0c693f7099227c4086853d1966154454845d5899a27e44e085bb879a190c38c45ad952613344b8439b99b606349fb839b0aee4f442c987cb16fe143e1fb85ac87370044266818d27ee143c08692210735143e9e8818d27ee14f499d865f0db21b920c6c18d0baa318c5498b7d0a1e335428e8b8707ea16343e28331247a17649fe41298b0e04a2287c5bb031a1754549851f170e143a2ddc5d5031a2a4c5be8b150ac616ea2ecc65f01ea05dc35585d10981143e28783f70641143e21f858716b20fd43e284ab0d56197c99d93950aa613b428745d5802206341adc4c90abe0d6a2ddc3f70a3e0c822d6c43f0b0e3fe440b820103fe03d40bb933b100e197c9b8850e86b716341ad8b7b18c22a441f9851f0956) (ReplayFast.packedGroup 6 0x18c09781490f9a203412e412f8aee33fc652851f09a100d61c4857100c60694008803519b600440974035836a05243e587cd102e1d0401a8b1519c24e1463182e5184a4ac417689f2806b2c940a487cd0f96205c40687410d5a461c9c2838f03ce054410e8c7705c20ba401a8a06843b402c34a87f10a7d06d60a487cd0e8206d416d8b14836b05243e58817270a1f343a085150aea0bf412a8b252236484462782e518210696008806319ed05f608688ab030e130496192a700f6087a0b6c2231cbd05262ba884c821705b44c740ed8b1a05f2039c29700e502fe1d783a1066d018e1c4806281131454356867a80c70b4c008810b029200dc2af831104ea133416087cb0fa2205c39790b1017e03b436a8089034a06d4031929b05ce2f2a0dac3d905821f4439784cd06120a5c613929b17b20c34435821d253106960a4810b04ea004401b8c65034a0b02076c0bf062209d4266855f00220524085803705c61454169857705e60b043e5881721621f344068495061a0f643e8872f0b1a1c0c29693851bc606d41848297184e034c376929b1d262f7c43580ec836b13342738c6b036a300205fc0110292042c01b827505821f4439784cd05a602fc1c18c0d25360b9c5de40bf85821f2c40b8383052902261f0856f05821f4439787cb102e076c2af8011006e0b8c194903725ba02fc044431185a6157c0088149021600dc28a857701de164c3e587cd102e1d041a08515002216348c3838f24ee0c421a0c9c124662622188cae301a614b473442d384ea00440a4810b05821f2c40b82e5062200da14ad385189509d60a4810b13e9094e200811c837b0b94578411d8daa15bc91781bd23d1042e0a4810b00220e9408e812f8a2a163437e893e825b0ff42c593a307a60be42a686bc823b00441d2811d099a14542c6854e823b00441d2855f0aee14542c987cd101a0b8c17a91fd20a61f3440687cb102e09d48d693851375042e0a4812d02160bd408e812f023a03bc37e89410abe15dc28a85930f96205c9c282eb15b904762af85770a2a164c3e68741023a0bac20a41a585361f2a0b6d233138d04b60a482f5021614542bb855f0b261f34406812d099a05b44c091ad132505b63a0834d2466272a096c1490216157c2bb85150b261f2c40b90b105ea04b4097810b05ea0bac2bb85150abe164c3e58817216204b49c28577034a1bb457d412f8abe15dc28a816d0b2504b62af85930f9a1d04096812f04a6260427189ca82db1f2c40b87cd0e8205b213ad38513ad042e008810a82db49dc1c791868217282430a817902d901f681b922f00fa036c10e810a82930bb42c68011052a0bf428f83410772157c1b1820d0aee164c3e6880d0f96205c858814900fa0ef20a4c6b905a501f681b80db23d20f842b781db08020e5c13f82750292193c03e43bd87724d2424a43b9a2f21c0c49f4363a44a4d2465c43418abe004417e85770a3e164c3e5881706520bec1c58bda86530b8c9c28b58864f1ae4046429585da0a52171c3f7115d0a562af801105c6147c17e829485c7157c00885770a3e164c3e587cd102e1d0417e82e306234e1463242e3a4660bdc17e8c2885a74894046928319710a5658c803b15e1047628c803b8d5a1f12008c29507120044829825700a6147c5be803b0b1a095c193820d00a62df41718c25023a076c00882c3062215bc1f082e725ba2f5c14b807305a50c4648e8ce127ee14c201dc03b19690b8e26f82e302f104761c48257064e0e44029801113e6309458a856324061d043e69053023a2df216dd11b19210aee1df83c115c904762bc811c852b014c5524255931a446c4ee40538022414c02942539302446c4de406387de306a029c05300c6095c519855f064e0e444b38a2d03031334932409d877e2202031c05304ae094c03183910abe00440c084c90b5a133404e897283030fdc2bc855f0b2a41a452381810cbe03d412a82bb0f963fe48ba81770fae1e4c40b86ab052a341c2e942bb87c215bc96e8297206e42cc0ed86d500e64c1a14ac55714aa42dc131c387147d09563eb87930f9a1d0412a92331a0e287212ac969142a049452a40638722157c1fb8255099a018c4b4425587ee15e42ca8a4707ca1f343eb880d0f2625446838a5e84a715e42af858d07be00443e585930cd6098c1eb4069899a0d02031c4cd057625ea029c32706220a540ed83270722157c00887cd0fa22034397806304ae014c2b783e1206e4b7405f8069011313342c6820d0abe02241c484e081131334039808925360b9c1c48b3e811309545a74069933e15dc4cb83eb00d1014e8fe80530aee133421d82f280c71f2c40b8ff9064e0e442af80110af241b412b8063099a0fdc8ba8b5523a249ec1b1817701ea197c35590b71d660b6a031c327052a018c044407387fe425a031c7cb1ff2205c93d86ab23a2197c8ba81770ade0e4411a80110b1a018c039832904a5018e1c8806286c726fc03489e48113163412b87031e7901ce03990ef01110a561938295062315dc2af85930b2a13340884295864e0e4407787cd0e820a54a1682cf899a0ef4733429587120c9c2c68257041a1f2c7fc857920da1f344068741102e0e442af801108860fdc8e8927b22ea2d541ff851f0cbe1aac0bb80f505ce0d8c14a82cf07720c4426484cd0ab227c21dccd910e12)) (q (ReplayFast.packedGroup 6 0xcde28984b28653460c620850c863b2cc41e08beb0f16205c99290b10d562324667431ba16227aa179c2c1194d0b6ea09941d09650a764e292650f16133440b90b1198509c62b1895884d309a470f8f8d04e23db2051c2fb05fa028c9a4829c81470bb417d82fd05ee03ac16d8bfb17562f1c5f78b49176e209c05142db85fa0bdc16d8c1706f230aa16dc2fd05f603ac17682f305b5028e1e491ad03b2028a179c223078a0de466f8c6919d62e0c1fa828d0c8607648df82a506361dbc849427780a20bca135c00f001606ba134c26904d609dc71442699f3e09a47294051863a014410e431d88ca11c42398e32862339146c1845f1c750bce2a48e4285c7013c21842db83ca325a0d4c1a906b109760d8825c85530ea41d7835881d70bdc075423d8126149c222414fa4320ac423c41078432150c2a084ad040e0e9c0838479047a053a14cc09b043103ae17e80eb19c90a5e0e580a50d2d03ae075829681af190406b42978712008a14ac28d0efd03ae0d880eb19f109d61c08bdc84c7015440d425d8a320a6212ac3eb259e24ba0f2c37d03c901361f0856f23660132116c6b924c60012075c2ed01d5035e06b847c81d703ac63d414184462f52075c0eb28220e1c17d8baa8207040c05281fb039503ae1be8023165e47ac17d81e481bb4a1445583a90312063c10c80dd233503562b380ea80130f042bf83eb0812203c3c5878d04ea23fc7fc8817019a03548ba820123a249ec0a0805f058a00243b4834b0d120de438742158126009a102c30d068d028e14680a283f705840b4802683d7149c70441e5870e2f1a0dcc215042e1dfa0dac3f70895026634c83c9013106962b586ff0b49061621f85a9123505ae7fb87a482c70fd40a2c01b230d04b6213856d0b0a4a14455810d26920e7431981f301c2036c0a381b9171e19e426040a38146473440540d98b120812011c02305ea008c06c8701025a295c17e8975229e28840778418825b1c0417e914f052902ee3568a5a815b1ab4536403d8d5a2ad2011c02305ca2a9454a80d9004600f41788a6b231a02b44bb804b14460f7412e40ad815a213c31d8a70815b02b41c38a4c815b106c4bb403d85ee008e06c8023154a00f452a82ed12e2034c8d58a9b079a190c26291ad143a202c408872f0ede0aa440b8971072a461c01b82e7148a0214548825522de28ca01eca5923560bb405683eb007a407495c8a28815b0fac1768089230e00dc2b683eb05ce24bc3c6878f101a1cbc8d6897b149a021448d8aa28113222c411403d87d640744b2402381b200f45528a6b004629544b891ab09dd008e05680bb004625a40258a14804702ec0d283e700460224096804b145104b62b581fb034a03bc4e28e910f16132c40b81b5270a148c01b40898df60222011c28d07ce25ec4b2856b0df6159c011863903d6412c1ed896c817746dc37d8ab0815b052452c403d954a036401e80ad0aca02ec5328a4f0786190c1f586df1016205c8c38371025a488453140bb94b205241fa91ad098a202c50e881722a2461c54b92211156174c2e040ad8aca02b45328a4f07d62262056ca59079a190c146814910ae28cc0ec83f3235a202c4088ff9102e0d2c3bf876f22ea2d548c382a9028a03f407d80d70cc900f606c803d015a2a6c52f8a7115560f9c4e2901d0f1628a49a488ab102e454454793850d5e170455a403d81b2048405d8aab1526295c534803d146a1bec1df828d03b215fc4e2878b1ff2205c1a5877f22ea2d549c286f7028a03d407e865f058e13040c2850b0e761edc26940bb83ca02ec54d8a5f14e228f454083e9077e15fc204901d0f1628a440b856d07b24e1437b92a71c462ad432f816b02c6036c9008026817715ac37d84d5045a0b6c05d8a65149e0a5c50b40bb87b6412c31c826314aa28741e5828d0175098e1ed904b0c720bec171802304c50b8e1c38a1285b729d45288a19052f0fa480e422d946628b45089411145d079618a82fb0702079206cc29705ea0a5c1758297045a28ec06c8a7f011e4a0c4bc40d994ba0a5c55480d9156e0b6c53740d994ba29bc146822d14760a5c1e28aa905f2292c11180d9025e289a116ca6f14ba0a5c554822d156e0b8c52e82db8d321b84408876f0bfa0b6a116c297155208b4171ca7f011e0b6e17e8978845b29bc1e286fd051a0be4525822301b2289c8d782fd0c7225e411682a481b303649f19232829315940a4429795520a5c4bc808f14fe0df454c429785da0b8c54c8a6f07ce0b6c5378a99052e24b403e9411144d0a5e51d829705c70bdc52e42db956e0b4e2b28898852f29bc54c89c50f16205c1ef938515650a5607781a51ce909d62b38c2e84bb0e1c1b88a2b063a290a12ac57f102e143c8c383a4843b3ebc7e7846d1c8906d653389731522012c50f41a5834a034c0688a14834b259406c896880670504019414987ce2262096cab320de29b2044d2f3145100d601a8089025a05240978389170d052604480110d42389c01c412da72e022601a812d029202240d2407d8daa45e403e41a5825a00d40a4806300220e942e683bf05ee30e20a4c063002206940a4812f19b505260a487cb102e0b8c5be938505d62d72097c6fd0d7904b60968063002202241878cfe825b00d40978063002206941718b8b19b60bf409641a5874a0bf466e412f8022) (q (ReplayFast.packedGroup 6 0x47ac04b82fd0a2605e457a89d318e201f46024097a3d614ec2bc85930f963fe41fb9225200e45d435581770b7e316a025c1030036012c5af8c7d044e319428d8c6f0a22025c8f580a715ea0dc462d819903a205447f6873f0d962d8a04bc5790722025c070c50f0f15012e081801b00962d7c1048c6b19020fa41a2855d0ac6404457d40979a0e3012025c10300362d7c2bc804b18d60fa40c882b102ce025c06dd1c901b6038413f82930126072a04bc39118160efc04b90c88097040c63291eb00960bdc081857907d209c41f491eb0a7615e42c987d70f2624bc56e404b8a760e441f485790b261f5c3c9804a844f144c63c4209820608242bc91eb07d209c457a4209820647ac6338af1106245da0c8c27115f5012e138804a8207006c01a81b5002226541a28a6c8097341c56e403b8ac2172200dc03b0036012c0818c4b254602065628080820731941fe92a305f24dfc040404b832200ee01d9283020500ee025817900760e4456283268097082402589de8413040c20782090076040c951805d283a086a104c10307a64b64081803b009608242668ca2841318d41e986bd05f21a049a082090a063a72104cb9f179247845e041038096006c64940f38a261ab42b087c4815b39ec9c4404b803602b4025928302060bec65b837517b103b6356865c809702b400d80ed01e60ff48e092a300961852079c9f501da0fd4079812f02f103ce1fa80ed01e600dc097c563068903ce07683f50ac60ac40c982ff01e6100490d88c90412092c355809f236a401a079ccb7184e46849f3921281db03b407983fd23824a8c33f868105f24dfc35c84390b1602a425680a1038e011401f8019131a2f3c7ea40f387fa470480891c901e615049f490e7015103b658b80f302ce4a9c2a0900901da0c9c01b40ed87b2485c2e583a7045e0bfa056c01b01da00ee056801b006a089c01d812f1445089e01a857712e2004454980370abe13342898573270900ee1138a95044e004402e851f27ee00ea113c03504ae01749968977046215dc9c288210f120d1c2c840ad815a006c076c03525062a52056c03512ee15dc008804b02f22a9c52d807d899a4832025c5130ac600ea00dc0ad0036313c2af80ed00964d5c03e40ed85e6314a03ec01b015a00d4530401b815a012c00d82530ac6089a00dc0ad0096101c1338011006a29e450c8a7d003603b403e807484cf02b42b18011006a29f410dc5130075063e086858b250a22ac1ce8189031e09fc196823f0435094e9a588ab0312063c09882fb04fe2b2c1b68afc844f0f041f3813101921072098d285075222ac945919b053103b665380631501006e9a48a7305ee42c400d8a50815b012c0768131032202b457a4191806a29aa098c13102064d5c0404131802200d40c8813114d90646535851518f103b6076804a829f147c5114107a466296a076c0ed0206041c056814e82fb144c596414f86e20e1c0a74107820e1ae400286af0d5a3314a0882f70569041e17b810682071004186921b03224dec1cb8102829f0bec5664107829e485c0c98169074e0e7414b40ed85ee00d4083801101da22ac9a4848d0ade05f48f486670cd249740548266820f041c008851309fe504455341078aee0f9c13840ed85ee101c2c6870307ce004401a80ed020e14b4996934902fa1ae433b8fdf0d923f72083ca21145228540a28a2481db0c3c555941114bd03561e0856301aa20e42528538815b40448e480e101b6041a025c04b18a2012c4e9804b015a03b2098c34d22ed02b60988179015a47ac29d82f2815b04c40bc8513072200d40568a690abe19ea098c13123d629ac09891eb006904c657a865b119a300a076c04b01da05e4289898b18f903b6098822701da0c3c19b40ed81da0fac1df82b70ac20e245384227861e2bea098c65b01db0c3c605404b81da012c4ef40ed809603b42038131044e10941298074844f03b4025813107c215bc2c586d503ba0c7481b922f25ba4b6c2e58226863b012c1f38407002200dc2ba803514a20c7453c413187ce04c40bc85750a2609c4581855f05e70d3441b4131960a158c7f78c1281db012c07689e307ce423c3ad40ed80960f9c07681790aea144c9cb84b3078632b2076c04b080e43445f587910f120c3c179404b809603b41948131080e0e4401b857523d650cc1de8593069b0d343e543bd880e09ea098c3e723d6101c0988577076b50cc13884b3077e2602098c13104f7144c01b41318a220f6c0c993eb106a10fc09884290a8609ea194c04b006a25da025c04b01da0ed419443b987ce0d121dad1eb02f20f9c2b883448653012c0bc80350652450c1a3c4cd15490ca61f38328809703b41a391eb0ae2012c1b143af8aee12ca1b1c571164a0604573404b9fde012c61b434787ce00d42588011080e00dc1a2c83706534b243e5431d877e157c2fa40ed81da0c3c50642b78b1a10240088791056e1552076c0ed063a0f9c19b875b0d2a0ca219bd0110a8240249cb91c9080e163407991f30e060ca409f93e5000a415c1a28c230302332218ec0ed068e05e418e83e70ac215d41e18336869b205c1da434781da0c3c1f3941308121e2c40b8347076a01721a3c19307ce504c20487910f121e2c40b85770dee197ca0e82db0b2a1444267813116463fbc61a40ed880e1634381801101d9) (ReplayFast.packedGroup 6 0x414c01e82eb000e00a48f5805902ee15c403993cc80b300f4829851105d6001c01491eb039605440b480a91c2e15c49e685790b261f343a0805901e605c412940ffa01e18aa014c03d0b1a1c0c70b93cd0052072c0bb80ff04da09e478a812383ce3d4a07fc8a700e70fdc9fe40298af200f40b48167283a164c3eb87930052016613c82731ea639ec782402997b2341c07940078b1a0bac10682c3007a06c41ff830d2352001c1ed802f03f6072c1ab8247198e066434d80290a56113c0548d911c2e416407f8f150bee1f7a017c1e100e5001e2c687031c2e083401e82050a220b0ca0e8007033215dc295844f005e2f64136827904e63c547a98f0505aa0b5c86f92e11d563d7479781231ce900be1f582da800f385c6c8833f0a220c5401e81b10b1a072c77082ab07760cbc1958f611e0a177c017827300b208ac22787530eb214ac39b877d09be001c864838c855f433c9c38079035e09840078e7e85570c341a98eb284a72b341b88ace8217042c50141b3868227ca079cba306e22e8203ed1a1135900ae0158391062a018c2c682ab041a01f480b858d0a5a4cb46bb407d805606fc0bc403d80560c541728062805700d418a8063058603cc008932d00560aac54a803d0aee12c41f5820f00fa06cc1989007247a4aec9fe407d802201f42af8593200e1f2c35688170bc1083e0088253017700e41a2403d81e6083a015c231146e15dc0ec85930f9a0fdc4068331200e17fc01e80bb079a186436e80c30c7a175c01542ab862a0bac031407d806a004403e80e084ff06fc206420f806a083c2bb8593006a1f2c3e688170e8209fc4618107802203840838a2484ff28d45089233145908560569386841f158c2af8a20841311747e541eb80860cea0f3c07920c106fe26f832682f70abc73d8c3a82e30f2c2b181e6826715bc0a6861081e70c548298063806a04cc02981030036018c18683f902f603cc27e817081e703cc51e417b87f24402031c01b00a600d40318a3682e31f2c2ba84df265a08c42c941338206014c01a813309620ee2099c0351529036e54980d58abe0d1203ed38b150d018e9c58a8880a7035417a805301aa018c03e91eb05fa1bf42e3406381aa014c00d8063020501f617e805c80c7038401a806314b624ac17e8a0880a703540bd82fd0036040c03e813300a60e441f985790abe13ac06d89cb13020f3c1078ff9102e08040ff927b0eca0b140bb86ab069605c206dc55f09d603264c784c51419014e1c88103003601f42af84eb138e040c2af801b00fa13ac02991c90192059c09983f303b20f441468a0d235a0f3432180da82670e4403e805323d604ca0d0c629092d04ce2af84eb131e04cc4e341718b7e26fa099d2330e7e1d049e583b313d501fe907923280fb0bf40b8839100fe06842bb807d132e192c5ab407d898a01f44d4407f872205c4029901102ce47240649317037e1f2c3e687d1102e203439791fd099a0fd43b2865f026601fc0ea81cb09ee4e620b8c05323d60bf437e839101de06fc3e6874102e250b20dfc55f1e1613344d241a192fa2ae48f08ac682f7035417e8011020605ec0df81eb283a06820f5d0110aba06820dfd1eb0ae2068650183f30af22ea432689e90e9e387428881a0832300cc0ff417b80362e2a094c09b0429018e0318a3881b7202c408877f0ede0c0499182aa81ab036c01b8103003604a40bd8191037e15e41f381eb041209fc15a80d503b2258400482f117f10ad61878b3484ff07ac104827f0292504459a4209a526082413fc30f188d08260a48d0283d70bdc61f91eb0af20f9c2af83bf282205f425941bf837e0c3c5cd41bf87ce157c8f58ac30782080c1d7419180c628e42af803703220bdc52d4191877e4cb4864417b81b6338a094c0db19ed038601a8aa681b705ec0c881030022036c10480e1056a00440df827f07e615e415d82b703d5038615a855f09d6038413f83db0af20aec05380a9076204a215dc51b28325044618427f870e15e42af85930fae1e4c4e2827f07820bec564427f8abe4322070c57904fe4fac4e380e1138909fe1f9857907690826008827f063a00441588209037f157c27589c70292283206dc17b0322040c06d81bf0af2040c1f982bb0a2217a419442bba83a0d6c86441bf837e0bdc0df857105760c8486483298a3633b2190c3db07e615e40088527014e02a4094874f034106fe2bc8391057622e450140db802209fc00881670af20ac418e839b1172036c5014191820605ec0c88b8719b60ad458b81bf184d06465c3801119b613ac0c8427fa52605e20c8c1670562036c4fa417b8036040c0c8830f02f5082680891c904fe0424224913a82f72e5c18e817b05ee082218ed1eb00210bfe14691b8856f15e47fc878b138a104c62142b585ee05e20bdc39102f6269214cc4b304e20c82133c5631581094e01a8a38845f00d454b41eb8402166407a817703d5089e08284be84132d4456094111715064600d8b7e82f72d444988ac08207012c6284097906220da025c09705fa006c081804b012e2d7c0c881790ac220dc3e58ff90ffe1f341e8820902f62bd2104d16d061a316a0bdcc5b2022151c0b381db07a20fe4186817b0499064600d804b16be30142bc89d300d231c204bc04b061e3192019c05f0066079a025c1030036012c5af8c7d0af2))))) (q (q (q (ReplayFast.packedGroup 6 0x1c272803680bf01244d2402f8316009a004c02f00120a3c02a857900be2c5c6138cdb015a1cfc3a08ff9102e1f342ca84c919ae102c8ba927b09ca338a02fc00900aa15e414785930f9a1d0405c8b1680ab01245bf400980be076402a80d711be0bb460282fb174e002461b40f38002304a06bc37d01ad03961b283c10ac60fa42bc81d9138a203c3c588b303d23fe440b81b902b2054c065859904021bd427280fd067a06da06bc05507d2000480e8ca280bf02fc02f804916a203265c5941116be0de41738b4480bf012402f40bf80922b0202fc00116d500be02485110ae200bc02f8b7f0af2164c3e687410171017e01785710a2201240008b1515fe2b8c43e8abd078a07642bc85930f9a1db41768af1051a0fcc9fe923d00be03ec36c931b0cc619841838305044a0a9406b82a28173309c056d23319b500be017857907d20df42888271015900be2888049005d02b60008b04815305cc0ef912880f30d442ca405986fa2702029c9f906ca27ba025c98506fa2622024c04b00a6414c00d8059272e02a42bb804925460e945628079015a133416640ad862e330a03cc36b199d012682980590096014c05480010d46006c2c6870300f20e940c980488153006c4e38a0313a628341fa8317028a27ac91083a480f3414c02c857700f2006c56280a9184e0d9460e40a9a72e0a7466d91e119cd01e66028c7100d231f2024c5cb02ca040402490cc80e7003c0b28393020101660258053046a486481b83e10ade4b7406091e902be48bc36a81dd0002162c108814d026607b47c7867101ed014e0c7804b80b2014c951905300360f1c025857700e6309c6329213241a48441fa873f099e144440b80e519ad01ce2bb856307d6196c6028beb0f164b1c2598817099e14440728c308097414c02992a30096274c4e389f507ea27142bb878b076a205c28880e527d5014e02c90530036014c1aa8cf7158a01cc05c8c1c80e715dc1db4053a0a6006c02c81d70096274c5048053138d0166025898f00b24a8c1b18b1680b315dc0008b05165a015458b83fd20a62bd42c58ac5095a2c340bb83030d660d3c12182f915a90156000837d1609012e9a4805520a64a0c9ab801b0096332c1b28ce28097075c0258365183a316ca088cc280ab414c00d9349161a0d9402a404ba0a64d246328cb700964e4a02ad283162d014e56289eb04c60c6a025cc2700aa32da01dc26b044241540784001862a000400d80530aea012c01d8b9109be080c03985928077012c01e803b228e5072025c3150002006c0258059007a47ac560404b80b20c540008053009600f403c91eb00760a3c57389c505361e2a03ec0f9276d01e617e803d23d615c418a80010096014c02c803d23d6137c0be89e9131d01ce3e58817270a012a02cc563062a0004029821b009500ee18a800100a6012c1f98344805f099c017400185da0b9c000402f8aee01f2014c3f701c9001e683878b0af24994267850f163d000601e8001005e001c8f5802927d6144c0398a08805300bc0038001286600f436a83db005248944f5402f807a00048f582eb007a00bc13d82b1000e00ec02c93b2807700f4003802f007609ec158812500b2506201dd053015200ea017c03d000247ac17580790af202b4908803d000e000436a83db005200ba056c079007a001c00086d507b600a45738579024a1cac7ce4079807a001c00086d507b600a482982eb279900be129838706ea3e72014c30d005d00060008029000e0bac01e940127660ac40508285087e161c08d92ee80e70ac402cc07305090006014800105d627d2000c029000e00f400080ad05d64fdc0ad80790af215842c987cd101a1f2c40b8ff9007a001c00080ad00520324202869500b20ac4056816707b21a5c8fd80bf074e010c7c5811b0b624db433582dc80b301641d240c9a326306a056c16707b20322000c02900f215e400082eb015900be0178696815b2c749088c2c800301e42bc8029015a0004a0e85790b264f2c3e5400187f600f41e88579283a164c3e6880d0f9603cc90884050d2a2c3418687f1066a000401740f3857e3072056cc2724222c5a03cc02920a600ee1758b7e8053414c01d8029134a0fa42bc851126ca101c9f584090f163fe42cc820102ee03d4704827a807700ec014851300ba4e5c2bc83e9015a310c1df8d0700f235ea056c57907d226741e1840900f31e2c7fc8599040205dc07a85111c12387201dc40720a601e2014c0f3015a00f48a3803b21920e1c01440f3807a02b40b383d9080e001c82993cd01930c3434b40ad815a271c0648a02815b504c056812511022c92056d05301530e1c5a2407d87d60a6203ccb8b172e2dfc5a892b9134901663ff8cb680530efc5d64007a0a600f42c6800703a607540b08169005201e403e86d507b600bc02c8197042a09842d8860f25da433a03cc029007a001c0ea816903a63d2470b817b015209e40914029807a001c0ea81d300521b541ed802f007a059c0b49053168a01e4149807381de0452014c03d000e07540b381d30b1a01f47a48e17015200a45a3803d00e6049c1248eaa81530ffc0cc91c104f501f6175870280531e1c2bb8f0b0f96205c03e8029241a2b5203ccbf127162f42039c9ad06e226ba017c30d235200bc0fd4059835e0abc03c80ac805346845d040078a22) (ReplayFast.packedGroup 6 0x22c029812102f2018a026c0350099025e01c8af4810300e404584df010200e453540638092293c50b865b14c9014e034803901d225aa026c039011603ec5354039806a014c026803907ea022c00d8a2306aa04bc03140538116014c0038ac5009a04840bc92a3064d014e045801b009a014c01c804d0116006c1be8121000e05e41fa812f01aa2c52026c039009a0fd40348011012e2822026c3f500fe039400340398072048404580bb013a0e941fe83f501f6047402683448177022c07d80390036014e0908011006e0fd41be80da8073014c36d808b00d203ec01c409da546095a029c08b0b1601a402983fd27d2047425693a3022625ec0c480270c3a001a029c06900a600441d2405387ea022c00d809d00a602ec04b405380a62b144bd40bb884a001a045c069011602ec5af40e581fa05e205dc08b01760fd410740bb8116001c1fa80bb02f1025e01a80d512e900e6008805d006a00e4072408b806a040404b8977011600d40818a6906aa285a04bc1010ae2001c04b8178811700d40458aa4820300441d283f7020201f44ca834482030fdc16c834481fb50cc1a240fb802a001a07bca1d11fa2a4a008c0110722001a079d023000903a60bc800681cb25b4263897a805700ac4b6401581d2057c0c680e5002a019a074c63f03820e9c1ee81ef0c3e07ca072c58b02ca057c0c681bb047d01ce90c85cb032601ca071c28d21110386865900d03e1037690f90e481932a540648c9281af086410340c982ae2c5a05fcc1b1796088c64240b98a8207d2056c18b22e102769a481be80d30bf403f809d006a0fdc034807f007a00d4056837d14f102b603f8011006a2ab42af8097013901a654980d500d1027605682e900fe027401a8a350abe004451c81b5068902b603f809d006a00f4518837d1465027603f8011006a4d2413f408581ba038c098407f85ee001a037c4db00dd01a6008822e80c70044070405587da0bfa028c51100a1013611880228097040c62a4039862a018a01ac1b1006900a61738ada800f00a40248b5100aa271c0038c370abe13ac1758c04805300040038055007200a4025804d05f201fc2b09033098e2034042404d8af232b40348ca280970004003804916d60be41c08b44805300e4003802907a601540248001009a1bf417c82eb1c0a08d40258f051d5603e408182231765012e0258b6a80ff0e045fa4039800e00a402a8049000226944ef8039218a2834819880b102e0f140ec83f701320c5c93d805d13d61aac0cc83f906ba0bac180829513a500e61e986fd05f238144da836713d500a602a80070092000403f802900710216191805c805315e40429213241a484439f8e1d099a14442898817005233da042c571164a13ac1758af480730004024805500fe263c0858a030e7e00e49f585130592282203fc9a516d62b041aa8b8a80f31aac128406584d6072a02ac2fd000d012e5a2836716e900e62bc855f00fd001e0038c2700aa001c0248b8700721444a0093b316fe15e466d89f5099a16543e58817005100e601c804b000e2e1c02a80490aee164c3e5881700ca149c0148b7e80cb164c3e8872f13ea2dfc66b84eb010a319402fc2e717b100e60038b87009200e42c987cb102e015401b805991862dfa02ac0070002324c17d838117b1012e0038cda807315d42bc8b80800f0df4079804b0072001c000837d013a277a025c00700720124000837d0abe06044cd40098332074a003c0390002001c004804b114a0bec1bc8bf480972294656402586e23232004c00700920022003c00700720094000805500960df42af83bf193a146c8644055809200041be8b6a809747a481b831f243a08f201cc0010d8500960128049077e000401c88810d8500e601c9265099a2e2a012c025006e0b64179402580920efc000858d004a012c02a87030d463d843248d0280ab1a84003921d2192144402a851b19e1015681b91e9063e024c0328498809700043668049004a0efc28990c8804b00e4179837d16d900261878b96800f001c004802500aa012402580f50172407c39f4055804a002400380f5021e01542bc805901710156004805480b31cfc7fc820107e63192012cb170013001c07a8009078200942bc8ffc804b01245a880250012158c02483eb0e8a2692012c007004a15e407a83e904023fe43c589c506fa03ca012c02500920024003810f019200045a68b692822040a012c04916a1002600380f5000202fc2bc83e904023fe43c58d0706fa2b7a003c0490002002400380250ac601645a789c1184a30342bc84cd00f101660248009000e00940778001009615e402c80cf241a396435f84cd281e324405580a117ae08dc0b640598af2158c0d9873f0e82205c3e685930a2203a4461840b006d012e0008b65133e0d545be4025800e00244c48ae301de2c5426680d31ccd001e00380250092196c0928b50804b0024000802500b226f2012c0090096001c00080250ac6277491985790e7e1d047fc88170f9a0c8c2cc93250b261394504402587d215e41e0856303ae4324459840901ca05640a9878b0f1a3fe40dc87410b3208040128c2e8097002402f40078012012402580ef015a000406b83bf110215c400340d795be241c57240ad859e2afa025c0090002012a003c579077e0fa42598d070f163fe42cc8817264a)) (q (ReplayFast.packedGroup 6 0xe9400f802300ce0a0c17792cd258603540ad8373017903561e980d9028e004c06a80b881b30a0c06c8d7e81bf019c94183a5003e0ff41e981ab22f61a14256406787fa1ca494183a5003e066c0cf881925060e9400f819b033e008c14180df1afe019c873852d0359037e0cf84ed25060e9400f80230506044c10f810680270ff49f480130959036606f83fd01ce03648f48121074a007c0118053020f14b412e816d0b7103561fe93a500cd028e0a4812e806b001c051803506e2014c0ad40a3800e052406a80a306fa014c08840d5800e03541be803881ab0544003805301aa0e1c05e8ac50246093c0ac82f1020e50440a74151861a007c0b383d923d60e9412693670332497c1af81cb0a4e09f20a4c3890706043c0a4805302a105260d882fb02d503ce0a980f301320524074417182020dbc08140eb84de10c2000c00101d5008e000802282df0004153416d80024cd20b5c00125ed05860008a5c82b700044f64159800227520abc0011811054e0008b3682a300044fb414f800228120a6c001162105060008c8a826b000465d4133800233e2098c001172904be0008aae824f000463d412580022e22091c001134d04760008cd88237000460b4111800229fa087c001192d041e00089c8820700046104101800230aa07ec001178d03ee0008b4881ef00045ea40f380022baa074c001163503960008b2881b7000458440d580022642060c00115b102f600089b6817700045f340a3800225e204ec00118e902660008af8812f0004634408f800233ba045c00113fd02260008c32810b2a840e94081817a04d497240218ada4044010407f8b0222ac08681cf0b4901f635686f880f301c42264075800233ca031c00100ea018c1be8cae80c701d4031837d160e01e48d58cb080f31314652407584aa018a034c0010145018e025837d1952018c58281b107820fac8c3881b03ae030c410874f0e8215ec3568cad0ad22dac0c8913680c70214609404b800246ac07540218042012a028c0f31e8a01447a7404b809601a403a404b8096009400f83a503b615bc81b84e900d23e3c2d9806280d31a04025c069009601d6000933680d31c0c025c01f074a00940258f8f235e17ac2d990370ade076c031c843046a03040b7404b809640dc917802500c601a48f980b080d340dc91791e902be018c04a80270182009411a81c3039215bc36a801f074a076c70384fb0cf212a2031c001003e0e9403181d3033216aa031c01f074a009481b83e10ade1b540ed823525ba030427940518d8e0012025c01f074a0144055804a80a340dc91791e902be1a3c06085270ade1b540ed81d30a02125a026c27700a2013410e84691f6d013623a8644809700040f28275192d01265fa86991785009617a8015802a00862b6801f22ce0e9200ac2e5002a000435193350e063d8200ac007003647a40af903700ce007c1d28021002a00045ca8025006b00042d5402580020e1c1be804b178e03e403c9136803f000400f91ef0091007e00f82eb009a00d400f806300ea01a403e83eb004a414c5a6814516d100965b8914b004901f635685dd07d2306404488c280eb018c00f804d192230340348c9920a605141fb8b6480d346ac01a406385ca007a02fcced257230c202cc5290b4d0136026837d003e0e0402f4035800232ac01a804d85d6007a01ec00117e500d61be8006803f007c01a91ef18a200f426f803522960c9a01ec03d006a47bc00f807d16d500f601a91ef003e277a01ac001003e00d4025805313a900d601a8001007900d600083f5006a282c5ca8ccd230e03e40b540358002007c01a82f505f2081465540358002007c026804900690136000804d0002278403e8b6e809b0134029c001011d01368f58a0e8093023c00d40358002325c00083c313c200d45b74039800232aa00fc01f0072000400f803d89be2b141164039a29606fa00fc37d003e453c01c401f96fe007c66d8565013100e6003800105f20e045f940358afa22e200fc37d0022007c8a7802b8002341200fc3d30dfa0be4702801f229e00045db836718bd007e8a7800123d2057c1e986fd1c0a137c81b842323e606bc17c801f16f20d9c5a4401f8dfa108c2b783d325b60c5491782f9046e381400f80f90002137c93186b91d323ae40bf81411841007e00089ed06ce26da00dc0011415004667391ab000f3394000c00700920002003c035009a29ec03180070036004403a401b80d2007c00d800727a20444996812524424f8200fc011000d006e00d8039000e007c0a7401b8a26001a008c5130071001e034837d003e15c42bb85930f9a1d040038035003e00e40bc8106800f001c0088326800f00ac003801f0ae215dc2c987cb102e014c01a88c3146d001e003801a8057007c2b885770b261f343a087cb102e00d400d89f501ee4c0402c401f806a007c026802b024200441d283eb007a0df41a2855f14f1007e00f806385d6006a00fc02b009a2a4c16087cd0eda048400883a5007a29d400d80db072a0e3c1728a5501a6018c00f8a4480c70b9c00d4053a0a6006a024c2e50035001e1708006805701a4024804d00550126034801b05d60124026c01b05ca001a024c37d12e100e6003807f02f1006e045801b007215dc94f804d012d00e601c808b0102014c9418179009229aa029c04d0072) (ReplayFast.packedGroup 6 0x560338014824f06ac1e88308802b0be400a4067a29e0bd417e80ef0e02019c73a410f821e049c5bf410f821e0e2451b410f880e043c4d2813101762b044938b8a824f04ac0938b9682570bd45a8810f134a2e2c8f082eb16bd049e8d58130821f049c5a88131205e2b0408782f516fd049e09382fd16fd049e5c583eb0262160c00082d3172d043e0f183eb05ee043a01eced120b64b0401c400785f600f417e8387000d00ee0e581d5007200ec27883ab101204f2092c64300022c72091c52500c5043e56089a525e62e2a042c08501ee043c79840859e36021478c412181463cca08ec5a70cf2425208dc583044d046604b9154802711b4009411388de004a087c46b0025040e26580128203148400940fd88d2004a07bc467002503ce239801281d7118c00940e988ba004a072c45b0025038e22c801281b7115c00940d988aa004a069c453002503362288012819711d4009408588e2004a03fc621002501860308084805701fc01540bb82420082000d0c7000102e6882800080670f3c01940418ada437402087d48167179c17140a388ca004a04ed33d0666093498881ae8107020c009406d80da4dcc88c81a6811f07540d68022802f003c00b80b28117186c3078038809b013424c80128113004c297804c810f475c000402d805a0e2c1c38375150500b60168f8280eb021c0094069892e02740094053885e4b8401cc493082e004a00ac05300720e0401e4013802a004c17a8c3080270bf403a829f002601a203ac70100e9017e0c7812c8027004c00ac01519ad004e8a78015023a02e400a811d00260494047805f011605bc07c82f905ea02ec044822301a60f1414682a3203e1daa02fc01505fa047200ac0db01d2017c06c8cf500ea101c0658b21002a0df401180cd01460e145df40a380ea101c0658b21002a028a066c3eb04ca03340728cc1061a460434a80e3256d039603a840701962c8400a80e4819b01d420380cb1642005401180cd06de3302066c37d01b60a7c03a85f3019a106c5b340cb8786036c32b878d0e82032a074c0d919e903961b7802281b7036c4fe40e38aca33b206dc38705f62f8a06cd1ab00e9028e20380a307120302067ced51dae1b0476940cd989a2efc16f8c0e81974cfc676406780ce2c940678c3680d303bc0348e74802b40bc8f78014818b1c0402c409d824604bc09381491c7902665a28bf117862b543cd8bf4812f16d432a4069853e01a492380cf163d02163019126810316a4039c68121a501a6033924680ab16a4869402b8056004c03780a280574884037802300560da4037802300aa00ac062814c805700ac01c405580aa04ca033c0d101a62b9a02ac06f004600ac03380552442050417a806880ab00ac02a922102810156015806f00460154034c36f021d015601580db00de008c034811b24661d0c397873f0ee2034409082f9017217e407e816f034607dc02a406780e6019c040922120a601a40378023078e49dc39f81d7010a0da41bf82f901ed021609a809701c60402040d22100de008c03982f506d204d2033c07301d2054c17a922100d22b9c069812101de00ac0fc814d01721bf417c82c307aa019c0fe86f30486088c73b407380de0dec0114069805601a400d402b80ae0bdc01580572506001c1f5812b05da02640ab901d013900ae161805702564a0c003810d0a7a0fac18a806f01b200ac072808100460b0c0009413250601cc3c5878d102e1dfc3a0880d0c0e02141099015248a4934805814302aa175c34380cb02060c2c31e85ae8197084c1a486610c5a09143f680cb019a442a072c0572506001c037810d0a7a0a34081836f02c100ae000802a810301bc01180572506001c037812b021a14f416180d901020004a0980730f1a203433693190dbe175c042868700e61e343a0878b0ee2085c1f58315202a050c16586630cc218c41b7870e81b3000494181d7010b03cc07240818002504c1f592830efe1e2c0118073938a05c2037d357254601bc292803480df064c075914b235601bc09f80d880df4d74040807301d601bc0c9921926ae4a8c8a5824b03a60214306837d06e227642658c88810b0a24114408181d6064c214885280e703ac039921926ae064c488824b010901be968819301d6452c90c81190482044c90b83a700e601bc9ab92a3029e07348ef808103760a1404f8cb719ae05440ac8bd9048631920acce831d0e1194742415193ea336c0688b16829f03ac90c824b22964a8c2cf40eba6ae4a8c01a406f83260ddc90c8113037601bc91080eb1091052e385842d008a07420a4c12f08b6393a097c123024e11c422c8e3e824f11d4239820882470c446c1847708c23f12088c5431cb900b61c4802c820f1ab430040fb817a428a073c06300d5037e2a2916a81b318248b34031806246f206ac5b1214103068f78022817b024c04d81c7039204ec09c814a80ff01fc2d340b985d6049a033c0c1002603ea02bc0530035004e00982832506006a009c0130506414c093401385ea0ff40098287033a015c020803f1afd015e009828300ce1af41e98121050e0ff408982c30b1212b402b82f90079015e13287e32682015a033c28300a5004e94183a5003e019c96692c30172037c1e9858b11ca004c0f740b980ce4a0c1d2801f07fa0f4c05e81ab01ce02e425640bda506))) (q (q (ReplayFast.packedGroup 6 0xe0038023005600548d58139000e047409c80070006160c89d84c10cf21692001c0070276072486e81c705da4b0404980a702720bf417b8361089a16c49f28f8b00060ce403180e701da02fc77783431f45009e09e80550649005600b8023000e00ac018852900ca0bdc1768015007a00e402f86790cfe167437d81830d72011c01381cb057a43841d585b127ca13c401d823b23f620240334027804600ac00380310a52005400b80650072017c2ce86fb0306011c35c867f0cf2166c176803d05ee009c09e84c3093a03c406080e10d46019e70c8049020e3f9c7ab8fa300c23afa013c077020a12dc0fd802702be02a2023c6b9002e0bf4007800b04d6137422681cb27ca011c0b28169027a018c073880901da37c2032c42d0e16019202fc00705ee46dc04390d300aa1a0c0c382ad23ed00560038023006214a401586810cee017c02d801480bf001c33b808080a7014c7d580e91c6d014e07e80b4806300ac0038023002e074c0478147035e01ec016c5a70d0201a2015c023000e14942d386790d0200ac047804d030a1c2a015c0070a4a037c2c0925a802f001c00b802b0046486409c809080570bf400b922105f606c40164017a692005c17e800705f600b429480f300b1005e01581e3000e161417b810d22c640042008017025a00ac0f182f7002e088409d805f000e16140869001075a082c8b181dd20a60bec1d4803105fa014c40086e30b621ecc70c8bd880a7005c0038f790056078c17b82210276043417e85852002100402f80ed075a082c8b181dd20a60bec1d480310d720004029803902161a042d38d4f013a1a8c0738bd90256395a00bc0070b0a043480083a905f6005c09e80fb0136151406380d680bf001c2c2810d20020e9c105916305f600ac0f182f700be04ec66980170d2e018a02fc02b03c60bdc003810d027a088402f8585200210041d3820b22c60bec7bc804d0112353c313806280bf001c2c2810d200210041d3820b22c6000417d802b03c61a042d38d4f0a5e019c0314017a2c604f400b806c8057001c17b802b00be2b9a015c00700be4d2417d82fd04a60e1c015867f0d02001c2c282fb024e0bf458a8acf024a01fc7a5402b800e0bf42138b17000e161405e813720020e9c10591630b4e109c17d82f70056008c0e28627024500ae0038585017a04dc800840122c6109c17b81b1005604b696181ab01e102f605e928a825709b40748f98817b001c2d3858505f60bf409c80bd200210040164127800e017c17d800705fa049c294802315aa0e1458b4127800e169c079c679113503ae0758e0e81df033c707401380263ee47eb80fd1ca1004e0098fb501e638e2009c0a300263932021c12700ae04ac097859d01de010c8af8084808713d427b8071222a02bc7728043073a0932077c12d01dd04be899812e82630e7482f41038206336a095d133025604be09385a70d0201d2095c1270b3a04ac79e812d01ee04e47a98677002904b679e80fd1c2d04ae093859d01df3c8c79e8e9f22be3d4c0658e16810b3c8c79e80cd1e5d015e0938525056206640a5805703a604a42d38105212a19d403a4057824e14940cc85430a821424283805703a6497c03881fb01de477203ac08500e903be0cc852524be05a40e986ab229645fc15482f101de472c07a9137021d036606c812b1e3a0334794412b81ee039478b40578ada001c2b68056824f001c02b40a5861a072c14b80a5073a06a206ccf251e3203647994121a7ca014200fc01f0749042e7d98fc901b6392a067cf3302263c6205ace41019a3922048c5252075018631780610c060b1c890407d90060d7a03acf1d02423cfa033d30f0b7a03fa02ac6130976113400dc221027900560c390d2801b0bf417582f5002a006c3808075001a197c02a926b01ea214c4e989c7141215ec1fa90bd0ee6207c03e405585fa005400d800d0ce640b403a80c50046453c17a82eb00ce148c02a8a0880cf0bf400a91e7003501564e3806709721d2c3a0810a801b0bf400a801b0e02169c17e8075002a006c380800d0d06120402a400d85fa005400d870100ea0bac04885ed0866003494485a908f6169a006c00b0b0642fc006847b02b9024633e82fd002a006c38080b50122169a05ac2fd002a006c03a80c505d60be42d484c100724a249c7409185fa005400d80750a4619f438080c5229e0bd417c8441012249ac68588c7056617142e190830d6a02d44e780b704b2033a05ad1bb024e471a048c2fd002a006c3808583057201d424182f905d63b4417e8015003619f438082f5001a471c04889b480eb0bf400a801b229e1c0417a82f901de04ac33e812d026204cc501802300ea02d409781351c5e129471a41358946129c723412f804601d405a812f1bf612846fc41339d3e04aa098c67705fa005400d870121a6169c02a81870a4a016a097c0b5004601d46fe412d803640b407789ab12fe26cc47389b8825704ac17c801505fa26d2095c12b05fa00548d5801a82570bf400a801b0e0204ac34182f5055a04b417c80b505d6434c2d38055030e3b4415e8d0b001a471c048412d85fa005400d85830e020bd486981a50b4e01540c382ad0a4a47da095c2fd002a006c339902d141a0bf400a8a0305ea0bf400a89c70ce60bf400a801b0e0201fc3218fe080cf26644d481631345) (ReplayFast.packedGroup 6 0x2e00a86ad001603442b3801b01f2000c01c806d00ce31ac93d881b0e820b94119401ba76e005200cc1b10ad20f3c2be81d90d5a0fdc3cd88c3226e206c410874101861d3c01981fe802f0054001806d0016017c0098b150072005c0338b1c802f0fdc00a86ad000601b4005805f028a44dc57380f90379004e0018013000601b400a800b00be00643568017276e17741e080f915f60e1c0144019800601b400a800b00be00241d18016801300245628327002b000c004806d000200da005c0011406005400180190c5200e4055804d1ee2002c4d28ac500ed005600a801907ee051417889c6802b00545064019800601b400a801919ce0e1c4dc4019917a000c03689f4802b000c009c03500b1002e001803901560682001c003002a0024005803b004a004c026806f00f1004e7c486810025002e0058015802a000c00480190916011a00cc069008a10c42f8809700a1005600485368017000c01040098016002494b8e9f0086006c215826f00a1002e004804300f9002601c800903aa10fc0348491009e01ea004c03900c200c4050800b086a1d340cc80570029000e01380430002007c01c81b10012000c74f807300e9002601680071002016c003803b119637fc50180190cfe19bc03184c28007000c0044027804e01fc01c8081227a1a0406c408180020034021808d006d01fe0258039008601fc89e80791f120a4203fc039004e0212039c07301d2032c79440759e4a03ac79940739c26039470640038006033407e8e0c808f02cc047402d8046010c29b40278912457a010c02100e500560238061091e10cc13785048017005400580ab013e10b200ac00b008602ac14480748017010c023802d004e01fc0308081002a1214282885d00163c9a02bc67500ad0206021807f00fb01f403a407f8916000403f8f290da6010c000807f09163f2c12d86cf1f9901fe022807108fe02c203ec0430d0200c203dc5e7086501de2ed828a802b010c00a40739e363c9c0668f3080df185c09040258b460092036c0c50049019e88280248083010401240658bc60092031c94b00490186088802480b30164012405f8176009202bc185004901562f2802480a7246c012404ba3560092024d1510049011e2c0802480871494012403d8a46009201dc583004900e62948024806b1bec01240318b4e0092017c5a5004900b62d08024805715b401240278ad60092010c0211e4a034c78c402181c6028c78b40178d5a005a00ac0150049007600089f48037009400d852523cd006e00d8025008e027c292925f012a0004037802120e2015c0b9801d0632047c08e401b804a149400d804320e1006e0128525000206640e9925f154247742b6802100360f4c1684025801a000401a401ba3de009200bc57b07d63fd48d24015887a0e640c2400b8da23caa004cf191c1e036c79240039c1603a478b400180020e2c001400781de001c70580f71c25001e0658f1d01fa033a001c00305f60bf45ec400387120006011800305f6006c000800b002a0bdc17680b9000e04e4026806921763b4400486a300c60bf4073826917b1001e08e80068017001c34085a68003001c01185250a52006c17d8003001600040138537002d009e011800305f6006c0058001000e149401e8195004e14a4015805f007100ae00385250a520bf406e8801005a19f437380e68003001c292803d00c60654013852905fa0bdc34080010072200c3718bd90b6208e470c4001804e001c29282fd0002039c0154001800e166c000402b800e14a421585f10b623dc4340852500c60bf40158ce705da097c1fb8269159e2ef440a8bda8017008c00182fb0036009c0038529001600bc34080390e16072a017c02300060bec00d800b002d00b60298fc71c92036c7d84017800e252c0138525002e0bf42c191b72122021c25e86a301ce1c1433b80391ee209a404c400b800e002c2b68073000e002c02586a30ada0bdc07085290a4a14dc401802703960d7c70c815f0c2e0e7c0248691089a160c8db8e2300ee060c0f684b50cfe00b47298fd901fa3ef2016c02d005e3f047cb80611d7500be07b81131c9100b601d8fbe8017001c29485251006009c17e82f700c60154005844d0b62487c11c8bd904d246ac0734027800e14942948093038e457c013802d01b20d8403e402da47604641af40278276009c18981150251009e00385290a4a04e40e3802f0f6a42d200dc2fb0006008c17b801b0126009c0e381c905da0292013c093027604e400382f70222037c013812903f602b2013c30d018e0a841d483a10d2e070c9ef401b8046000c00380c105f6006c0e98195004e419c0168707212900b60168006804f001c0e98195011e07ec06f811b03a6023c0b48199004e00c47b88433238a4b5c04b905e8063001c2d386810931006e0118003061a001c06082fb05ee14a4292913305da006c018803900be015437d844d0c2e019a018c529061a00c4032860b00cf04c406a4065861a03fc315839d1efa07141ac401b85ee200c045803904be0a0400d402f87fe200c31b90b4804f200c00382f700aa11342c180270c2e0414017835e80ab01dc00d400b85ee001c40085830015011e2928008807b07140ba90dc807703dc0898e4680631a0433e904c8057005c087400b80160424013400385f6000a00ad0a7000d)) (q (ReplayFast.packedGroup 3 0x2404180110006383c750800b175d0046009800d162e00540068013002100560028013001a32dc001804b0026003400b8015022e309c2628cda802f02dc06486a300d63b1a003c681000d003e00a82f9001d00160068371000227d40018a950d5e0cfc0258015000a1ae4137904f19ce1cd40878017007a012466d8b17098a0bc461340178202020c00b81031e61005e01d80010096000c27c84ad0fd60e9c1ce81031e72383c03581eb175d0056006800300460e2c1c48bd880270e24004400f80120e2400e400b801e00fc02040098046000e001806d0012004c5bf8013000601b400a8039002e0064005806719c1) (q (ReplayFast.packedGroup 1 0x12c001805d1c4e043c03283831925000e01d8001002200ac029802f0006015400780f5000e002c057807113620362007c00d0026003c0818001001e) (ReplayFast.packedGroup 0 0x2600340028cb7000200240088013001a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30513 : (runProg 6 (evenMask 217) (s30513,get4 s30513 0) p30513).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1.H3 := by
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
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
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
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
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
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
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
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
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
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
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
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
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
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
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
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
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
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
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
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
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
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
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3911 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4097 := (m.poolC true [11, 42] [16] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4145 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4341 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4385 := (m.poolC true [22, 37] [16] 0 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4685 := (m.poolC true [42, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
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
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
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
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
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
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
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
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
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
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6173 := (m.poolC false [9, 15] [12] 0 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6293 := (m.poolC false [15, 17] [12] 0 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [12] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6601 := (m.poolC false [39, 43] [12] 0 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [12] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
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
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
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
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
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
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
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
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h16 h28 h42 h60 h63 h64 h80 h88 h102 h103 h104 h106 h120 h124 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u24 := (R u88 Z1201 88)
  have u92 := (R u28 Z1413 28)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have good : Claims4 f s30513 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3830,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z748 u16 16),Z4866,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1591 93),Z5420,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2587 49),(R (R Z6749 u16 16) u80 80),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z158,Z4152,Z158,Z158⟩,⟨(R u88 Z1022 88),Z4989,(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨Z1852,Z5575,Z1852,Z1852⟩,⟨(R u120 (R u88 Z2884 88) 120),Z6954,(R u120 (R u88 Z2884 88) 120),(R u120 (R u88 Z2884 88) 120)⟩⟩,⟨⟨(R Z323 u39 39),(R (R Z4443 u42 42) u106 106),(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1254,Z5117,Z1254,Z1254⟩,⟨Z2233,(R (R Z5838 u42 42) u106 106),Z2233,Z2233⟩,⟨(R u120 Z3310 120),(R (R Z7408 u16 16) u80 80),(R u120 Z3310 120),(R u120 Z3310 120)⟩⟩,⟨⟨Z534,Z4753,Z534,Z534⟩,⟨(R u60 (R u28 Z1428 28) 60),Z5262,(R u60 (R u28 Z1428 28) 60),(R u60 (R u28 Z1428 28) 60)⟩,⟨(R u109 Z2409 109),(R (R Z6332 u16 16) u80 80),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3591,Z7537,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3885,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z883,(R Z4912 u102 102),Z883,Z883⟩,⟨Z1712,Z5449,Z1712,Z1712⟩,⟨(R u60 Z2648 60),(R Z6805 u64 64),(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨Z182,Z4211,Z182,Z182⟩,⟨Z1114,Z5015,Z1114,Z1114⟩,⟨Z1936,Z5615,Z1936,Z1936⟩,⟨(R Z2994 u124 124),(R (R (R Z7074 u16 16) u80 80) u104 104),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z353,(R Z4520 u102 102),Z353,Z353⟩,⟨(R u28 Z1323 28),(R (R Z5150 u42 42) u106 106),(R u28 Z1323 28),(R u28 Z1323 28)⟩,⟨(R u60 Z2262 60),Z6020,(R u60 Z2262 60),(R u60 Z2262 60)⟩,⟨Z3352,(R (R Z7451 u16 16) u80 80),Z3352,Z3352⟩⟩,⟨⟨Z556,Z4774,Z556,Z556⟩,⟨(R u93 Z1486 93),Z5315,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R (R Z2483 u80 80) u104 104),Z6432,(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩,⟨Z3642,(R Z7622 u64 64),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4023 u42 42) u106 106),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z936,Z4939,Z936,Z936⟩,⟨(R u103 Z1797 103),(R (R Z5489 u42 42) u106 106),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨Z2753,Z6853,Z2753,Z2753⟩⟩,⟨⟨(R u65 Z227 65),Z4270,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1146,(R (R Z5066 u42 42) u106 106),Z1146,Z1146⟩,⟨(R (R u103 Z2026 103) u104 104),(R (R Z5665 u42 42) u106 106),(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,⟨(R u60 Z3054 60),(R (R Z7188 u16 16) u80 80),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨(R u1 Z408 1),(R (R (R Z4593 u42 42) u102 102) u106 106),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u28 Z1362 28),Z5198,(R u28 Z1362 28),(R u28 Z1362 28)⟩,⟨(R u109 Z2313 109),(R (R Z6173 u16 16) u80 80),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3452,(R (R Z7469 u16 16) u80 80),Z3452,Z3452⟩⟩,⟨⟨(R u28 Z585 28),Z4802,(R u28 Z585 28),(R u28 Z585 28)⟩,⟨(R u29 Z1503 29),(R Z5343 u102 102),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u113 Z2514 113),Z6576,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3733,Z7763,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4095 u42 42) u106 106),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z986,Z4966,Z986,Z986⟩,⟨Z1827,Z5532,Z1827,Z1827⟩,⟨(R u63 Z2802 63),(R (R Z6933 u16 16) u80 80),(R u63 Z2802 63),(R u63 Z2802 63)⟩⟩,⟨⟨Z284,(R (R Z4342 u42 42) u106 106),Z284,Z284⟩,⟨(R u88 Z1229 88),Z5090,(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨Z2197,(R Z5723 u102 102),Z2197,Z2197⟩,⟨(R Z3183 u61 61),(R (R (R Z7306 u16 16) u64 64) u80 80),(R Z3183 u61 61),(R Z3183 u61 61)⟩⟩,⟨⟨Z488,Z4685,Z488,Z488⟩,⟨(R Z1411 u92 92),Z5229,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u45 Z2332 45),(R (R Z6298 u16 16) u80 80),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3500,(R (R (R Z7487 u16 16) u64 64) u80 80),Z3500,Z3500⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4833,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1536 93),(R Z5373 u102 102),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u49 Z2532 49),Z6648,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3773,(R Z7836 u64 64),Z3773,Z3773⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3868,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z773 u80 80),(R (R Z4883 u42 42) u106 106),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),Z5426,(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2591 49),(R (R Z6780 u16 16) u80 80),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z163,(R (R Z4163 u42 42) u106 106),Z163,Z163⟩,⟨(R u88 Z1034 88),(R (R Z4995 u42 42) u106 106),(R u88 Z1034 88),(R u88 Z1034 88)⟩,⟨Z1859,(R Z5589 u102 102),Z1859,Z1859⟩,⟨(R u49 Z2908 49),Z6966,(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨(R u103 Z333 103),Z4471,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨(R u29 Z1267 29),Z5122,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z2238,Z5960,Z2238,Z2238⟩,⟨Z3319,(R (R (R Z7415 u16 16) u80 80) u104 104),Z3319,Z3319⟩⟩,⟨⟨Z539,Z4757,Z539,Z539⟩,⟨(R u60 (R u28 Z1432 28) 60),Z5272,(R u60 (R u28 Z1432 28) 60),(R u60 (R u28 Z1432 28) 60)⟩,⟨(R u109 Z2421 109),(R (R Z6341 u16 16) u80 80),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3613,Z7549,Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z35,Z3975,Z35,Z35⟩,⟨Z906,Z4919,Z906,Z906⟩,⟨Z1754,Z5458,Z1754,Z1754⟩,⟨(R u120 Z2673 120),Z6815,(R u120 Z2673 120),(R u120 Z2673 120)⟩⟩,⟨⟨Z186,(R Z4219 u102 102),Z186,Z186⟩,⟨(R Z1119 u24 24),(R Z5024 u102 102),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1945,(R (R Z5632 u42 42) u106 106),Z1945,Z1945⟩,⟨(R (R Z2998 u106 106) u124 124),(R (R Z7080 u16 16) u80 80),(R (R Z2998 u106 106) u124 124),(R (R Z2998 u106 106) u124 124)⟩⟩,⟨⟨Z366,Z4531,Z366,Z366⟩,⟨Z1343,(R Z5160 u102 102),Z1343,Z1343⟩,⟨Z2286,(R (R Z6044 u16 16) u80 80),Z2286,Z2286⟩,⟨Z3385,(R (R Z7455 u16 16) u80 80),Z3385,Z3385⟩⟩,⟨⟨Z561,Z4782,Z561,Z561⟩,⟨(R u93 Z1490 93),Z5321,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R (R Z2487 u80 80) u104 104),(R Z6448 u64 64),(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩,⟨Z3649,Z7735,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4052,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z959,Z4946,Z959,Z959⟩,⟨(R u103 Z1809 103),Z5501,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R Z2757 u56 56),(R Z6860 u104 104),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z247,(R (R Z4288 u42 42) u106 106),Z247,Z247⟩,⟨(R Z1169 u24 24),Z5073,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z2041,(R Z5678 u102 102),Z2041,Z2041⟩,⟨(R u60 (R u28 Z3061 28) 60),(R (R Z7200 u16 16) u80 80),(R u60 (R u28 Z3061 28) 60),(R u60 (R u28 Z3061 28) 60)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4600 u102 102),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1375,Z5203,Z1375,Z1375⟩,⟨(R u109 Z2317 109),(R Z6204 u104 104),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3460,(R (R (R Z7473 u16 16) u64 64) u80 80),Z3460,Z3460⟩⟩,⟨⟨Z606,Z4808,Z606,Z606⟩,⟨(R u29 Z1507 29),Z5350,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2518 113),Z6592,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3756,(R Z7774 u104 104),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4100,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z992,(R Z4970 u102 102),Z992,Z992⟩,⟨Z1831,Z5537,Z1831,Z1831⟩,⟨(R u120 (R u103 Z2819 103) 120),(R (R Z6939 u16 16) u80 80),(R u120 (R u103 Z2819 103) 120),(R u120 (R u103 Z2819 103) 120)⟩⟩,⟨⟨Z294,Z4370,Z294,Z294⟩,⟨(R u88 Z1235 88),Z5096,(R u88 Z1235 88),(R u88 Z1235 88)⟩,⟨Z2210,Z5738,Z2210,Z2210⟩,⟨Z3206,Z7313,Z3206,Z3206⟩⟩,⟨⟨Z499,Z4736,Z499,Z499⟩,⟨(R u28 Z1416 28),(R Z5238 u102 102),(R u28 Z1416 28),(R u28 Z1416 28)⟩,⟨(R u45 Z2339 45),(R (R Z6312 u16 16) u80 80),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3525,Z7494,Z3525,Z3525⟩⟩,⟨⟨(R Z695 u16 16),(R Z4840 u102 102),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u29 Z1556 29),Z5380,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2552 113),Z6668,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3799,(R Z7852 u64 64),Z3799,Z3799⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3877,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4904,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5434 u102 102),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2612 113),(R (R Z6786 u16 16) u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z167,Z4190,Z167,Z167⟩,⟨(R u93 Z1070 93),Z5002,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z1866 u104 104),(R Z5599 u102 102),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u113 Z2933 113),(R (R Z7015 u64 64) u104 104),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z340,Z4490,Z340,Z340⟩,⟨(R u93 Z1287 93),Z5133,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2242,Z5980,Z2242,Z2242⟩,⟨Z3325,(R (R Z7419 u16 16) u80 80),Z3325,Z3325⟩⟩,⟨⟨Z544,Z4763,Z544,Z544⟩,⟨(R u29 Z1470 29),(R Z5283 u102 102),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R Z2456 u64 64),(R (R (R Z6346 u16 16) u64 64) u80 80),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3618,(R Z7556 u64 64),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3988,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z926,Z4924,Z926,Z926⟩,⟨(R Z1762 u106 106),(R (R Z5466 u42 42) u106 106),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u49 Z2688 49),Z6841,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z190,Z4234,Z190,Z190⟩,⟨(R u88 Z1124 88),(R (R Z5040 u42 42) u106 106),(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨Z1949,Z5641,Z1949,Z1949⟩,⟨(R u60 Z3009 60),Z7086,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z4546,(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨Z1353,(R (R Z5176 u42 42) u106 106),Z1353,Z1353⟩,⟨(R Z2293 u124 124),Z6080,(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨Z3399,(R (R (R Z7461 u16 16) u80 80) u104 104),Z3399,Z3399⟩⟩,⟨⟨Z565,Z4789,Z565,Z565⟩,⟨(R u93 Z1494 93),Z5329,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u113 Z2506 113),Z6544,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3675,(R Z7745 u104 104),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4067,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z970,Z4953,Z970,Z970⟩,⟨Z1819,(R (R Z5514 u42 42) u106 106),Z1819,Z1819⟩,⟨(R u120 Z2764 120),(R Z6868 u64 64),(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨Z262,Z4308,Z262,Z262⟩,⟨(R u88 Z1177 88),Z5078,(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨(R (R Z2053 u39 39) u56 56),Z5693,(R (R Z2053 u39 39) u56 56),(R (R Z2053 u39 39) u56 56)⟩,⟨(R u60 (R u28 Z3068 28) 60),Z7209,(R u60 (R u28 Z3068 28) 60),(R u60 (R u28 Z3068 28) 60)⟩⟩,⟨⟨Z459,(R (R Z4650 u42 42) u106 106),Z459,Z459⟩,⟨Z1400,(R (R Z5215 u42 42) u106 106),Z1400,Z1400⟩,⟨(R u109 Z2321 109),(R (R Z6236 u16 16) u80 80),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3467,(R (R Z7477 u16 16) u80 80),Z3467,Z3467⟩⟩,⟨⟨(R Z615 u92 92),(R Z4817 u102 102),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨(R u93 Z1527 93),(R (R Z5356 u42 42) u106 106),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2524 49),(R Z6608 u104 104),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3761,(R Z7798 u104 104),Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4122,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z999,Z4977,Z999,Z999⟩,⟨Z1835,(R (R (R Z5552 u42 42) u102 102) u106 106),Z1835,Z1835⟩,⟨(R u120 Z2868 120),(R (R Z6943 u16 16) u80 80),(R u120 Z2868 120),(R u120 Z2868 120)⟩⟩,⟨⟨(R Z298 u102 102),(R Z4388 u102 102),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R u120 (R u88 Z1240 88) 120),Z5104,(R u120 (R u88 Z1240 88) 120),(R u120 (R u88 Z1240 88) 120)⟩,⟨Z2219,(R (R Z5768 u42 42) u106 106),Z2219,Z2219⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R Z7398 u16 16) u80 80),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z509 u106 106),Z4740,(R Z509 u106 106),(R Z509 u106 106)⟩,⟨(R u60 (R u28 Z1420 28) 60),Z5245,(R u60 (R u28 Z1420 28) 60),(R u60 (R u28 Z1420 28) 60)⟩,⟨(R (R Z2381 u102 102) u106 106),(R (R (R Z6318 u16 16) u80 80) u104 104),(R (R Z2381 u102 102) u106 106),(R (R Z2381 u102 102) u106 106)⟩,⟨Z3536,Z7522,Z3536,Z3536⟩⟩,⟨⟨(R Z719 u80 80),Z4849,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u63 (R u29 Z1566 29) 63),(R (R Z5397 u42 42) u106 106),(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u113 Z2556 113),Z6702,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3813⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3881,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4908,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5441,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2616 113),Z6793,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z177,Z4200,Z177,Z177⟩,⟨(R u93 Z1083 93),Z5007,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R Z1870 u104 104),Z5606,(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨(R u60 Z2959 60),Z7066,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R u103 Z344 103),Z4515,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨(R u28 Z1310 28),Z5142,(R u28 Z1310 28),(R u28 Z1310 28)⟩,⟨(R u60 Z2252 60),Z6004,(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨Z3335,(R (R (R Z7445 u16 16) u80 80) u104 104),Z3335,Z3335⟩⟩,⟨⟨Z548,Z4770,Z548,Z548⟩,⟨(R u29 Z1477 29),Z5298,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R (R Z2461 u16 16) u64 64),Z6412,(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,⟨Z3633,Z7603,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4012,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z931,Z4931,Z931,Z931⟩,⟨(R Z1787 u39 39),(R Z5475 u102 102),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2734,(R Z6847 u64 64),Z2734,Z2734⟩⟩,⟨⟨(R u1 Z195 1),Z4256,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u88 Z1134 88),Z5058,(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨(R u103 Z2021 103),Z5657,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R (R Z3048 u124 124) u127 127),Z7093,(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨(R u88 Z385 88),(R (R Z4563 u42 42) u106 106),(R u88 Z385 88),(R u88 Z385 88)⟩,⟨(R Z1357 u92 92),Z5193,(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u45 Z2299 45),Z6120,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3424,(R (R (R Z7465 u16 16) u80 80) u104 104),Z3424,Z3424⟩⟩,⟨⟨(R u28 Z573 28),Z4797,(R u28 Z573 28),(R u28 Z573 28)⟩,⟨(R u93 Z1499 93),Z5338,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u113 Z2510 113),Z6560,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3716,(R Z7753 u64 64),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4083,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z982,(R (R Z4959 u42 42) u106 106),Z982,Z982⟩,⟨Z1823,(R Z5523 u102 102),Z1823,Z1823⟩,⟨(R u120 Z2775 120),(R (R Z6886 u16 16) u80 80),(R u120 Z2775 120),(R u120 Z2775 120)⟩⟩,⟨⟨Z267,Z4326,Z267,Z267⟩,⟨(R u88 Z1182 88),Z5083,(R u88 Z1182 88),(R u88 Z1182 88)⟩,⟨(R u109 Z2121 109),Z5712,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z7293 u16 16) u80 80),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z476,(R (R Z4656 u42 42) u106 106),Z476,Z476⟩,⟨(R Z1407 u92 92),Z5224,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u109 Z2326 109),Z6284,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3493,(R (R (R Z7482 u16 16) u64 64) u80 80),Z3493,Z3493⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4826,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1532 93),(R (R Z5366 u42 42) u106 106),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u49 Z2528 49),(R (R Z6628 u64 64) u104 104),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3765,(R Z7805 u104 104),Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4134,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u28 Z1009 28),(R Z4982 u102 102),(R u28 Z1009 28),(R u28 Z1009 28)⟩,⟨Z1840,(R (R Z5566 u42 42) u106 106),Z1840,Z1840⟩,⟨(R u120 (R u88 Z2875 88) 120),Z6949,(R u120 (R u88 Z2875 88) 120),(R u120 (R u88 Z2875 88) 120)⟩⟩,⟨⟨Z308,Z4414,Z308,Z308⟩,⟨(R u120 (R u88 Z1245 88) 120),Z5110,(R u120 (R u88 Z1245 88) 120),(R u120 (R u88 Z1245 88) 120)⟩,⟨Z2225,(R (R (R Z5797 u42 42) u102 102) u106 106),Z2225,Z2225⟩,⟨(R u63 (R Z3237 u61 61) 63),(R (R Z7404 u16 16) u80 80),(R u63 (R Z3237 u61 61) 63),(R u63 (R Z3237 u61 61) 63)⟩⟩,⟨⟨Z518,Z4746,Z518,Z518⟩,⟨(R u28 Z1424 28),Z5253,(R u28 Z1424 28),(R u28 Z1424 28)⟩,⟨(R u45 Z2386 45),(R (R Z6324 u16 16) u80 80),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3561,Z7529,Z3561,Z3561⟩⟩,⟨⟨Z724,Z4857,Z724,Z724⟩,⟨(R u93 Z1580 93),Z5406,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2576 49),Z6721,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3820⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3854,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z767,(R (R (R Z4869 u42 42) u102 102) u106 106),Z767,Z767⟩,⟨(R u93 Z1593 93),(R Z5422 u102 102),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2588 49),Z6766,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z159,(R Z4154 u102 102),Z159,Z159⟩,⟨(R u88 Z1027 88),Z4991,(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨Z1853,Z5579,Z1853,Z1853⟩,⟨(R u120 (R Z2887 u104 104) 120),Z6961,(R u120 (R Z2887 u104 104) 120),(R u120 (R Z2887 u104 104) 120)⟩⟩,⟨⟨Z328,Z4446,Z328,Z328⟩,⟨(R u29 Z1255 29),(R Z5118 u102 102),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2235,(R (R Z5841 u42 42) u106 106),Z2235,Z2235⟩,⟨(R (R Z3313 u124 124) u127 127),(R (R Z7409 u16 16) u80 80),(R (R Z3313 u124 124) u127 127),(R (R Z3313 u124 124) u127 127)⟩⟩,⟨⟨Z535,Z4754,Z535,Z535⟩,⟨(R u60 (R u28 Z1429 28) 60),Z5263,(R u60 (R u28 Z1429 28) 60),(R u60 (R u28 Z1429 28) 60)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R (R Z6334 u16 16) u80 80),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3594,Z7546,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3886,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z894,(R (R Z4914 u42 42) u106 106),Z894,Z894⟩,⟨(R Z1733 u42 42),Z5452,(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R Z2651 u56 56),Z6809,(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨Z183,Z4215,Z183,Z183⟩,⟨(R Z1116 u24 24),Z5019,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1937,(R (R (R Z5618 u42 42) u102 102) u106 106),Z1937,Z1937⟩,⟨(R (R Z2995 u106 106) u124 124),(R (R Z7075 u16 16) u80 80),(R (R Z2995 u106 106) u124 124),(R (R Z2995 u106 106) u124 124)⟩⟩,⟨⟨Z354,(R (R Z4526 u42 42) u106 106),Z354,Z354⟩,⟨Z1327,Z5155,Z1327,Z1327⟩,⟨Z2273,Z6024,Z2273,Z2273⟩,⟨Z3357,(R (R (R Z7452 u16 16) u64 64) u80 80),Z3357,Z3357⟩⟩,⟨⟨Z557,(R Z4775 u102 102),Z557,Z557⟩,⟨(R u93 Z1487 93),Z5316,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R Z2484 u80 80),Z6436,(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3644,Z7630,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4024 u42 42) u106 106),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z941,Z4940,Z941,Z941⟩,⟨(R u103 Z1798 103),(R (R Z5492 u42 42) u106 106),(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨Z2754,(R Z6856 u104 104),Z2754,Z2754⟩⟩,⟨⟨(R u65 Z232 65),Z4274,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1148,Z5067,Z1148,Z1148⟩,⟨(R (R u103 Z2027 103) u104 104),(R (R (R Z5673 u42 42) u102 102) u106 106),(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨(R u60 Z3055 60),(R (R (R Z7194 u16 16) u80 80) u104 104),(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨(R u1 Z414 1),(R (R (R Z4594 u42 42) u102 102) u106 106),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u28 Z1368 28),(R Z5199 u102 102),(R u28 Z1368 28),(R u28 Z1368 28)⟩,⟨(R u109 Z2314 109),(R (R Z6176 u16 16) u80 80),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3455,(R (R Z7470 u16 16) u80 80),Z3455,Z3455⟩⟩,⟨⟨Z593,Z4803,Z593,Z593⟩,⟨(R u29 Z1504 29),(R (R Z5345 u42 42) u106 106),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u113 Z2515 113),Z6580,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3735,(R Z7769 u104 104),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4096 u42 42) u106 106),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z988,Z4967,Z988,Z988⟩,⟨Z1828,(R Z5533 u102 102),Z1828,Z1828⟩,⟨(R u63 Z2805 63),(R (R Z6936 u16 16) u80 80),(R u63 Z2805 63),(R u63 Z2805 63)⟩⟩,⟨⟨Z285,(R (R Z4343 u42 42) u106 106),Z285,Z285⟩,⟨(R u88 Z1230 88),Z5091,(R u88 Z1230 88),(R u88 Z1230 88)⟩,⟨Z2198,(R (R Z5732 u42 42) u106 106),Z2198,Z2198⟩,⟨Z3195,Z7307,Z3195,Z3195⟩⟩,⟨⟨Z491,Z4702,Z491,Z491⟩,⟨Z1412,Z5230,Z1412,Z1412⟩,⟨(R u45 Z2333 45),(R (R Z6300 u16 16) u80 80),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3503,(R (R (R Z7488 u16 16) u64 64) u80 80),Z3503,Z3503⟩⟩,⟨⟨Z671,Z4836,Z671,Z671⟩,⟨Z1553,(R (R Z5375 u42 42) u106 106),Z1553,Z1553⟩,⟨(R u113 Z2549 113),(R Z6652 u64 64),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3774,(R Z7841 u64 64),Z3774,Z3774⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3873,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z774 u80 80),(R (R Z4884 u42 42) u106 106),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u88 Z1641 88),Z5429,(R u88 Z1641 88),(R u88 Z1641 88)⟩,⟨(R u113 Z2603 113),(R (R Z6783 u16 16) u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z164,(R (R Z4164 u42 42) u106 106),Z164,Z164⟩,⟨(R Z1039 u92 92),Z4996,(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z1860,Z5593,Z1860,Z1860⟩,⟨(R u113 Z2921 113),Z6995,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z334,(R Z4478 u102 102),Z334,Z334⟩,⟨Z1278,Z5127,Z1278,Z1278⟩,⟨Z2239,(R (R Z5970 u16 16) u80 80),Z2239,Z2239⟩,⟨Z3320,(R (R Z7416 u16 16) u80 80),Z3320,Z3320⟩⟩,⟨⟨Z541,Z4758,Z541,Z541⟩,⟨(R u60 (R u28 Z1433 28) 60),(R (R (R Z5278 u42 42) u102 102) u106 106),(R u60 (R u28 Z1433 28) 60),(R u60 (R u28 Z1433 28) 60)⟩,⟨(R u109 (R u103 Z2423 103) 109),(R (R Z6342 u16 16) u80 80),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3614,Z7550,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3976,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z907,Z4921,Z907,Z907⟩,⟨(R (R Z1759 u102 102) u106 106),Z5459,(R (R Z1759 u102 102) u106 106),(R (R Z1759 u102 102) u106 106)⟩,⟨(R Z2678 u124 124),(R Z6817 u64 64),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z187,(R Z4220 u102 102),Z187,Z187⟩,⟨Z1120,(R Z5027 u102 102),Z1120,Z1120⟩,⟨Z1946,(R (R Z5633 u42 42) u106 106),Z1946,Z1946⟩,⟨Z2999,(R (R (R Z7081 u16 16) u64 64) u80 80),Z2999,Z2999⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z4534,(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨Z1350,(R Z5163 u102 102),Z1350,Z1350⟩,⟨(R (R Z2289 u106 106) u124 124),Z6052,(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,⟨Z3392,(R (R Z7458 u16 16) u80 80),Z3392,Z3392⟩⟩,⟨⟨Z562,Z4784,Z562,Z562⟩,⟨(R u93 Z1491 93),Z5322,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u49 Z2490 49),Z6536,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3651,Z7738,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4055,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z960,Z4947,Z960,Z960⟩,⟨(R u103 Z1810 103),Z5510,(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R Z2758 u56 56),(R Z6861 u104 104),(R Z2758 u56 56),(R Z2758 u56 56)⟩⟩,⟨⟨Z255,Z4292,Z255,Z255⟩,⟨(R Z1170 u24 24),Z5075,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z2043,(R (R Z5687 u42 42) u106 106),Z2043,Z2043⟩,⟨(R u60 (R u28 Z3062 28) 60),(R (R (R Z7201 u16 16) u64 64) u80 80),(R u60 (R u28 Z3062 28) 60),(R u60 (R u28 Z3062 28) 60)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4602 u102 102),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1376,Z5208,Z1376,Z1376⟩,⟨(R u109 Z2318 109),Z6216,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3462,(R (R Z7474 u16 16) u80 80),Z3462,Z3462⟩⟩,⟨⟨(R (R Z612 u80 80) u92 92),Z4811,(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,⟨(R u29 Z1508 29),Z5352,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u113 Z2519 113),Z6596,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3758,Z7776,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4104,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z993,(R (R Z4972 u42 42) u106 106),Z993,Z993⟩,⟨Z1832,Z5540,Z1832,Z1832⟩,⟨(R u120 (R u103 Z2823 103) 120),(R (R Z6940 u16 16) u80 80),(R u120 (R u103 Z2823 103) 120),(R u120 (R u103 Z2823 103) 120)⟩⟩,⟨⟨(R Z295 u102 102),Z4374,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u120 (R u88 Z1236 88) 120),Z5097,(R u120 (R u88 Z1236 88) 120),(R u120 (R u88 Z1236 88) 120)⟩,⟨Z2211,Z5745,Z2211,Z2211⟩,⟨Z3207,Z7314,Z3207,Z3207⟩⟩,⟨⟨Z502,Z4737,Z502,Z502⟩,⟨(R u60 (R u28 Z1417 28) 60),(R (R Z5240 u42 42) u106 106),(R u60 (R u28 Z1417 28) 60),(R u60 (R u28 Z1417 28) 60)⟩,⟨(R u109 Z2358 109),(R (R Z6313 u16 16) u80 80),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3527,Z7495,Z3527,Z3527⟩⟩,⟨⟨Z696,(R (R Z4842 u42 42) u106 106),Z696,Z696⟩,⟨(R u63 (R u29 Z1557 29) 63),(R (R (R Z5383 u42 42) u102 102) u106 106),(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u113 Z2553 113),Z6676,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3800⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3878,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4905,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5436 u42 42) u106 106),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2613 113),(R (R Z6787 u16 16) u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z172,Z4194,Z172,Z172⟩,⟨(R u93 Z1076 93),(R Z5003 u102 102),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z1867 u104 104),(R (R Z5601 u42 42) u106 106),(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨Z2942,(R Z7021 u64 64),Z2942,Z2942⟩⟩,⟨⟨(R u103 Z341 103),Z4494,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨(R u93 Z1292 93),Z5136,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u60 Z2248 60),Z5992,(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨Z3327,(R (R Z7421 u16 16) u80 80),Z3327,Z3327⟩⟩,⟨⟨Z545,Z4766,Z545,Z545⟩,⟨(R u29 Z1471 29),(R (R Z5292 u42 42) u106 106),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R (R Z6348 u16 16) u64 64) u80 80),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3619,(R Z7589 u104 104),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3992,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z927,Z4926,Z927,Z927⟩,⟨(R (R Z1763 u102 102) u106 106),Z5468,(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨(R u113 Z2708 113),Z6842,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z191,Z4236,Z191,Z191⟩,⟨(R u88 Z1125 88),Z5042,(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨Z1950,Z5653,Z1950,Z1950⟩,⟨(R u63 Z3018 63),Z7088,(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),(R Z4555 u102 102),(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨(R Z1354 u92 92),Z5178,(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R (R Z2294 u106 106) u124 124),Z6084,(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,⟨Z3413,(R (R (R Z7462 u16 16) u80 80) u104 104),Z3413,Z3413⟩⟩,⟨⟨Z567,(R Z4790 u102 102),Z567,Z567⟩,⟨(R u93 Z1495 93),(R (R Z5333 u42 42) u106 106),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2507 113),Z6548,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3689,(R Z7746 u104 104),Z3689,Z3689⟩⟩⟩,⟨⟨⟨Z87,Z4070,Z87,Z87⟩,⟨Z971,Z4954,Z971,Z971⟩,⟨Z1820,Z5515,Z1820,Z1820⟩,⟨Z2769,Z6871,Z2769,Z2769⟩⟩,⟨⟨Z263,Z4314,Z263,Z263⟩,⟨(R u88 Z1179 88),(R Z5079 u102 102),(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨(R (R Z2054 u39 39) u56 56),Z5700,(R (R Z2054 u39 39) u56 56),(R (R Z2054 u39 39) u56 56)⟩,⟨(R u60 (R u28 Z3072 28) 60),(R Z7282 u64 64),(R u60 (R u28 Z3072 28) 60),(R u60 (R u28 Z3072 28) 60)⟩⟩,⟨⟨Z465,(R (R Z4651 u42 42) u106 106),Z465,Z465⟩,⟨Z1401,Z5216,Z1401,Z1401⟩,⟨(R u109 Z2322 109),Z6244,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3488,(R (R (R Z7478 u16 16) u64 64) u80 80),Z3488,Z3488⟩⟩,⟨⟨(R (R Z616 u80 80) u92 92),(R (R Z4819 u42 42) u106 106),(R (R Z616 u80 80) u92 92),(R (R Z616 u80 80) u92 92)⟩,⟨(R u93 Z1529 93),Z5357,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u49 Z2525 49),(R Z6612 u104 104),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3762,(R Z7800 u104 104),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4126,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u28 Z1003 28),Z4979,(R u28 Z1003 28),(R u28 Z1003 28)⟩,⟨Z1836,(R Z5553 u102 102),Z1836,Z1836⟩,⟨(R u120 (R u88 Z2870 88) 120),(R (R Z6944 u16 16) u80 80),(R u120 (R u88 Z2870 88) 120),(R u120 (R u88 Z2870 88) 120)⟩⟩,⟨⟨(R Z299 u102 102),(R (R Z4394 u42 42) u106 106),(R Z299 u102 102),(R Z299 u102 102)⟩,⟨(R u88 Z1241 88),(R Z5106 u102 102),(R u88 Z1241 88),(R u88 Z1241 88)⟩,⟨Z2220,(R (R Z5769 u42 42) u106 106),Z2220,Z2220⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R Z7401 u16 16) u80 80),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z510 u106 106),Z4741,(R Z510 u106 106),(R Z510 u106 106)⟩,⟨(R u28 Z1421 28),Z5247,(R u28 Z1421 28),(R u28 Z1421 28)⟩,⟨Z2382,(R (R (R Z6320 u16 16) u80 80) u104 104),Z2382,Z2382⟩,⟨Z3540,Z7524,Z3540,Z3540⟩⟩,⟨⟨(R Z720 u80 80),(R Z4850 u102 102),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u29 Z1567 29),(R (R Z5398 u42 42) u106 106),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2557 113),Z6704,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3816⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3882,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4909,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5443,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2617 113),Z6799,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z178,Z4202,Z178,Z178⟩,⟨(R u93 Z1088 93),Z5010,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R u109 (R u103 Z1911 103) 109),(R Z5608 u102 102),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2979,(R (R Z7068 u16 16) u80 80),Z2979,Z2979⟩⟩,⟨⟨(R u103 Z345 103),Z4516,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R u28 Z1311 28),Z5143,(R u28 Z1311 28),(R u28 Z1311 28)⟩,⟨(R u60 Z2259 60),Z6008,(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨Z3337,(R (R Z7446 u16 16) u80 80),Z3337,Z3337⟩⟩,⟨⟨Z550,Z4771,Z550,Z550⟩,⟨(R (R u29 Z1483 29) u61 61),Z5301,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨Z2467,Z6416,Z2467,Z2467⟩,⟨Z3635,(R (R Z7611 u64 64) u104 104),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4014 u102 102),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z932,Z4932,Z932,Z932⟩,⟨(R Z1788 u39 39),(R Z5476 u102 102),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2742,(R Z6848 u104 104),Z2742,Z2742⟩⟩,⟨⟨(R u1 Z200 1),Z4258,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u88 Z1135 88),Z5060,(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨(R u103 Z2022 103),Z5658,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R Z3049 u124 124),Z7134,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R u88 Z391 88),(R (R Z4564 u42 42) u106 106),(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1358,Z5194,Z1358,Z1358⟩,⟨(R u45 Z2303 45),Z6132,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3425,(R (R (R Z7466 u16 16) u80 80) u104 104),Z3425,Z3425⟩⟩,⟨⟨Z574,Z4799,Z574,Z574⟩,⟨Z1500,Z5340,Z1500,Z1500⟩,⟨(R u113 Z2511 113),Z6564,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3718,Z7754,Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4084,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z983,Z4960,Z983,Z983⟩,⟨Z1824,(R (R Z5525 u42 42) u106 106),Z1824,Z1824⟩,⟨Z2778,(R (R Z6902 u16 16) u80 80),Z2778,Z2778⟩⟩,⟨⟨Z275,(R Z4334 u102 102),Z275,Z275⟩,⟨Z1193,Z5086,Z1193,Z1193⟩,⟨(R u109 Z2122 109),(R (R (R Z5718 u42 42) u102 102) u106 106),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z3158,(R (R Z7298 u16 16) u80 80),Z3158,Z3158⟩⟩,⟨⟨Z480,(R (R Z4666 u42 42) u106 106),Z480,Z480⟩,⟨(R Z1408 u92 92),Z5225,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u109 Z2328 109),Z6288,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3495,(R (R Z7484 u16 16) u80 80),Z3495,Z3495⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4828,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1533 93),Z5367,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u49 Z2529 49),Z6632,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3767,(R Z7806 u104 104),Z3767,Z3767⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4142,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u88 Z1016 88),(R (R Z4984 u42 42) u106 106),(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨Z1846,(R (R Z5567 u42 42) u106 106),Z1846,Z1846⟩,⟨(R u120 Z2877 120),Z6950,(R u120 Z2877 120),(R u120 Z2877 120)⟩⟩,⟨⟨Z314,Z4422,Z314,Z314⟩,⟨(R u120 (R u88 Z1246 88) 120),Z5113,(R u120 (R u88 Z1246 88) 120),(R u120 (R u88 Z1246 88) 120)⟩,⟨Z2229,(R (R (R Z5800 u42 42) u102 102) u106 106),Z2229,Z2229⟩,⟨(R u120 Z3304 120),(R (R Z7405 u16 16) u80 80),(R u120 Z3304 120),(R u120 Z3304 120)⟩⟩,⟨⟨Z519,Z4749,Z519,Z519⟩,⟨(R u28 Z1425 28),Z5258,(R u28 Z1425 28),(R u28 Z1425 28)⟩,⟨(R u63 (R u45 Z2394 45) 63),(R (R Z6326 u16 16) u80 80),(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,⟨Z3575,Z7532,Z3575,Z3575⟩⟩,⟨⟨(R Z745 u16 16),(R Z4859 u102 102),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u93 Z1581 93),Z5410,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2578 49),(R Z6723 u104 104),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3821⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3861,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z771 u80 80),(R Z4871 u102 102),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R Z1604 u127 127),(R (R Z5424 u42 42) u106 106),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u49 Z2589 49),Z6770,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z160,(R Z4156 u102 102),Z160,Z160⟩,⟨(R u88 Z1028 88),Z4992,(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨Z1854,Z5587,Z1854,Z1854⟩,⟨(R u49 Z2895 49),(R Z6963 u104 104),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u103 Z330 103),Z4450,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨(R u29 Z1260 29),(R (R Z5120 u42 42) u106 106),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z2236,(R (R Z5845 u42 42) u106 106),Z2236,Z2236⟩,⟨Z3317,(R (R (R Z7410 u16 16) u64 64) u80 80),Z3317,Z3317⟩⟩,⟨⟨Z536,Z4755,Z536,Z536⟩,⟨(R u28 Z1430 28),Z5266,(R u28 Z1430 28),(R u28 Z1430 28)⟩,⟨(R u109 Z2412 109),(R (R Z6336 u16 16) u80 80),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3595,Z7547,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3911,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z900,Z4915,Z900,Z900⟩,⟨Z1735,(R Z5455 u102 102),Z1735,Z1735⟩,⟨(R u120 Z2660 120),Z6811,(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨Z184,Z4216,Z184,Z184⟩,⟨(R Z1117 u24 24),(R (R (R Z5022 u42 42) u102 102) u106 106),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1940,(R Z5619 u102 102),Z1940,Z1940⟩,⟨(R (R Z2996 u106 106) u124 124),(R (R Z7076 u16 16) u80 80),(R (R Z2996 u106 106) u124 124),(R (R Z2996 u106 106) u124 124)⟩⟩,⟨⟨Z357,(R (R Z4527 u42 42) u106 106),Z357,Z357⟩,⟨Z1341,(R (R (R Z5158 u42 42) u102 102) u106 106),Z1341,Z1341⟩,⟨Z2275,Z6036,Z2275,Z2275⟩,⟨Z3359,(R (R (R Z7453 u16 16) u80 80) u104 104),Z3359,Z3359⟩⟩,⟨⟨Z558,(R (R Z4777 u42 42) u106 106),Z558,Z558⟩,⟨(R u93 Z1488 93),(R Z5318 u102 102),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R (R Z2485 u80 80) u104 104),Z6440,(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,⟨Z3645,(R Z7733 u104 104),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4028,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z953,Z4941,Z953,Z953⟩,⟨Z1800,Z5494,Z1800,Z1800⟩,⟨(R Z2755 u56 56),(R Z6857 u104 104),(R Z2755 u56 56),(R Z2755 u56 56)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4278 u102 102),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1164,Z5068,Z1164,Z1164⟩,⟨(R (R u103 Z2028 103) u104 104),(R Z5674 u102 102),(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,⟨(R u60 (R u28 Z3056 28) 60),(R (R Z7195 u16 16) u80 80),(R u60 (R u28 Z3056 28) 60),(R u60 (R u28 Z3056 28) 60)⟩⟩,⟨⟨(R u1 Z420 1),(R (R (R Z4595 u42 42) u102 102) u106 106),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u28 Z1369 28),(R (R Z5201 u42 42) u106 106),(R u28 Z1369 28),(R u28 Z1369 28)⟩,⟨(R u109 Z2315 109),Z6180,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3456,(R (R Z7471 u16 16) u80 80),Z3456,Z3456⟩⟩,⟨⟨Z595,(R Z4804 u102 102),Z595,Z595⟩,⟨(R u29 Z1505 29),Z5346,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2516 113),Z6584,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3737,(R Z7770 u104 104),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4097,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z989,Z4968,Z989,Z989⟩,⟨Z1829,(R (R Z5535 u42 42) u106 106),Z1829,Z1829⟩,⟨(R (R Z2810 u39 39) u56 56),(R (R Z6937 u16 16) u80 80),(R (R Z2810 u39 39) u56 56),(R (R Z2810 u39 39) u56 56)⟩⟩,⟨⟨Z287,Z4350,Z287,Z287⟩,⟨(R u120 (R u88 Z1231 88) 120),(R Z5093 u102 102),(R u120 (R u88 Z1231 88) 120),(R u120 (R u88 Z1231 88) 120)⟩,⟨Z2199,(R (R Z5733 u42 42) u106 106),Z2199,Z2199⟩,⟨Z3196,Z7310,Z3196,Z3196⟩⟩,⟨⟨Z496,Z4733,Z496,Z496⟩,⟨(R u28 Z1414 28),Z5236,(R u28 Z1414 28),(R u28 Z1414 28)⟩,⟨(R u45 Z2337 45),(R (R Z6309 u16 16) u80 80),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3505,Z7491,Z3505,Z3505⟩⟩,⟨⟨(R Z692 u16 16),Z4838,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u29 Z1554 29),Z5376,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2550 113),Z6656,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3793,(R Z7842 u64 64),Z3793,Z3793⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3874,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z776,(R (R Z4887 u42 42) u106 106),Z776,Z776⟩,⟨(R u88 Z1647 88),Z5432,(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u113 Z2604 113),(R (R Z6784 u16 16) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z165,Z4165,Z165,Z165⟩,⟨(R u29 Z1044 29),Z4997,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1864,Z5596,Z1864,Z1864⟩,⟨(R u113 Z2927 113),(R Z7010 u104 104),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u103 Z335 103),(R (R Z4487 u42 42) u106 106),(R u103 Z335 103),(R u103 Z335 103)⟩,⟨(R u93 Z1281 93),(R (R Z5131 u42 42) u106 106),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2240,(R (R Z5972 u16 16) u80 80),Z2240,Z2240⟩,⟨Z3321,(R (R Z7417 u16 16) u80 80),Z3321,Z3321⟩⟩,⟨⟨Z542,(R Z4759 u102 102),Z542,Z542⟩,⟨(R u28 Z1434 28),(R Z5279 u102 102),(R u28 Z1434 28),(R u28 Z1434 28)⟩,⟨Z2435,(R (R Z6344 u16 16) u80 80),Z2435,Z2435⟩,⟨Z3615,Z7554,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3980,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z920,Z4922,Z920,Z920⟩,⟨(R (R Z1760 u102 102) u106 106),Z5462,(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨Z2681,Z6839,Z2681,Z2681⟩⟩,⟨⟨Z188,(R (R Z4227 u42 42) u106 106),Z188,Z188⟩,⟨(R Z1121 u24 24),(R (R Z5036 u42 42) u106 106),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1947,(R (R Z5636 u42 42) u106 106),Z1947,Z1947⟩,⟨(R u63 (R u60 Z3005 60) 63),Z7082,(R u63 (R u60 Z3005 60) 63),(R u63 (R u60 Z3005 60) 63)⟩⟩,⟨⟨(R Z375 u16 16),Z4535,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1351,(R (R Z5172 u42 42) u106 106),Z1351,Z1351⟩,⟨(R (R Z2291 u106 106) u124 124),Z6064,(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩,⟨Z3393,(R (R Z7459 u16 16) u80 80),Z3393,Z3393⟩⟩,⟨⟨Z563,Z4787,Z563,Z563⟩,⟨(R u93 Z1492 93),Z5325,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u49 Z2491 49),(R Z6537 u104 104),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3653,(R Z7741 u104 104),Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4056,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z962,Z4950,Z962,Z962⟩,⟨Z1815,Z5511,Z1815,Z1815⟩,⟨(R Z2760 u56 56),(R (R Z6862 u64 64) u104 104),(R Z2760 u56 56),(R Z2760 u56 56)⟩⟩,⟨⟨Z256,Z4294,Z256,Z256⟩,⟨(R Z1172 u24 24),Z5076,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z2045,(R (R Z5688 u42 42) u106 106),Z2045,Z2045⟩,⟨(R u60 Z3066 60),Z7205,(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4603 u102 102),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1380,Z5209,Z1380,Z1380⟩,⟨(R u109 Z2319 109),Z6224,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3464,(R (R Z7475 u16 16) u80 80),Z3464,Z3464⟩⟩,⟨⟨(R Z613 u80 80),Z4815,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u29 Z1509 29),Z5353,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2521 113),(R Z6601 u104 104),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3759,Z7779,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4115,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u28 Z997 28),Z4973,(R u28 Z997 28),(R u28 Z997 28)⟩,⟨Z1833,(R Z5542 u102 102),Z1833,Z1833⟩,⟨(R u103 Z2829 103),(R (R Z6941 u16 16) u80 80),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R Z296 u102 102),(R Z4385 u102 102),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R u120 (R u88 Z1237 88) 120),Z5100,(R u120 (R u88 Z1237 88) 120),(R u120 (R u88 Z1237 88) 120)⟩,⟨Z2215,(R (R (R Z5754 u42 42) u102 102) u106 106),Z2215,Z2215⟩,⟨Z3208,Z7323,Z3208,Z3208⟩⟩,⟨⟨(R Z507 u106 106),Z4738,(R Z507 u106 106),(R Z507 u106 106)⟩,⟨(R u28 Z1418 28),Z5241,(R u28 Z1418 28),(R u28 Z1418 28)⟩,⟨(R u109 Z2359 109),(R (R Z6314 u16 16) u80 80),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3528,Z7498,Z3528,Z3528⟩⟩,⟨⟨Z715,Z4844,Z715,Z715⟩,⟨(R u29 Z1564 29),(R Z5384 u102 102),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2554 113),Z6680,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3810⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3879,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4906,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5437,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2614 113),(R (R Z6791 u16 16) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z175,Z4195,Z175,Z175⟩,⟨(R u93 Z1077 93),(R (R Z5005 u42 42) u106 106),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1868,Z5602,Z1868,Z1868⟩,⟨Z2946,Z7022,Z2946,Z2946⟩⟩,⟨⟨(R u103 Z342 103),Z4506,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1307,(R Z5139 u102 102),Z1307,Z1307⟩,⟨Z2249,Z5996,Z2249,Z2249⟩,⟨Z3328,(R (R (R Z7422 u16 16) u64 64) u80 80),Z3328,Z3328⟩⟩,⟨⟨Z546,Z4768,Z546,Z546⟩,⟨(R u29 Z1474 29),(R (R Z5293 u42 42) u106 106),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6352,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3620,Z7592,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3996,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z929,(R Z4928 u102 102),Z929,Z929⟩,⟨Z1765,Z5471,Z1765,Z1765⟩,⟨(R u113 Z2714 113),Z6843,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z192,Z4246,Z192,Z192⟩,⟨(R u88 Z1132 88),Z5045,(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨(R u103 Z2015 103),(R Z5654 u102 102),(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R (R Z3046 u124 124) u127 127),Z7089,(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨Z380,(R Z4556 u102 102),Z380,Z380⟩,⟨(R Z1355 u92 92),Z5181,(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u45 Z2297 45),Z6092,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3417,(R (R (R Z7463 u16 16) u80 80) u104 104),Z3417,Z3417⟩⟩,⟨⟨(R u28 Z568 28),(R (R Z4792 u42 42) u106 106),(R u28 Z568 28),(R u28 Z568 28)⟩,⟨(R u93 Z1497 93),Z5334,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2508 113),Z6552,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3690,(R (R Z7747 u64 64) u104 104),Z3690,Z3690⟩⟩⟩,⟨⟨⟨Z88,Z4075,Z88,Z88⟩,⟨Z979,Z4955,Z979,Z979⟩,⟨Z1821,Z5516,Z1821,Z1821⟩,⟨(R u120 Z2771 120),(R Z6873 u64 64),(R u120 Z2771 120),(R u120 Z2771 120)⟩⟩,⟨⟨Z265,Z4318,Z265,Z265⟩,⟨(R u88 Z1180 88),(R (R Z5081 u42 42) u106 106),(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨(R Z2056 u56 56),(R Z5708 u102 102),(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z7291 u64 64),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z470,(R (R Z4654 u42 42) u106 106),Z470,Z470⟩,⟨Z1403,Z5217,Z1403,Z1403⟩,⟨(R u109 Z2323 109),Z6260,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3489,(R (R Z7479 u16 16) u80 80),Z3489,Z3489⟩⟩,⟨⟨(R (R Z617 u80 80) u92 92),Z4821,(R (R Z617 u80 80) u92 92),(R (R Z617 u80 80) u92 92)⟩,⟨(R u93 Z1530 93),Z5358,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u49 Z2526 49),(R Z6620 u104 104),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3763,(R Z7801 u104 104),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4128,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u28 Z1004 28),Z4980,(R u28 Z1004 28),(R u28 Z1004 28)⟩,⟨Z1837,(R Z5554 u102 102),Z1837,Z1837⟩,⟨(R u120 Z2871 120),(R (R (R Z6945 u16 16) u64 64) u80 80),(R u120 Z2871 120),(R u120 Z2871 120)⟩⟩,⟨⟨Z300,Z4402,Z300,Z300⟩,⟨(R u120 (R u88 Z1242 88) 120),(R (R Z5108 u42 42) u106 106),(R u120 (R u88 Z1242 88) 120),(R u120 (R u88 Z1242 88) 120)⟩,⟨Z2223,(R (R Z5772 u42 42) u106 106),Z2223,Z2223⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R Z7402 u16 16) u80 80),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z511 u106 106),(R Z4742 u102 102),(R Z511 u106 106),(R Z511 u106 106)⟩,⟨(R u60 (R u28 Z1422 28) 60),(R (R Z5251 u42 42) u106 106),(R u60 (R u28 Z1422 28) 60),(R u60 (R u28 Z1422 28) 60)⟩,⟨(R u45 Z2383 45),(R (R Z6321 u16 16) u80 80),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3542,Z7525,Z3542,Z3542⟩⟩,⟨⟨(R Z721 u80 80),(R (R Z4852 u42 42) u106 106),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u63 (R u29 Z1568 29) 63),(R (R Z5401 u42 42) u106 106),(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u113 Z2558 113),(R Z6712 u64 64),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3817⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3883,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4910,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5447 u42 42) u106 106),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2626,Z6800,Z2626,Z2626⟩⟩,⟨⟨Z180,Z4203,Z180,Z180⟩,⟨Z1091,(R Z5012 u102 102),Z1091,Z1091⟩,⟨(R u109 (R u103 Z1912 103) 109),(R (R Z5610 u42 42) u106 106),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2990,(R (R Z7069 u16 16) u80 80),Z2990,Z2990⟩⟩,⟨⟨(R u103 Z346 103),(R Z4517 u102 102),(R u103 Z346 103),(R u103 Z346 103)⟩,⟨(R u28 Z1321 28),Z5146,(R u28 Z1321 28),(R u28 Z1321 28)⟩,⟨Z2260,Z6012,Z2260,Z2260⟩,⟨Z3339,(R (R Z7447 u16 16) u80 80),Z3339,Z3339⟩⟩,⟨⟨Z551,Z4772,Z551,Z551⟩,⟨(R u93 Z1484 93),Z5305,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2473,Z6424,Z2473,Z2473⟩,⟨Z3639,Z7612,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4016 u102 102),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z933,Z4935,Z933,Z933⟩,⟨Z1789,(R Z5479 u102 102),Z1789,Z1789⟩,⟨Z2743,Z6849,Z2743,Z2743⟩⟩,⟨⟨(R u65 Z221 65),Z4262,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u88 Z1137 88),Z5062,(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨(R (R u103 Z2024 103) u104 104),Z5661,(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,⟨(R (R Z3050 u124 124) u127 127),(R (R Z7151 u64 64) u104 104),(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),Z4568,(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨(R Z1359 u92 92),Z5196,(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u45 Z2305 45),Z6148,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3427,(R (R (R (R Z7467 u16 16) u64 64) u80 80) u104 104),Z3427,Z3427⟩⟩,⟨⟨(R u28 Z579 28),Z4800,(R u28 Z579 28),(R u28 Z579 28)⟩,⟨(R u29 Z1501 29),Z5341,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2512 113),(R Z6568 u64 64),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3719,Z7756,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4088 u102 102),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z984,Z4961,Z984,Z984⟩,⟨Z1825,Z5526,Z1825,Z1825⟩,⟨(R Z2785 u102 102),Z6903,(R Z2785 u102 102),(R Z2785 u102 102)⟩⟩,⟨⟨Z276,(R Z4336 u102 102),Z276,Z276⟩,⟨Z1200,Z5088,Z1200,Z1200⟩,⟨(R Z2133 u106 106),(R Z5719 u102 102),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R (R Z3181 u61 61) u64 64),(R (R (R Z7299 u16 16) u80 80) u104 104),(R (R Z3181 u61 61) u64 64),(R (R Z3181 u61 61) u64 64)⟩⟩,⟨⟨(R Z483 u42 42),(R (R Z4667 u42 42) u106 106),(R Z483 u42 42),(R Z483 u42 42)⟩,⟨(R Z1409 u92 92),(R Z5226 u102 102),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨Z2329,(R (R Z6293 u16 16) u80 80),Z2329,Z2329⟩,⟨Z3496,(R (R (R Z7485 u16 16) u64 64) u80 80),Z3496,Z3496⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4829 u102 102),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1534 93),Z5368,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u49 Z2530 49),Z6636,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3769,(R Z7822 u64 64),Z3769,Z3769⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4145,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1018,Z4985,Z1018,Z1018⟩,⟨Z1847,(R (R Z5570 u42 42) u106 106),Z1847,Z1847⟩,⟨(R u120 (R u88 Z2879 88) 120),Z6952,(R u120 (R u88 Z2879 88) 120),(R u120 (R u88 Z2879 88) 120)⟩⟩,⟨⟨Z317,Z4426,Z317,Z317⟩,⟨(R u120 (R u88 Z1247 88) 120),Z5115,(R u120 (R u88 Z1247 88) 120),(R u120 (R u88 Z1247 88) 120)⟩,⟨Z2230,(R Z5802 u102 102),Z2230,Z2230⟩,⟨(R u120 Z3305 120),(R (R Z7406 u16 16) u80 80),(R u120 Z3305 120),(R u120 Z3305 120)⟩⟩,⟨⟨Z522,Z4751,Z522,Z522⟩,⟨(R u60 (R u28 Z1426 28) 60),(R Z5259 u102 102),(R u60 (R u28 Z1426 28) 60),(R u60 (R u28 Z1426 28) 60)⟩,⟨(R u45 Z2395 45),(R (R Z6328 u16 16) u80 80),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3585,Z7533,Z3585,Z3585⟩⟩,⟨⟨(R Z746 u16 16),(R (R Z4861 u42 42) u106 106),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u93 Z1582 93),Z5418,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2579 49),Z6726,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3866,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z772 u80 80),(R Z4874 u102 102),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1606,Z5425,Z1606,Z1606⟩,⟨(R u49 Z2590 49),(R (R Z6779 u16 16) u80 80),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z161,(R (R Z4162 u42 42) u106 106),Z161,Z161⟩,⟨Z1031,(R Z4993 u102 102),Z1031,Z1031⟩,⟨Z1858,Z5588,Z1858,Z1858⟩,⟨(R u49 Z2902 49),Z6964,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z331,Z4470,Z331,Z331⟩,⟨(R u29 Z1261 29),Z5121,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z2237,Z5956,Z2237,Z2237⟩,⟨Z3318,(R (R Z7414 u16 16) u80 80),Z3318,Z3318⟩⟩,⟨⟨Z537,Z4756,Z537,Z537⟩,⟨(R u60 (R u28 Z1431 28) 60),(R Z5268 u102 102),(R u60 (R u28 Z1431 28) 60),(R u60 (R u28 Z1431 28) 60)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R (R Z6340 u16 16) u80 80),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3596,Z7548,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3974,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z901,Z4916,Z901,Z901⟩,⟨(R Z1736 u42 42),(R (R Z5457 u42 42) u106 106),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u120 Z2661 120),Z6812,(R u120 Z2661 120),(R u120 Z2661 120)⟩⟩,⟨⟨Z185,(R Z4218 u102 102),Z185,Z185⟩,⟨(R Z1118 u24 24),(R Z5023 u102 102),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1943,(R Z5623 u102 102),Z1943,Z1943⟩,⟨(R Z2997 u106 106),(R (R Z7077 u16 16) u80 80),(R Z2997 u106 106),(R Z2997 u106 106)⟩⟩,⟨⟨Z360,(R (R Z4528 u42 42) u106 106),Z360,Z360⟩,⟨Z1342,(R Z5159 u102 102),Z1342,Z1342⟩,⟨Z2277,(R (R Z6042 u16 16) u80 80),Z2277,Z2277⟩,⟨Z3382,(R (R Z7454 u16 16) u80 80),Z3382,Z3382⟩⟩,⟨⟨Z560,Z4779,Z560,Z560⟩,⟨(R u93 Z1489 93),(R (R Z5320 u42 42) u106 106),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R (R Z2486 u80 80) u104 104),Z6444,(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩,⟨Z3647,Z7734,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4044,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z954,Z4942,Z954,Z954⟩,⟨(R u103 Z1808 103),Z5497,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R Z2756 u56 56),(R Z6858 u104 104),(R Z2756 u56 56),(R Z2756 u56 56)⟩⟩,⟨⟨Z244,(R Z4280 u102 102),Z244,Z244⟩,⟨Z1167,Z5071,Z1167,Z1167⟩,⟨(R u103 Z2029 103),(R Z5675 u102 102),(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u60 Z3060 60),(R (R Z7199 u16 16) u80 80),(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨(R u65 Z434 65),(R (R (R Z4596 u42 42) u102 102) u106 106),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u28 Z1370 28),Z5202,(R u28 Z1370 28),(R u28 Z1370 28)⟩,⟨(R u109 Z2316 109),Z6184,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3458,(R (R Z7472 u16 16) u80 80),Z3458,Z3458⟩⟩,⟨⟨Z600,(R (R Z4806 u42 42) u106 106),Z600,Z600⟩,⟨(R u29 Z1506 29),Z5347,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u113 Z2517 113),Z6588,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3741,(R Z7773 u104 104),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4099,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u28 Z991 28),Z4969,(R u28 Z991 28),(R u28 Z991 28)⟩,⟨Z1830,Z5536,Z1830,Z1830⟩,⟨(R u120 (R u103 Z2816 103) 120),(R (R (R Z6938 u16 16) u80 80) u104 104),(R u120 (R u103 Z2816 103) 120),(R u120 (R u103 Z2816 103) 120)⟩⟩,⟨⟨Z290,Z4362,Z290,Z290⟩,⟨(R u120 (R u88 Z1234 88) 120),(R (R Z5095 u42 42) u106 106),(R u120 (R u88 Z1234 88) 120),(R u120 (R u88 Z1234 88) 120)⟩,⟨Z2209,(R (R Z5736 u42 42) u106 106),Z2209,Z2209⟩,⟨Z3205,Z7311,Z3205,Z3205⟩⟩,⟨⟨Z497,Z4734,Z497,Z497⟩,⟨(R u28 Z1415 28),Z5237,(R u28 Z1415 28),(R u28 Z1415 28)⟩,⟨(R u45 Z2338 45),(R (R Z6310 u16 16) u80 80),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3506,Z7492,Z3506,Z3506⟩⟩,⟨⟨(R Z694 u16 16),Z4839,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u29 Z1555 29),Z5377,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2551 113),Z6664,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3794,Z7849,Z3794,Z3794⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3875,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z830,Z4896,Z830,Z830⟩,⟨(R (R Z1655 u80 80) u92 92),Z5433,(R (R Z1655 u80 80) u92 92),(R (R Z1655 u80 80) u92 92)⟩,⟨(R u113 Z2605 113),(R (R (R Z6785 u16 16) u80 80) u104 104),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z166,Z4170,Z166,Z166⟩,⟨Z1065,Z5000,Z1065,Z1065⟩,⟨(R Z1865 u104 104),Z5598,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u113 Z2928 113),(R Z7011 u104 104),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u103 Z336 103),(R (R Z4488 u42 42) u106 106),(R u103 Z336 103),(R u103 Z336 103)⟩,⟨(R u93 Z1286 93),Z5132,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2241,Z5976,Z2241,Z2241⟩,⟨Z3323,(R (R Z7418 u16 16) u80 80),Z3323,Z3323⟩⟩,⟨⟨Z543,(R (R Z4761 u42 42) u106 106),Z543,Z543⟩,⟨(R u29 Z1468 29),(R Z5280 u102 102),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2440,(R (R (R Z6345 u16 16) u64 64) u80 80),Z2440,Z2440⟩,⟨Z3617,Z7555,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3984,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z923,Z4923,Z923,Z923⟩,⟨(R Z1761 u102 102),(R Z5464 u102 102),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u49 Z2682 49),(R Z6840 u104 104),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z189,(R (R Z4228 u42 42) u106 106),Z189,Z189⟩,⟨(R u88 Z1122 88),(R (R Z5037 u42 42) u106 106),(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z1948,Z5638,Z1948,Z1948⟩,⟨(R u63 (R u60 Z3006 60) 63),Z7085,(R u63 (R u60 Z3006 60) 63),(R u63 (R u60 Z3006 60) 63)⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z4536,(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨Z1352,(R (R Z5173 u42 42) u106 106),Z1352,Z1352⟩,⟨(R (R Z2292 u106 106) u124 124),Z6068,(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,⟨Z3395,(R (R (R Z7460 u16 16) u64 64) u80 80),Z3395,Z3395⟩⟩,⟨⟨Z564,Z4788,Z564,Z564⟩,⟨(R u93 Z1493 93),Z5328,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u49 Z2505 49),(R Z6540 u104 104),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3672,(R Z7742 u104 104),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4065,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z967,Z4952,Z967,Z967⟩,⟨Z1818,(R Z5512 u102 102),Z1818,Z1818⟩,⟨(R u120 Z2762 120),Z6863,(R u120 Z2762 120),(R u120 Z2762 120)⟩⟩,⟨⟨Z261,Z4306,Z261,Z261⟩,⟨(R u88 Z1175 88),Z5077,(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨Z2048,(R (R Z5691 u42 42) u106 106),Z2048,Z2048⟩,⟨(R u60 (R u28 Z3067 28) 60),Z7208,(R u60 (R u28 Z3067 28) 60),(R u60 (R u28 Z3067 28) 60)⟩⟩,⟨⟨Z455,(R Z4614 u102 102),Z455,Z455⟩,⟨Z1386,Z5211,Z1386,Z1386⟩,⟨(R u109 Z2320 109),Z6228,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3465,(R (R Z7476 u16 16) u80 80),Z3465,Z3465⟩⟩,⟨⟨(R (R Z614 u80 80) u92 92),Z4816,(R (R Z614 u80 80) u92 92),(R (R Z614 u80 80) u92 92)⟩,⟨(R u29 Z1510 29),(R Z5354 u102 102),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u49 Z2523 49),(R Z6604 u104 104),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3760,(R Z7797 u104 104),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4116,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u28 Z998 28),Z4974,(R u28 Z998 28),(R u28 Z998 28)⟩,⟨Z1834,(R (R Z5544 u42 42) u106 106),Z1834,Z1834⟩,⟨(R u120 Z2867 120),(R (R Z6942 u16 16) u80 80),(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨(R Z297 u102 102),(R Z4386 u102 102),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R u88 Z1238 88),Z5102,(R u88 Z1238 88),(R u88 Z1238 88)⟩,⟨Z2217,(R Z5756 u102 102),Z2217,Z2217⟩,⟨Z3209,Z7395,Z3209,Z3209⟩⟩,⟨⟨(R Z508 u106 106),Z4739,(R Z508 u106 106),(R Z508 u106 106)⟩,⟨(R u28 Z1419 28),Z5242,(R u28 Z1419 28),(R u28 Z1419 28)⟩,⟨(R u109 Z2365 109),(R (R Z6316 u16 16) u80 80),(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3531,(R Z7500 u64 64),Z3531,Z3531⟩⟩,⟨⟨(R Z718 u80 80),Z4847,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u29 Z1565 29),(R Z5385 u102 102),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2555 113),Z6692,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3811⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3880,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4907,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5438,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2615 113),(R (R (R Z6792 u16 16) u64 64) u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z176,Z4198,Z176,Z176⟩,⟨(R u93 Z1082 93),Z5006,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z1869 u104 104),Z5603,(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R u60 Z2947 60),(R Z7030 u64 64),(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨Z343,Z4507,Z343,Z343⟩,⟨(R u28 Z1309 28),(R (R Z5141 u42 42) u106 106),(R u28 Z1309 28),(R u28 Z1309 28)⟩,⟨(R u60 Z2250 60),(R Z6000 u104 104),(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨Z3333,(R (R Z7444 u16 16) u80 80),Z3333,Z3333⟩⟩,⟨⟨Z547,Z4769,Z547,Z547⟩,⟨(R u29 Z1475 29),(R (R Z5296 u42 42) u106 106),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R (R Z2460 u16 16) u64 64),Z6392,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3632,Z7594,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4006,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z930,(R (R Z4930 u42 42) u106 106),Z930,Z930⟩,⟨(R Z1786 u39 39),(R (R (R Z5474 u42 42) u102 102) u106 106),(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨Z2731,Z6845,Z2731,Z2731⟩⟩,⟨⟨Z193,Z4254,Z193,Z193⟩,⟨(R u88 Z1133 88),Z5049,(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨(R u103 Z2016 103),(R (R Z5656 u42 42) u106 106),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R (R Z3047 u124 124) u127 127),Z7092,(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨(R u88 Z382 88),(R (R Z4562 u42 42) u106 106),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨(R Z1356 u92 92),Z5185,(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u45 Z2298 45),Z6096,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3422,(R (R (R Z7464 u16 16) u80 80) u104 104),Z3422,Z3422⟩⟩,⟨⟨Z569,Z4794,Z569,Z569⟩,⟨(R u93 Z1498 93),Z5335,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u113 Z2509 113),Z6556,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3691,Z7748,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4077,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z980,(R Z4957 u102 102),Z980,Z980⟩,⟨Z1822,Z5521,Z1822,Z1822⟩,⟨(R u120 Z2773 120),Z6881,(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨Z266,Z4322,Z266,Z266⟩,⟨(R u88 Z1181 88),Z5082,(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨Z2083,(R (R Z5710 u42 42) u106 106),Z2083,Z2083⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7292 u64 64),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z471,(R (R Z4655 u42 42) u106 106),Z471,Z471⟩,⟨Z1406,Z5220,Z1406,Z1406⟩,⟨(R u109 Z2325 109),Z6272,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3491,(R (R Z7481 u16 16) u80 80),Z3491,Z3491⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4824,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1531 93),(R Z5364 u102 102),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2527 49),(R Z6624 u104 104),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3764,(R (R Z7802 u64 64) u104 104),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4130,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1005,Z4981,Z1005,Z1005⟩,⟨Z1838,(R Z5557 u102 102),Z1838,Z1838⟩,⟨(R u120 (R u88 Z2873 88) 120),Z6946,(R u120 (R u88 Z2873 88) 120),(R u120 (R u88 Z2873 88) 120)⟩⟩,⟨⟨Z303,Z4404,Z303,Z303⟩,⟨(R u120 (R u88 Z1243 88) 120),Z5109,(R u120 (R u88 Z1243 88) 120),(R u120 (R u88 Z1243 88) 120)⟩,⟨Z2224,(R (R (R Z5796 u42 42) u102 102) u106 106),Z2224,Z2224⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R (R Z7403 u16 16) u80 80) u104 104),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨Z512,(R (R Z4744 u42 42) u106 106),Z512,Z512⟩,⟨(R u60 (R u28 Z1423 28) 60),Z5252,(R u60 (R u28 Z1423 28) 60),(R u60 (R u28 Z1423 28) 60)⟩,⟨(R u63 (R u45 Z2385 45) 63),(R (R Z6322 u16 16) u80 80),(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,⟨Z3559,Z7526,Z3559,Z3559⟩⟩,⟨⟨Z722,Z4854,Z722,Z722⟩,⟨(R u63 (R u29 Z1569 29) 63),Z5403,(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨Z2575,(R (R Z6716 u16 16) u80 80),Z2575,Z2575⟩,Z3818⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3884,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4911,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5448,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2628,Z6803,Z2628,Z2628⟩⟩,⟨⟨Z181,Z4206,Z181,Z181⟩,⟨Z1095,(R (R Z5014 u42 42) u106 106),Z1095,Z1095⟩,⟨Z1930,Z5612,Z1930,Z1930⟩,⟨(R (R Z2993 u106 106) u124 124),(R (R Z7073 u16 16) u80 80),(R (R Z2993 u106 106) u124 124),(R (R Z2993 u106 106) u124 124)⟩⟩,⟨⟨Z347,(R Z4518 u102 102),Z347,Z347⟩,⟨(R u28 Z1322 28),(R Z5148 u102 102),(R u28 Z1322 28),(R u28 Z1322 28)⟩,⟨(R u60 Z2261 60),Z6016,(R u60 Z2261 60),(R u60 Z2261 60)⟩,⟨Z3351,(R (R Z7448 u16 16) u80 80),Z3351,Z3351⟩⟩,⟨⟨Z555,Z4773,Z555,Z555⟩,⟨(R u93 Z1485 93),Z5314,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R Z2482 u104 104),Z6428,(R Z2482 u104 104),(R Z2482 u104 104)⟩,⟨Z3641,Z7620,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4022 u42 42) u106 106),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z934,Z4937,Z934,Z934⟩,⟨(R u103 Z1796 103),(R (R Z5488 u42 42) u106 106),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨Z2751,Z6850,Z2751,Z2751⟩⟩,⟨⟨(R u65 Z226 65),Z4266,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1140,(R Z5064 u102 102),Z1140,Z1140⟩,⟨(R (R u103 Z2025 103) u104 104),(R Z5663 u102 102),(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,⟨(R Z3051 u127 127),Z7170,(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨Z406,Z4584,Z406,Z406⟩,⟨Z1360,Z5197,Z1360,Z1360⟩,⟨(R (R u45 Z2312 45) u61 61),Z6152,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨Z3451,(R (R Z7468 u16 16) u80 80),Z3451,Z3451⟩⟩,⟨⟨(R u28 Z581 28),Z4801,(R u28 Z581 28),(R u28 Z581 28)⟩,⟨(R u29 Z1502 29),Z5342,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2513 113),(R Z6572 u104 104),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3722,Z7760,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z4094 u42 42) u106 106),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z985,Z4964,Z985,Z985⟩,⟨Z1826,Z5527,Z1826,Z1826⟩,⟨Z2787,(R (R Z6932 u16 16) u80 80),Z2787,Z2787⟩⟩,⟨⟨Z281,(R (R Z4341 u42 42) u106 106),Z281,Z281⟩,⟨(R u88 Z1228 88),Z5089,(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z2189,(R Z5720 u102 102),Z2189,Z2189⟩,⟨(R (R Z3182 u61 61) u64 64),(R (R Z7305 u16 16) u80 80),(R (R Z3182 u61 61) u64 64),(R (R Z3182 u61 61) u64 64)⟩⟩,⟨⟨Z486,(R (R Z4668 u42 42) u106 106),Z486,Z486⟩,⟨(R Z1410 u92 92),(R (R Z5228 u42 42) u106 106),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u45 Z2331 45),(R (R Z6296 u16 16) u80 80),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3498,(R (R Z7486 u16 16) u80 80),Z3498,Z3498⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4831 u42 42) u106 106),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1535 93),Z5371,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2531 49),Z6644,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3771,(R Z7832 u64 64),Z3771,Z3771⟩⟩⟩,⟨⟨⟨Z141,Z4146,Z141,Z141⟩,⟨(R u88 Z1021 88),Z4986,(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨Z1848,Z5572,Z1848,Z1848⟩,⟨(R u120 (R u88 Z2881 88) 120),Z6953,(R u120 (R u88 Z2881 88) 120),(R u120 (R u88 Z2881 88) 120)⟩⟩,⟨⟨(R Z322 u39 39),(R (R Z4442 u42 42) u106 106),(R Z322 u39 39),(R Z322 u39 39)⟩,⟨(R u88 Z1248 88),Z5116,(R u88 Z1248 88),(R u88 Z1248 88)⟩,⟨Z2232,(R Z5805 u102 102),Z2232,Z2232⟩,⟨Z3306,(R (R Z7407 u16 16) u80 80),Z3306,Z3306⟩⟩,⟨⟨Z531,Z4752,Z531,Z531⟩,⟨(R u28 Z1427 28),(R (R Z5261 u42 42) u106 106),(R u28 Z1427 28),(R u28 Z1427 28)⟩,⟨(R u63 (R u45 Z2398 45) 63),(R (R Z6330 u16 16) u80 80),(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,⟨Z3589,Z7536,Z3589,Z3589⟩⟩,⟨⟨(R Z747 u16 16),Z4863,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1590 93),Z5419,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2586 49),(R (R Z6733 u16 16) u80 80),(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3825⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30513 ok30513)
