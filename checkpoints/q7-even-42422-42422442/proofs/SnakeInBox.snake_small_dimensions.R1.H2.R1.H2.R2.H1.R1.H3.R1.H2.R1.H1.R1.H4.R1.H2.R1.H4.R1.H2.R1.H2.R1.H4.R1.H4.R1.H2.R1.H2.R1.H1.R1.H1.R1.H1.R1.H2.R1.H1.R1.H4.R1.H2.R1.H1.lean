import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1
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
private def s35923 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359035) (lf 118757322850326) (lf 57349)) (node (lf 8412526040113556504708) (lf 138551552360572) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 5839069255) (lf 9298023798844391161900) (lf 5839069255) (lf 5839069255)) (node (lf 7852597349) (lf 13288128539) (lf 7852597349) (lf 7852597349))) (node (node (lf 11208417415) (lf 3482023) (lf 17181638744) (lf 11208417415)) (node (lf 3154436111) (lf 954873081829687368) (lf 3154436111) (lf 3154436111)) (node (lf 1062970471896088716) (lf 123157382692916) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 1941613) (lf 1130512370469748792) (lf 1941613) (lf 1941613))) (node (node (lf 783713206245908618) (lf 963856087936163868) (lf 1071964470836330564) (lf 783713206245908618)) (node (lf 1499191) (lf 117658213859356) (lf 1499191) (lf 1499191)) (node (lf 65426781003799) (lf 15033417824) (lf 65426781003799) (lf 65426781003799)) (node (lf 68727329169461) (lf 1099009161364930670) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 12416376969) (lf 13087653934) (lf 12416376969) (lf 12416376969)) (node (lf 8389107765) (lf 94566456066088) (lf 8389107765) (lf 8389107765)) (node (lf 15101305045) (lf 10403037198) (lf 15101305045) (lf 15101305045)) (node (lf 3260675) (lf 1107960283043332104) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1204363) (lf 3162439) (lf 107763145932836) (lf 1204363)) (node (lf 2751782949) (lf 1008893187614048286) (lf 2751782949) (lf 2751782949)) (node (lf 48933703852103) (lf 131952938975276) (lf 48933703852103) (lf 48933703852103)) (node (lf 15906676901) (lf 16509747227) (lf 15906676901) (lf 15906676901))) (node (node (lf 13490069641) (lf 3539325) (lf 8707610890496253411364) (lf 13490069641)) (node (lf 3154485289) (lf 138548129808508) (lf 3154485289) (lf 3154485289)) (node (lf 7583965257) (lf 1008906380545622070) (lf 7583965257) (lf 7583965257)) (node (lf 139104396091565) (lf 1044942876092203076) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 14161207443) (lf 900806791725080606) (lf 140750776565830) (lf 14161207443)) (node (lf 101717107859607) (lf 1080950779504033822) (lf 101717107859607) (lf 101717107859607)) (node (lf 9076798002144061571222) (lf 1130493675550572552) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 69826975260759) (lf 8707538817509052563464) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 221195) (lf 12214362166) (lf 221195) (lf 221195)) (node (lf 4362592311) (lf 12214255656) (lf 4362592311) (lf 4362592311)) (node (lf 8523604055) (lf 1130531059349127182) (lf 8523604055) (lf 8523604055)) (node (lf 3178765) (lf 738667310071709708) (lf 3178765) (lf 3178765)))) (node (node (node (lf 4630814725) (lf 3178841) (lf 118759604551736) (lf 4630814725)) (node (lf 3825541129) (lf 783720902826508332) (lf 3825541129) (lf 3825541129)) (node (lf 99135164195684672269221896) (lf 105564793733166) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16577798375) (lf 972867687720615972) (lf 16577798375) (lf 16577798375))) (node (node (lf 1206988890263601156) (lf 107213927612460) (lf 1153055656032239652) (lf 1206988890263601156)) (node (lf 16308936883) (lf 1134992876326158364) (lf 16308936883) (lf 16308936883)) (node (lf 64327403610195) (lf 123158187999296) (lf 64327403610195) (lf 64327403610195)) (node (lf 1080995317913796782) (lf 1130534361642156102) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 12147990677) (lf 86869874860062) (lf 140753058463824) (lf 12147990677)) (node (lf 1405158271937314856) (lf 7379517371482252951582) (lf 1405158271937314856) (lf 1405158271937314856)) (node (lf 14564384969) (lf 1130534357481406472) (lf 14564384969) (lf 14564384969)) (node (lf 1007723) (lf 9002749773083725561864) (lf 1007723) (lf 1007723))) (node (node (lf 10551960982613777399830) (lf 13422362659) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 864796144030826654) (lf 14362001448) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 141302345490649) (lf 137998642053140) (lf 141302345490649) (lf 141302345490649)) (node (lf 3522845) (lf 8781397854696597929998) (lf 3522845) (lf 3522845)))) (node (node (node (lf 2617319431) (lf 3195235) (lf 130855172161606) (lf 2617319431)) (node (lf 7315234853) (lf 819754097892048948) (lf 7315234853) (lf 7315234853)) (node (lf 1663051) (lf 131953073193006) (lf 1663051) (lf 1663051)) (node (lf 108807456308923179341512744) (lf 1130512369261789222) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 11611119757) (lf 1597584) (lf 891813886658396216) (lf 11611119757)) (node (lf 134702591025331) (lf 8855247889082935050268) (lf 134702591025331) (lf 134702591025331)) (node (lf 119311307415701) (lf 8855401042256591503444) (lf 119311307415701) (lf 119311307415701)) (node (lf 132507192107241) (lf 138005219033168) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 12282159251) (lf 10939777064) (lf 1153056760107286632) (lf 12282159251)) (node (lf 1564827) (lf 123155906297886) (lf 1564827) (lf 1564827)) (node (lf 1827019) (lf 882790748511567884) (lf 1827019) (lf 1827019)) (node (lf 14093884496544902398014) (lf 7969876220142187741192) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 1368227) (lf 1135024762163740739) (lf 1368227) (lf 1368227)) (node (lf 1630403) (lf 7084360466799689891884) (lf 1630403) (lf 1630403)) (node (lf 1925349) (lf 137998776270870) (lf 1925349) (lf 1925349)) (node (lf 3309863) (lf 9932767252) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 548871) (lf 3350935) (lf 17181098006) (lf 548871)) (node (lf 88859811084653856798556166) (lf 819740903752515612) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 127008023060679) (lf 8855337969871575646252) (lf 127008023060679) (lf 127008023060679)) (node (lf 7315693637) (lf 1269840) (lf 7315693637) (lf 7315693637))) (node (node (lf 1122313) (lf 3252619) (lf 135255500439656) (lf 1122313)) (node (lf 91277957943849737030778894) (lf 1135017066924834888) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 5436432399) (lf 7822284278442500816950) (lf 5436432399) (lf 5436432399)) (node (lf 13429734148749317144620) (lf 1130531062167699512) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 79724123619464) (lf 10469531676) (lf 8560262135479863541828) (lf 79724123619464)) (node (lf 34638441930791) (lf 131951865233436) (lf 34638441930791) (lf 34638441930791)) (node (lf 103366625961301253300994070) (lf 137997836312584) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 139104664576181) (lf 1130538762373087342) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 14563844233) (lf 1080962877555081268) (lf 14563844233) (lf 14563844233)) (node (lf 12953559221) (lf 963865983540641832) (lf 12953559221) (lf 12953559221)) (node (lf 1810645) (lf 747682759824424974) (lf 1810645) (lf 1810645)) (node (lf 3416479) (lf 8781623031379431981064) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1597587) (lf 3359055) (lf 127554355527716) (lf 1597587)) (node (lf 3825541159) (lf 86871083302942) (lf 3825541159) (lf 3825541159)) (node (lf 48933166964745) (lf 7084369475098456277038) (lf 48933166964745) (lf 48933166964745)) (node (lf 1892455) (lf 2097179) (lf 1892455) (lf 1892455))) (node (node (lf 2885787659) (lf 3441023) (lf 7305739405685070168100) (lf 2885787659)) (node (lf 7583686697) (lf 7822131141761518780444) (lf 7583686697) (lf 7583686697)) (node (lf 5839167571) (lf 109964048269376) (lf 5839167571) (lf 5839167571)) (node (lf 9298240007368016167084) (lf 1130534361507938372) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 46731190509587) (lf 1008895937332641822) (lf 8781695123058330501190) (lf 46731190509587)) (node (lf 7010591510958326464662) (lf 7084324430306089467934) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1777753) (lf 1130504670667014152) (lf 1777753) (lf 1777753)) (node (lf 13798700558169410289718) (lf 107761266884616) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 1269899) (lf 100066497904694) (lf 1269899) (lf 1269899)) (node (lf 4228309039) (lf 12885426216) (lf 4228309039) (lf 4228309039)) (node (lf 8523603999) (lf 1107970730014720014) (lf 8523603999) (lf 8523603999)) (node (lf 3490067) (lf 90169483231246) (lf 3490067) (lf 3490067)))) (node (node (node (lf 11074084997) (lf 3359067) (lf 108864805060676) (lf 11074084997)) (node (lf 1400875) (lf 954857688666898476) (lf 1400875) (lf 1400875)) (node (lf 128107668906183) (lf 8855337970971087274030) (lf 128107668906183) (lf 128107668906183)) (node (lf 16040911047) (lf 1062939680268189732) (lf 16040911047) (lf 16040911047))) (node (node (lf 95118293049483) (lf 100065222352950) (lf 8560181054193896308774) (lf 95118293049483)) (node (lf 8929043885775664726162) (lf 7895981168451274506268) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 64327403610133) (lf 12885934144) (lf 64327403610133) (lf 64327403610133)) (node (lf 131407344877742) (lf 140754334302278) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 14295670933) (lf 107214061027368) (lf 140753461166160) (lf 14295670933)) (node (lf 12953526453) (lf 8855301933377975222302) (lf 12953526453) (lf 12953526453)) (node (lf 15101272265) (lf 1130538755527983112) (lf 15101272265) (lf 15101272265)) (node (lf 2072701) (lf 7969741112153366380552) (lf 2072701) (lf 2072701))) (node (node (lf 122606218043535) (lf 1135017070347386952) (lf 122606218043535) (lf 122606218043535)) (node (lf 141300197728441) (lf 16107044904) (lf 141300197728441) (lf 141300197728441)) (node (lf 1153045214564942040) (lf 1071941933398343700) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3490079) (lf 8560181040999756775438) (lf 3490079) (lf 3490079)))) (node (node (node (lf 4764852231) (lf 3539301) (lf 14496235600) (lf 4764852231)) (node (lf 103915460010125) (lf 1135006071808557108) (lf 103915460010125) (lf 103915460010125)) (node (lf 1663115) (lf 11677974574) (lf 1663115) (lf 1663115)) (node (lf 132506789404873) (lf 1044926383417786406) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 3154370575) (lf 10939924606) (lf 1098979471933440056) (lf 3154370575)) (node (lf 134702859493557) (lf 100066027552796) (lf 134702859493557) (lf 134702859493557)) (node (lf 9003002018649834406084) (lf 1080980467258097748) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 132507124990184) (lf 1071975468972752984) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 14429708439) (lf 11544059948) (lf 14429708439) (lf 14429708439)) (node (lf 2056371) (lf 1080950780444147742) (lf 2056371) (lf 2056371)) (node (lf 2056403) (lf 137998105182220) (lf 2056403) (lf 2056403)) (node (lf 141304224686273) (lf 9076680864566774104072) (lf 141304224686273) (lf 141304224686273))) (node (node (lf 29140078370853) (lf 16107044931) (lf 29140078370853) (lf 29140078370853)) (node (lf 11953940565910847266882) (lf 810742499382820908) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 1925351) (lf 11006148635) (lf 1925351) (lf 1925351)) (node (lf 3211569) (lf 135249863294996) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 1138821) (lf 3522881) (lf 8560181045397803286550) (lf 1138821)) (node (lf 127005875364007) (lf 10470162460) (lf 127005875364007) (lf 127005875364007)) (node (lf 1035937878814244998) (lf 8855392013067104190508) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 6778560549) (lf 14496522328) (lf 6778560549) (lf 6778560549))) (node (node (lf 9740205152082650513412) (lf 3449251) (lf 17181818990) (lf 9740205152082650513412)) (node (lf 131404458746023) (lf 116557897252948) (lf 131404458746023) (lf 131404458746023)) (node (lf 7449698375) (lf 8855337975369133785142) (lf 7449698375) (lf 7449698375)) (node (lf 16175177963) (lf 1130537659237564472) (lf 16175177963) (lf 16175177963))) (node (node (lf 9731948680) (lf 89620667678748) (lf 1153052359644790852) (lf 9731948680)) (node (lf 65424633258007) (lf 10470015004) (lf 65424633258007) (lf 65424633258007)) (node (lf 119311441748119) (lf 1130481580922486792) (lf 119311441748119) (lf 119311441748119)) (node (lf 134705544077493) (lf 6051171642093026263048) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 118757323341960) (lf 1135006073083625524) (lf 118757323341960) (lf 118757323341960)) (node (lf 12685058221) (lf 819754091852234792) (lf 12685058221) (lf 12685058221)) (node (lf 1810589) (lf 1130511268139532302) (lf 1810589) (lf 1810589)) (node (lf 3514795) (lf 9076842994153359736840) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1409359877) (lf 3375445) (lf 101166210285606) (lf 1409359877)) (node (lf 57728185999399) (lf 100065222246440) (lf 57728185999399) (lf 57728185999399)) (node (lf 44535120437257) (lf 8264961095818015064110) (lf 44535120437257) (lf 44535120437257)) (node (lf 7047274535) (lf 1130494776941264932) (lf 7047274535) (lf 7047274535))) (node (node (lf 11476770955) (lf 1335363) (lf 7969885242734605287460) (lf 11476770955)) (node (lf 7583834157) (lf 711654511487467548) (lf 7583834157) (lf 7583834157)) (node (lf 16309199059) (lf 116561118134336) (lf 16309199059) (lf 16309199059)) (node (lf 7584210991) (lf 108862053679174) (lf 7584210991) (lf 7584210991))) (node (node (lf 10182981046450943836164) (lf 10603487262) (lf 9076897071433748742214) (lf 10182981046450943836164)) (node (lf 9076653869361651826838) (lf 774706005782396958) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 53332287332425) (lf 1130512367248523272) (lf 53332287332425) (lf 53332287332425)) (node (lf 135805928259766) (lf 127552476479496) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 85837127663780156267462668) (lf 963875879145439267) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 8523341871) (lf 13422362664) (lf 8523341871) (lf 8523341871)) (node (lf 1843297) (lf 738675560972320788) (lf 1843297) (lf 1843297)) (node (lf 3162391) (lf 9530114062) (lf 3162391) (lf 3162391)))) (node (node (node (lf 13221601413) (lf 3490139) (lf 129755526299716) (lf 13221601413)) (node (lf 15772000427) (lf 864786795630952494) (lf 15772000427) (lf 15772000427)) (node (lf 119310502109321) (lf 116559910174766) (lf 119310502109321) (lf 119310502109321)) (node (lf 15503777959) (lf 1130537657895387172) (lf 15503777959) (lf 15503777959))) (node (node (lf 95117487743109) (lf 109964250185800) (lf 1153049059096592422) (lf 95117487743109)) (node (lf 64325255864357) (lf 7379481341585722294300) (lf 64325255864357) (lf 64325255864357)) (node (lf 102762974726248130400632852) (lf 116561655005256) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 7584211053) (lf 138004279394384) (lf 7584211053) (lf 7584211053))) (node (node (lf 30238650327059) (lf 109964249595944) (lf 9076843038133824847960) (lf 30238650327059)) (node (lf 94905178124558540946620442) (lf 8855337962174994251806) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 761931) (lf 1130484879725854732) (lf 761931) (lf 761931)) (node (lf 114852565098911132447113276) (lf 1153012773199069192) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 999903581552459918) (lf 14228414548) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 140750441922748) (lf 1032232) (lf 140750441922748) (lf 140750441922748)) (node (lf 843877) (lf 10403102742) (lf 843877) (lf 843877)) (node (lf 3227941) (lf 8560262105793049591822) (lf 3227941) (lf 3227941)))) (node (node (node (lf 79187223900077411688054791) (lf 3260777) (lf 16375513168) (lf 79187223900077411688054791)) (node (lf 1062952877763674276) (lf 1008906381753581622) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 15906611397) (lf 9298023803242437673012) (lf 15906611397) (lf 15906611397)) (node (lf 128108541542600) (lf 1130534359494672422) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 87420906365063) (lf 878288799225069596) (lf 7969885260326791331908) (lf 87420906365063)) (node (lf 134702859460773) (lf 105563585773596) (lf 134702859460773) (lf 134702859460773)) (node (lf 9003002017000365523092) (lf 123159664394326) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 7986913395) (lf 140754334449752) (lf 7986913395) (lf 7986913395))) (node (node (lf 100615985488019) (lf 819750800632234030) (lf 100615985488019) (lf 100615985488019)) (node (lf 9224227824150015983770) (lf 810742494416699432) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 9224371956932425629850) (lf 1130531059214909452) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 141304157569216) (lf 8560181037701221892104) (lf 141304157569216) (lf 141304157569216))) (node (node (lf 88255274378863047984037892) (lf 16912769148) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 14295834821) (lf 100067101294636) (lf 14295834821) (lf 14295834821)) (node (lf 1990891) (lf 11141341222) (lf 1990891) (lf 1990891)) (node (lf 3277107) (lf 9076689878363098628116) (lf 3277107) (lf 3277107))))) (node (node (node (node (lf 1138823) (lf 3227973) (lf 9076843001849941131286) (lf 1138823)) (node (lf 1035927981531652258) (lf 774706006990356510) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 44535120453701) (lf 117659287601196) (lf 44535120453701) (lf 44535120453701)) (node (lf 15638241477) (lf 15838961772) (lf 15638241477) (lf 15638241477))) (node (node (lf 110510650499207) (lf 3391869) (lf 6789149506826970382372) (lf 110510650499207)) (node (lf 1071952929991475342) (lf 123154967019616) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 12322848423588385046542) (lf 9298113876334496874550) (lf 12322848423588385046542) (lf 12322848423588385046542)) (node (lf 139104396091621) (lf 107762542051396) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 3422740499) (lf 810734798842003486) (lf 1062958370958999622) (lf 3422740499)) (node (lf 101717107957927) (lf 810734797835272222) (lf 101717107957927) (lf 101717107957927)) (node (lf 122609976533143) (lf 1130485978969063432) (lf 122609976533143) (lf 122609976533143)) (node (lf 1103514964915290292) (lf 81372987424776) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 118759605043336) (lf 900819985864613942) (lf 118759605043336) (lf 118759605043336)) (node (lf 16980091053) (lf 98964502642728) (lf 16980091053) (lf 16980091053)) (node (lf 794719) (lf 137998239399950) (lf 794719) (lf 794719)) (node (lf 3211529) (lf 1153052355618258952) (lf 3211529) (lf 3211529)))) (node (node (node (lf 2483134469) (lf 3408215) (lf 130853024677926) (lf 2483134469)) (node (lf 7046766629) (lf 131951059927080) (lf 7046766629) (lf 7046766629)) (node (lf 57730333810761) (lf 7822284274044454305838) (lf 57730333810761) (lf 57730333810761)) (node (lf 7986798663) (lf 1130511269615927332) (lf 7986798663) (lf 7986798663))) (node (node (lf 1155085) (lf 86871082819614) (lf 8707908128071660404772) (lf 1155085)) (node (lf 3691421747) (lf 900805692213231644) (lf 3691421747) (lf 3691421747)) (node (lf 16309182611) (lf 117660629778496) (lf 16309182611) (lf 16309182611)) (node (lf 8523735087) (lf 1044943975603830854) (lf 8523735087) (lf 8523735087))) (node (node (lf 14295408787) (lf 1134996726899245086) (lf 140751984590928) (lf 14295408787)) (node (lf 31339772813353) (lf 7379508364282998194206) (lf 31339772813353) (lf 31339772813353)) (node (lf 119311441764553) (lf 1044920334828765192) (lf 119311441764553) (lf 119311441764553)) (node (lf 1112522164304265398) (lf 6789140484234552836104) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 990895282651873420) (lf 13087801408) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 12953575583) (lf 14227767336) (lf 12953575583) (lf 12953575583)) (node (lf 1585320401457348696) (lf 1130504671472320532) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3375389) (lf 135249460641806) (lf 3375389) (lf 3375389)))) (node (node (node (lf 7231862348606289805445) (lf 3408225) (lf 13288210502) (lf 7231862348606289805445)) (node (lf 3020251149) (lf 1008901983707070510) (lf 3020251149) (lf 3020251149)) (node (lf 972888033719779464) (lf 963865986225324078) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 57731139051561) (lf 1130504672680280102) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 11611021453) (lf 131951059927107) (lf 882806687403638840) (lf 11611021453)) (node (lf 93091568025198314593337380) (lf 8855220867485170778140) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 134704738771155) (lf 131954818023496) (lf 134704738771155) (lf 134704738771155)) (node (lf 62129722695761) (lf 138004682096720) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 10256777044239291965458) (lf 1335336) (lf 8781713156148537688168) (lf 10256777044239291965458)) (node (lf 1548443) (lf 116558836432926) (lf 1548443) (lf 1548443)) (node (lf 1810635) (lf 1130493675819008012) (lf 1810635) (lf 1810635)) (node (lf 9445872513900345000124) (lf 8560117987306438590472) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 319523) (lf 1135023667417153620) (lf 319523) (lf 319523)) (node (lf 581699) (lf 7895990184446622285868) (lf 581699) (lf 581699)) (node (lf 843843) (lf 1130504671606538262) (lf 843843) (lf 843843)) (node (lf 3162407) (lf 8559964871516177481748) (lf 3162407) (lf 3162407)))) (node (node (node (lf 13355786375) (lf 3195245) (lf 129756868477016) (lf 13355786375)) (node (lf 1062952877763625100) (lf 100065222836278) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 129757137682628) (lf 9298059832039456702516) (lf 129757137682628) (lf 129757137682628)) (node (lf 109412288176133265261412394) (lf 1130538757541249062) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 96217938911367) (lf 900805692213452828) (lf 1153030369411907652) (lf 96217938911367)) (node (lf 9002857885867424759956) (lf 116558702215196) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 48934106587159) (lf 14362329174) (lf 48934106587159) (lf 48934106587159)) (node (lf 16309182643) (lf 1108013062084804712) (lf 16309182643) (lf 16309182643))) (node (node (lf 118209782210711) (lf 1080959579020197934) (lf 118209782210711) (lf 118209782210711)) (node (lf 4362575901) (lf 963864884028997672) (lf 4362575901) (lf 4362575901)) (node (lf 6510321693) (lf 1107970729880502284) (lf 6510321693) (lf 6510321693)) (node (lf 1157563658807279808) (lf 972852292208951304) (lf 1157563658807279808) (lf 1157563658807279808))) (node (node (lf 810742502000967812) (lf 1032259) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 14295801989) (lf 7896071249239915102252) (lf 14295801989) (lf 14295801989)) (node (lf 1990819) (lf 13153894427) (lf 1990819) (lf 1990819)) (node (lf 3424567) (lf 9076843000750429503508) (lf 3424567) (lf 3424567)))))) (node (node (node (node (node (lf 286725) (lf 3391803) (lf 127553416003606) (lf 286725)) (node (lf 1368103) (lf 85771570970652) (lf 1368103) (lf 1368103)) (node (lf 6912925767) (lf 864785694911365164) (lf 6912925767) (lf 6912925767)) (node (lf 7047258181) (lf 13288824902) (lf 7047258181) (lf 7047258181))) (node (node (lf 13355901063) (lf 3195253) (lf 129757942218856) (lf 13355901063)) (node (lf 7449468967) (lf 963880281084444744) (lf 7449468967) (lf 7449468967)) (node (lf 129757137633420) (lf 131953475846196) (lf 129757137633420) (lf 129757137633420)) (node (lf 68727060930605) (lf 138001057972280) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 783713206245908614) (lf 1080949679992627228) (lf 1098986069003206724) (lf 783713206245908614)) (node (lf 31339772796967) (lf 9298122869240100470812) (lf 31339772796967) (lf 31339772796967)) (node (lf 65427317907527) (lf 138554572243056) (lf 65427317907527) (lf 65427317907527)) (node (lf 13724936101522781798452) (lf 1130537662861443182) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 14563860617) (lf 1135014320159031342) (lf 14563860617) (lf 14563860617)) (node (lf 4094009373) (lf 810743593928343592) (lf 4094009373) (lf 4094009373)) (node (lf 1843421) (lf 16845488142) (lf 1843421) (lf 1843421)) (node (lf 3293443) (lf 140746615816200) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1335435) (lf 3211591) (lf 108862657576996) (lf 1335435)) (node (lf 31338833174565) (lf 1080950781652107294) (lf 31338833174565) (lf 31338833174565)) (node (lf 57729796874311) (lf 138550008840236) (lf 57729796874311) (lf 57729796874311)) (node (lf 16443547845) (lf 16510050422) (lf 16443547845) (lf 16443547845))) (node (node (lf 900799099506311300) (lf 3359103) (lf 8781397866791225835556) (lf 900799099506311300)) (node (lf 4362461229) (lf 6715326497336932417564) (lf 4362461229) (lf 4362461229)) (node (lf 7584096337) (lf 131953610063926) (lf 7584096337) (lf 7584096337)) (node (lf 16175177901) (lf 1130531062973005892) (lf 16175177901) (lf 16175177901))) (node (node (lf 7748434236364146507923) (lf 900827138461597726) (lf 8560262136579375169606) (lf 7748434236364146507923)) (node (lf 135802102669479) (lf 10603528222) (lf 135802102669479) (lf 135802102669479)) (node (lf 9076770979996205891734) (lf 747682759421771784) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 69826975162455) (lf 90169080578056) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 1286299) (lf 13087719478) (lf 1286299) (lf 1286299)) (node (lf 4362592303) (lf 954868679756480552) (lf 4362592303) (lf 4362592303)) (node (lf 6376054815) (lf 1130533258372415502) (lf 6376054815) (lf 6376054815)) (node (lf 3195149) (lf 9002749775282748817420) (lf 3195149) (lf 3195149)))) (node (node (node (lf 78582687194285503361908741) (lf 3211609) (lf 127555697705016) (lf 78582687194285503361908741)) (node (lf 7046897705) (lf 810742500590780460) (lf 7046897705) (lf 7046897705)) (node (lf 119310502125765) (lf 864786794422992942) (lf 119310502125765) (lf 119310502125765)) (node (lf 15638257863) (lf 1130522264732368932) (lf 15638257863) (lf 15638257863))) (node (node (lf 86321394720907) (lf 95668451541038) (lf 7231952430489609371686) (lf 86321394720907)) (node (lf 12282388627) (lf 85770363011100) (lf 12282388627) (lf 12282388627)) (node (lf 64327135158293) (lf 131954281152576) (lf 64327135158293) (lf 64327135158293)) (node (lf 1080995317913796782) (lf 1130537660177088582) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 14295474325) (lf 94568939094056) (lf 1071986461069115472) (lf 14295474325)) (node (lf 106115288719541) (lf 100066161770526) (lf 106115288719541) (lf 106115288719541)) (node (lf 123709622493385) (lf 1098963530357309448) (lf 123709622493385) (lf 123709622493385)) (node (lf 2072827) (lf 6789149491433807593480) (lf 2072827) (lf 2072827))) (node (node (lf 10551960982613777399822) (lf 13422362691) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1581121) (lf 117656200593448) (lf 1581121) (lf 1581121)) (node (lf 141302345474265) (lf 1130522263658627092) (lf 141302345474265) (lf 141302345474265)) (node (lf 3359007) (lf 8781478919489890746382) (lf 3359007) (lf 3359007)))) (node (node (node (lf 4764803079) (lf 3260771) (lf 134153707094086) (lf 4764803079)) (node (lf 7315234829) (lf 864790094165835828) (lf 7315234829) (lf 7315234829)) (node (lf 876619) (lf 9298239972726016966702) (lf 876619) (lf 876619)) (node (lf 13282128667113555558440) (lf 91269867634726) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 6346382602072256233604) (lf 138549405024380) (lf 8560181064089500958776) (lf 6346382602072256233604)) (node (lf 134702322573477) (lf 98966515908636) (lf 134702322573477) (lf 134702322573477)) (node (lf 134704738771093) (lf 117661971955796) (lf 134704738771093) (lf 134704738771093)) (node (lf 141303419363565) (lf 1044953871208480856) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 14429642899) (lf 783720904101576748) (lf 1153052362329145452) (lf 14429642899)) (node (lf 2056383) (lf 1008893186406088734) (lf 2056383) (lf 2056383)) (node (lf 2056415) (lf 891797947766325260) (lf 2056415) (lf 2056415)) (node (lf 14093884496544365527102) (lf 8560172030501967134728) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 1400995) (lf 15033172035) (lf 1400995) (lf 1400995)) (node (lf 1663171) (lf 8855247897879028072492) (lf 1663171) (lf 1663171)) (node (lf 1990885) (lf 1044920335768289302) (lf 1990885) (lf 1990885)) (node (lf 3326247) (lf 118757188632596) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 548883) (lf 3375425) (lf 8560117995003019984918) (lf 548883)) (node (lf 88859811120682653817520134) (lf 864776900026302492) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 118210990497927) (lf 109962706092076) (lf 118210990497927) (lf 118210990497927)) (node (lf 7315693605) (lf 2056272) (lf 7315693605) (lf 7315693605))) (node (node (lf 1188972292462395396) (lf 3277175) (lf 17181769832) (lf 1188972292462395396)) (node (lf 96218744414351) (lf 1080980468466057300) (lf 96218744414351) (lf 96218744414351)) (node (lf 7449747527) (lf 8855301946572114755638) (lf 7449747527) (lf 7449747527)) (node (lf 13429788193594314407980) (lf 1130533261190987832) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 79724123619464) (lf 13087506460) (lf 1153040265016705092) (lf 79724123619464)) (node (lf 31339772698647) (lf 9298239962830412316700) (lf 31339772698647) (lf 31339772698647)) (node (lf 103367511432038939215151126) (lf 698134917183275016) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 139104664461525) (lf 1108019656671526939) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 14564139157) (lf 12080930868) (lf 14564139157) (lf 14564139157)) (node (lf 12953559213) (lf 1008901980485435432) (lf 12953559213) (lf 12953559213)) (node (lf 16980353237) (lf 1130494775464869902) (lf 16980353237) (lf 16980353237)) (node (lf 3424517) (lf 1153040260990173192) (lf 3424517) (lf 3424517)))) (node (node (node (lf 7158066364012550996100) (lf 3408207) (lf 129753378816036) (lf 7158066364012550996100)) (node (lf 2751782921) (lf 94567664025640) (lf 2751782921) (lf 2751782921)) (node (lf 57729259986953) (lf 7379517380278345973806) (lf 57729259986953) (lf 57729259986953)) (node (lf 7449944167) (lf 2097307) (lf 7449944167) (lf 7449944167))) (node (node (lf 5033287691) (lf 3473791) (lf 8560118002699601379364) (lf 5033287691)) (node (lf 7583834159) (lf 7895918118056491204636) (lf 7583834159) (lf 7583834159)) (node (lf 7718215763) (lf 900825487046672448) (lf 7718215763) (lf 7718215763)) (node (lf 1957999) (lf 1098986071620747332) (lf 1957999) (lf 1957999))) (node (node (lf 29139004465157) (lf 1008893184392585246) (lf 9076843028238220197958) (lf 29139004465157)) (node (lf 9076653869361651925158) (lf 7379472335485979164702) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 53332287348821) (lf 882790748243132424) (lf 53332287348821) (lf 53332287348821)) (node (lf 135805995245751) (lf 108860778528776) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 1286173) (lf 100064014393398) (lf 1286173) (lf 1286173)) (node (lf 4228309023) (lf 105561572507688) (lf 4228309023) (lf 4228309023)) (node (lf 15101321431) (lf 1130538755930636302) (lf 15101321431) (lf 15101321431)) (node (lf 3178773) (lf 91268994875406) (lf 3178773) (lf 3178773)))) (node (node (node (lf 13221568645) (lf 3391835) (lf 13153992772) (lf 13221568645)) (node (lf 3154485291) (lf 1080958478233501740) (lf 3154485291) (lf 3154485291)) (node (lf 119310502125705) (lf 109962840309806) (lf 119310502125705) (lf 119310502125705)) (node (lf 16040911015) (lf 1130533259848810532) (lf 16040911015) (lf 16040911015))) (node (node (lf 10537246859) (lf 105562780491840) (lf 1044926379995037734) (lf 10537246859)) (node (lf 1482805) (lf 94568469331996) (lf 1482805) (lf 1482805)) (node (lf 64327135043605) (lf 1135012667670364224) (lf 64327135043605) (lf 64327135043605)) (node (lf 1974385) (lf 118757658394704) (lf 1974385) (lf 1974385))) (node (node (lf 99516339626117) (lf 98959536488483) (lf 1108019656671526992) (lf 99516339626117)) (node (lf 105565532897460) (lf 105563719991326) (lf 105565532897460) (lf 105565532897460)) (node (lf 1008925627905638600) (lf 140747891343368) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 14020088513050675347516) (lf 8560036922513145774088) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 855771350710796430) (lf 109964250038344) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 106115624304824) (lf 1135039055815114792) (lf 106115624304824) (lf 106115624304824)) (node (lf 140752589668572) (lf 1130534358286712852) (lf 140752589668572) (lf 140752589668572)) (node (lf 3522847) (lf 972855590743834638) (lf 3522847) (lf 3522847)))) (node (node (node (lf 2617434119) (lf 3178857) (lf 15570108496) (lf 2617434119)) (node (lf 130304812884133) (lf 98965711208500) (lf 130304812884133) (lf 130304812884133)) (node (lf 15772246155) (lf 1135002772065714222) (lf 15772246155) (lf 15772246155)) (node (lf 1080992019110461640) (lf 1130531060959739942) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 9961448981879698046982) (lf 9664708675) (lf 1153049060304551992) (lf 9961448981879698046982)) (node (lf 101716973625493) (lf 9297978754052024352796) (lf 101716973625493) (lf 101716973625493)) (node (lf 8117540287063797563540) (lf 138552693194836) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 140753663541484) (lf 1130534362850115672) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 12282159239) (lf 11543273516) (lf 12282159239) (lf 12282159239)) (node (lf 1400987) (lf 138549069316126) (lf 1400987) (lf 1400987)) (node (lf 1728667) (lf 972862741059141644) (lf 1728667) (lf 1728667)) (node (lf 141304224555201) (lf 1153029265873731592) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 55528894341157) (lf 16107724912) (lf 55528894341157) (lf 55528894341157)) (node (lf 11953868501719538221060) (lf 7084369473998944649260) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 1990887) (lf 11007123492) (lf 1990887) (lf 1990887)) (node (lf 3244337) (lf 9002758786880050085908) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 1204357) (lf 3547567) (lf 1044917583902015510) (lf 1204357)) (node (lf 127005338427527) (lf 1134992877669023772) (lf 127005338427527) (lf 127005338427527)) (node (lf 8486466154191170060422) (lf 116559775957036) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 107598678076773038304034852) (lf 16846094424) (lf 107598678076773038304034852) (lf 107598678076773038304034852))) (node (node (lf 1188989886728839174) (lf 3187075) (lf 135256305746036) (lf 1188989886728839174)) (node (lf 131403384938639) (lf 1008923973939626070) (lf 131403384938639) (lf 131403384938639)) (node (lf 7449698319) (lf 109963377180726) (lf 7449698319) (lf 7449698319)) (node (lf 132507057873069) (lf 1130538758749208632) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 9731932296) (lf 85770363232284) (lf 1153056757691367492) (lf 9731932296)) (node (lf 65424633159703) (lf 1134992876461064220) (lf 65424633159703) (lf 65424633159703)) (node (lf 135804250415303) (lf 698139315229851656) (lf 135804250415303) (lf 135804250415303)) (node (lf 1135041812513980628) (lf 6124958618387998687240) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 118759605059732) (lf 1135014320561684532) (lf 118759605059732) (lf 118759605059732)) (node (lf 12685058205) (lf 864790088797028392) (lf 12685058205) (lf 12685058205)) (node (lf 16980353181) (lf 891797947900542990) (lf 16980353181) (lf 16980353181)) (node (lf 3547567) (lf 1153049057083326472) (lf 3547567) (lf 3547567)))) (node (node (node (lf 2483101701) (lf 3391829) (lf 107763280150566) (lf 2483101701)) (node (lf 57727112241161) (lf 105562780467240) (lf 57727112241161) (lf 57727112241161)) (node (lf 57730333745221) (lf 100067235512366) (lf 57730333745221) (lf 57730333745221)) (node (lf 7986864231) (lf 828752501791981604) (lf 7986864231) (lf 7986864231))) (node (node (lf 11476787339) (lf 85771571191836) (lf 8560181053094384680996) (lf 11476787339)) (node (lf 7583834153) (lf 774704900767809564) (lf 7583834153) (lf 7583834153)) (node (lf 14295916691) (lf 9298113881832055013440) (lf 14295916691) (lf 14295916691)) (node (lf 8523735147) (lf 138001997496390) (lf 8523735147) (lf 8523735147))) (node (node (lf 10182981059645083369476) (lf 10940039198) (lf 1153056757825585222) (lf 10182981059645083369476)) (node (lf 9076653868811560468630) (lf 7084333437505344225310) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1549287205854937160) (lf 85221278613512) (lf 1549287205854937160) (lf 1549287205854937160)) (node (lf 135805928128694) (lf 129751499767816) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 846763051944411276) (lf 963875879145463872) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 8523341855) (lf 1135017065582231592) (lf 8523341855) (lf 8523341855)) (node (lf 53332690018385) (lf 1130493676355878932) (lf 53332690018385) (lf 53332690018385)) (node (lf 3211543) (lf 118756785979406) (lf 3211543) (lf 3211543)))) (node (node (node (lf 11074183301) (lf 3539291) (lf 134153572876356) (lf 11074183301)) (node (lf 11745452171) (lf 900815592649981998) (lf 11745452171) (lf 11745452171)) (node (lf 128106595131529) (lf 954858786970566702) (lf 128106595131529) (lf 128106595131529)) (node (lf 9076870068535266164902) (lf 1107975678689460260) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 9731940485) (lf 116557896908867) (lf 9076870032243798425638) (lf 9731940485)) (node (lf 64325255864341) (lf 7822203199355556839452) (lf 64325255864341) (lf 64325255864341)) (node (lf 102762974708232082422267924) (lf 117661166649416) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 62129856913489) (lf 138004547862608) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 47830836371463) (lf 123156241842216) (lf 1153049062452035672) (lf 47830836371463)) (node (lf 1564861) (lf 109961766567966) (lf 1564861) (lf 1564861)) (node (lf 104576584825608356753915930) (lf 698140415009931276) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 141304224719085) (lf 7231952413996934955016) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 8191210140077751713934) (lf 14227767363) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 140750441922744) (lf 138546921832488) (lf 140750441922744) (lf 140750441922744)) (node (lf 876645) (lf 16845553686) (lf 876645) (lf 876645)) (node (lf 3260709) (lf 8781695092272004923406) (lf 3260709) (lf 3260709)))) (node (node (node (lf 9597689991) (lf 3309929) (lf 16509747280) (lf 9597689991)) (node (lf 1062944631225090188) (lf 1080963975791640630) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14832672909) (lf 7896107282434980642868) (lf 14832672909) (lf 14832672909)) (node (lf 131957033582792) (lf 1098969578946330662) (lf 131957033582792) (lf 131957033582792))) (node (node (lf 96216999387271) (lf 878296495806578716) (lf 8560181070686570725444) (lf 96216999387271)) (node (lf 134702322458773) (lf 9298023790048298139676) (lf 134702322458773) (lf 134702322458773)) (node (lf 9003002018649834291348) (lf 131955757547606) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 16577896691) (lf 1130533264412213352) (lf 16577896691) (lf 16577896691))) (node (node (lf 118208171532435) (lf 819750794189783086) (lf 118208171532435) (lf 118208171532435)) (node (lf 1548349) (lf 864785690750451752) (lf 1548349) (lf 1548349)) (node (lf 1810525) (lf 1071941932861472780) (lf 1810525) (lf 1810525)) (node (lf 141304157438144) (lf 9002902895471056437256) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 88255274414891845003001860) (lf 16912449603) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 13490495621) (lf 819749698637578284) (lf 13490495621) (lf 13490495621)) (node (lf 1925315) (lf 16845684774) (lf 1925315) (lf 1925315)) (node (lf 3375413) (lf 1098959680724140052) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 1204359) (lf 3260741) (lf 9076870023447705403414) (lf 1204359)) (node (lf 1035923583015338118) (lf 783713206245113886) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 48933166964805) (lf 963864886713696300) (lf 48933166964805) (lf 48933166964805)) (node (lf 15638241445) (lf 16846258284) (lf 15638241445) (lf 15638241445))) (node (node (lf 13490004103) (lf 3416479) (lf 7305658340891777351716) (lf 13490004103)) (node (lf 1071961176664260750) (lf 16107307120) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 12322920488879407054862) (lf 117659958689846) (lf 12322920488879407054862) (lf 12322920488879407054862)) (node (lf 16175177957) (lf 138001863278660) (lf 16175177957) (lf 16175177957))) (node (node (lf 82814444134824463330082835) (lf 819744752982736926) (lf 1071965570347958342) (lf 82814444134824463330082835)) (node (lf 135802102669491) (lf 864777994169024542) (lf 135802102669491) (lf 135802102669491)) (node (lf 135804116066455) (lf 10402988040) (lf 135804116066455) (lf 135804116066455)) (node (lf 9298262528114529304756) (lf 7305586267904576503816) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 237595) (lf 1008906383028650038) (lf 237595) (lf 237595)) (node (lf 16980091037) (lf 900819985864507432) (lf 16980091037) (lf 16980091037)) (node (lf 8523620447) (lf 972862741193359374) (lf 8523620447) (lf 8523620447)) (node (lf 3293449) (lf 90169349013516) (lf 3293449) (lf 3293449)))) (node (node (node (lf 4630618117) (lf 3424599) (lf 135251071254566) (lf 4630618117)) (node (lf 31338833158153) (lf 1179688) (lf 31338833158153) (lf 31338833158153)) (node (lf 48933703852041) (lf 7896071250339426730030) (lf 48933703852041) (lf 48933703852041)) (node (lf 7986798631) (lf 891802896575283236) (lf 7986798631) (lf 7986798631))) (node (node (lf 24740957888523) (lf 107212988088350) (lf 9003056033251550101540) (lf 24740957888523)) (node (lf 92487031301390908245950482) (lf 963856087935942684) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 8929188018558074372242) (lf 9298122889031309770816) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 132507192090799) (lf 1130531063107223622) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 99516339626131) (lf 1134993975838007326) (lf 1062977062656868432) (lf 99516339626131)) (node (lf 35737953558569) (lf 98966650126366) (lf 35737953558569) (lf 35737953558569)) (node (lf 14564384981) (lf 1130531058946473992) (lf 14564384981) (lf 14564384981)) (node (lf 2056315) (lf 7969732104954111623176) (lf 2056315) (lf 2056315))) (node (node (lf 1302559) (lf 963880277192015939) (lf 1302559) (lf 1302559)) (node (lf 12819292335) (lf 1135023662652096552) (lf 12819292335) (lf 12819292335)) (node (lf 1585320401457348688) (lf 882790749048438804) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3391773) (lf 17181032462) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1105927) (lf 3490145) (lf 118760544075846) (lf 1105927)) (node (lf 7315234859) (lf 1080959577745129518) (lf 7315234859) (lf 7315234859)) (node (lf 1044945627757707400) (lf 8855446057362144362542) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 62129453998121) (lf 882796796832153638) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 95118293049477) (lf 131954482741360) (lf 8781532985775163473976) (lf 95118293049477)) (node (lf 93091568025198314593337364) (lf 95667980976156) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 134704470319301) (lf 1080973870188331080) (lf 134704470319301) (lf 134704470319301)) (node (lf 7584194665) (lf 138005084799056) (lf 7584194665) (lf 7584194665))) (node (node (lf 10256777044238822162438) (lf 548904) (lf 1153051262549065832) (lf 10256777044238822162438)) (node (lf 2056381) (lf 117658348077086) (lf 2056381) (lf 2056381)) (node (lf 2056413) (lf 747682759690207244) (lf 2056413) (lf 2056413)) (node (lf 9445872513899808129212) (lf 1153022668803866632) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 352291) (lf 14362632278) (lf 352291) (lf 352291)) (node (lf 614467) (lf 8264925065921484406828) (lf 614467) (lf 614467)) (node (lf 942147) (lf 891797948437413910) (lf 942147) (lf 942147)) (node (lf 3211559) (lf 90169885884436) (lf 3211559) (lf 3211559)))) (node (node (node (lf 10134610055) (lf 3244397) (lf 130856380121176) (lf 10134610055)) (node (lf 1433647) (lf 1080969473349779520) (lf 1433647) (lf 1433647)) (node (lf 120959836651660) (lf 900818889976905780) (lf 120959836651660) (lf 120959836651660)) (node (lf 16040960235) (lf 882806692436803640) (lf 16040960235) (lf 16040960235))) (node (node (lf 6420178585566483398790) (lf 900827138327379996) (lf 972885277557784644) (lf 6420178585566483398790)) (node (lf 9002839869819446395028) (lf 9298113862040845713436) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 65426915254343) (lf 131956428636256) (lf 65426915254343) (lf 65426915254343)) (node (lf 2007157) (lf 1130538761970434152) (lf 2007157) (lf 2007157))) (node (node (lf 7896026205551422750854) (lf 11677319203) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 8389140541) (lf 1008900880973791272) (lf 8389140541) (lf 8389140541)) (node (lf 8389369941) (lf 1130538755796418572) (lf 8389369941) (lf 8389369941)) (node (lf 3162371) (lf 1044909887320621064) (lf 3162371) (lf 3162371))) (node (node (lf 1026919682631049378) (lf 1597566) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 15369543813) (lf 8265006130714777223212) (lf 15369543813) (lf 15369543813)) (node (lf 8929278100447367282850) (lf 13154607172) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3178809) (lf 90170020102166) (lf 3178809) (lf 3178809)))))) (node (node (node (node (node (lf 90119) (lf 3506491) (lf 134150485868566) (lf 90119)) (node (lf 30239724216359) (lf 774704907478728732) (lf 30239724216359) (lf 30239724216359)) (node (lf 5839052807) (lf 7822320301741961707564) (lf 5839052807) (lf 5839052807)) (node (lf 7047258149) (lf 13288562758) (lf 7047258149) (lf 7047258149))) (node (node (lf 13356032135) (lf 3211639) (lf 130857453863016) (lf 13356032135)) (node (lf 7449468943) (lf 1080973871396290632) (lf 7449468943) (lf 7449468943)) (node (lf 5436432455) (lf 138550545711156) (lf 5436432455) (lf 5436432455)) (node (lf 68726792429613) (lf 972878684984377400) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 783713206178758790) (lf 1080971123422527516) (lf 1107993268392165444) (lf 783713206178758790)) (node (lf 31339772796951) (lf 963856090620674076) (lf 31339772796951) (lf 31339772796951)) (node (lf 65426780905495) (lf 16107159664) (lf 65426780905495) (lf 65426780905495)) (node (lf 13724904574675183108148) (lf 1108016358136594459) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 14564139159) (lf 900818886352986164) (lf 14564139159) (lf 14564139159)) (node (lf 8389107757) (lf 819750793317302312) (lf 8389107757) (lf 8389107757)) (node (lf 16980386013) (lf 738675560569667598) (lf 16980386013) (lf 16980386013)) (node (lf 3326211) (lf 8560262102494514708488) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1597579) (lf 3293511) (lf 11006509092) (lf 1597579)) (node (lf 22542605918217) (lf 10604380190) (lf 22542605918217) (lf 22542605918217)) (node (lf 44535120453641) (lf 11543756844) (lf 44535120453641) (lf 44535120453641)) (node (lf 16443547813) (lf 16509788278) (lf 16443547813) (lf 16443547813))) (node (node (lf 1138699) (lf 3383707) (lf 9002758795676143108132) (lf 1138699)) (node (lf 7583686701) (lf 7084261378811794538524) (lf 7583686701) (lf 7583686701)) (node (lf 62128917192777) (lf 138550679928886) (lf 62128917192777) (lf 62128917192777)) (node (lf 16980484325) (lf 1130533261996294212) (lf 16980484325) (lf 16980484325))) (node (node (lf 1220629) (lf 954849988058832926) (lf 8781623065464292442182) (lf 1220629)) (node (lf 135802102669463) (lf 6420241643651337650206) (lf 135802102669463) (lf 135802102669463)) (node (lf 9076798002144061472918) (lf 1130494775062216712) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 69826975031351) (lf 91268592222216) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1302683) (lf 1135007169977540662) (lf 1302683) (lf 1302683)) (node (lf 4362592287) (lf 1008911876090232872) (lf 4362592287) (lf 4362592287)) (node (lf 1040479) (lf 1071941932995690510) (lf 1040479) (lf 1040479)) (node (lf 3244301) (lf 8781316789903305113614) (lf 3244301) (lf 3244301)))) (node (node (node (lf 9463472261) (lf 3277145) (lf 135252279214136) (lf 9463472261)) (node (lf 7046766601) (lf 864785696119324716) (lf 7046766601) (lf 7046766601)) (node (lf 128106595147973) (lf 7822320302841473335342) (lf 128106595147973) (lf 128106595147973)) (node (lf 15638257831) (lf 1044925283906158628) (lf 15638257831) (lf 15638257831))) (node (node (lf 95117487743115) (lf 107214061830190) (lf 8560118003799113007142) (lf 95117487743115)) (node (lf 16308953267) (lf 6715389547731715719196) (lf 16308953267) (lf 16308953267)) (node (lf 64327403610181) (lf 1080969472141819968) (lf 64327403610181) (lf 64327403610181)) (node (lf 131957436268718) (lf 1107994370387132486) (lf 131957436268718) (lf 131957436268718))) (node (node (lf 12147925125) (lf 107213926793256) (lf 140753326932048) (lf 12147925125)) (node (lf 12416639157) (lf 819742002056183838) (lf 12416639157) (lf 12416639157)) (node (lf 15101272277) (lf 1130537656016338952) (lf 15101272277) (lf 15101272277)) (node (lf 2056435) (lf 7231871349203642138632) (lf 2056435) (lf 2056435))) (node (node (lf 86441664369572064459407374) (lf 13423370312) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1441187619047702584) (lf 1080987063388209192) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1153045214564942040) (lf 1130531059751780372) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3408159) (lf 891790796914212878) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1543626759) (lf 3309923) (lf 135253218738246) (lf 1543626759)) (node (lf 95119232770189) (lf 900818891184865332) (lf 95119232770189) (lf 95119232770189)) (node (lf 614411) (lf 1080959576537169966) (lf 614411) (lf 614411)) (node (lf 13282160193960348811304) (lf 137999850012710) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 1171471) (lf 138548129792067) (lf 1153030368606601272) (lf 1171471)) (node (lf 103916265447589) (lf 7084369465202851627036) (lf 103916265447589) (lf 103916265447589)) (node (lf 134705007206597) (lf 123159530176596) (lf 134705007206597) (lf 134705007206597)) (node (lf 141303419363561) (lf 1130531064315183192) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 10671546503) (lf 878307491996762156) (lf 9076897093423981297774) (lf 10671546503)) (node (lf 1466539) (lf 131951999451166) (lf 1466539) (lf 1466539)) (node (lf 1826971) (lf 1130512367516958732) (lf 1826971) (lf 1826971)) (node (lf 115457101795695841518534718) (lf 8707745983091911983112) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 1466531) (lf 15033983072) (lf 1466531) (lf 1466531)) (node (lf 1728707) (lf 98967589650476) (lf 1728707) (lf 1728707)) (node (lf 1876163) (lf 1071941933532561430) (lf 1876163) (lf 1876163)) (node (lf 3457327) (lf 127553281785876) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408193) (lf 8560172038198548529174) (lf 77978150488493595035746308)) (node (lf 88859811120685952352403462) (lf 900805697045331996) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1035945575462789314) (lf 900814491930394668) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 7852564549) (lf 14496235547) (lf 7852564549) (lf 7852564549))) (node (node (lf 1188989884648439812) (lf 3309943) (lf 135255768875116) (lf 1188989884648439812)) (node (lf 131403384971431) (lf 14228258900) (lf 131403384971431) (lf 131403384971431)) (node (lf 5436399631) (lf 105565330604086) (lf 5436399631) (lf 5436399631)) (node (lf 13429788193594314358828) (lf 1071957876786708536) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 79724123619464) (lf 1134992876326379548) (lf 8707908145663846449220) (lf 79724123619464)) (node (lf 65424767508519) (lf 1080949680932519964) (lf 65424767508519) (lf 65424767508519)) (node (lf 103367511432038389123694614) (lf 1130480481410842632) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 139104664461493) (lf 1130538762775740532) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 14564139145) (lf 12080144436) (lf 14564139145) (lf 14564139145)) (node (lf 12953559197) (lf 1080959575597105192) (lf 12953559197) (lf 12953559197)) (node (lf 14832803997) (lf 1130504671069667342) (lf 14832803997) (lf 14832803997)) (node (lf 3449251) (lf 8707908112678497615880) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1089541) (lf 3457359) (lf 135250937036836) (lf 1089541)) (node (lf 7046766631) (lf 95667175669800) (lf 7046766631) (lf 7046766631)) (node (lf 48933703852101) (lf 7822239238048180518958) (lf 48933703852101) (lf 48933703852101)) (node (lf 7986815079) (lf 2097403) (lf 7986815079) (lf 7986815079))) (node (node (lf 80396297311661228071944203) (lf 3506559) (lf 8560172045895129923620) (lf 80396297311661228071944203)) (node (lf 4362444841) (lf 86871887822876) (lf 4362444841) (lf 4362444841)) (node (lf 5704933395) (lf 7896161332227578953792) (lf 5704933395) (lf 5704933395)) (node (lf 8523751535) (lf 1107993270875504708) (lf 8523751535) (lf 8523751535))) (node (node (lf 46731190509573) (lf 1080953531370700830) (lf 1153049061244076102) (lf 46731190509573)) (node (lf 9076653869361651925142) (lf 8855211861385427648542) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 48934106603593) (lf 1130511267736879112) (lf 48934106603593) (lf 48934106603593)) (node (lf 135805189939383) (lf 9127460872) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 10478164998020038606868) (lf 900825483422752832) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 8523341879) (lf 963880277192015912) (lf 8523341879) (lf 8523341879)) (node (lf 15101321375) (lf 10403086356) (lf 15101321375) (lf 15101321375)) (node (lf 3195157) (lf 101164599672846) (lf 3195157) (lf 3195157)))) (node (node (node (lf 10000375941) (lf 3440987) (lf 118760409858116) (lf 10000375941)) (node (lf 11745468587) (lf 11543904300) (lf 11745468587) (lf 11745468587)) (node (lf 128106595147913) (lf 900815591442022446) (lf 128106595147913) (lf 128106595147913)) (node (lf 16577781959) (lf 1071946881670430756) (lf 16577781959) (lf 16577781959))) (node (node (lf 11610988683) (lf 107215269789760) (lf 8707908129171172032550) (lf 11610988683)) (node (lf 31339638579221) (lf 9297933718055750565916) (lf 31339638579221) (lf 31339638579221)) (node (lf 102762974726248130400632900) (lf 7896161336625625464904) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 62129856946281) (lf 138003205521488) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 7822230220957683957892) (lf 98966985670696) (lf 8707908156658962727000) (lf 7822230220957683957892)) (node (lf 516157) (lf 864777998329970718) (lf 516157) (lf 516157)) (node (lf 778333) (lf 698136016963354636) (lf 778333) (lf 778333)) (node (lf 14020088513050675216444) (lf 8707610875103090622472) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 999886538786652302) (lf 963886874261880899) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1153027620231151800) (lf 131949851967528) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 140752589668568) (lf 1130537656821645332) (lf 140752589668568) (lf 140752589668568)) (node (lf 3178789) (lf 1044913185855504398) (lf 3178789) (lf 3178789)))) (node (node (node (lf 4764917767) (lf 3211625) (lf 15838576720) (lf 4764917767)) (node (lf 130303739076749) (lf 864791193677463606) (lf 130303739076749) (lf 130303739076749)) (node (lf 15906463941) (lf 100067638165556) (lf 15906463941) (lf 15906463941)) (node (lf 131957033582820) (lf 1130533259983028262) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 87420906365067) (lf 13087408254) (lf 1153055657374416952) (lf 87420906365067)) (node (lf 134702591025317) (lf 819740902544556060) (lf 134702591025317) (lf 134702591025317)) (node (lf 9003002018649834406036) (lf 14228111444) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 140753663541480) (lf 1130537661385048152) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 14429642887) (lf 13087637548) (lf 14429642887) (lf 14429642887)) (node (lf 2056363) (lf 10604232734) (lf 2056363) (lf 2056363)) (node (lf 2056395) (lf 1130522263121756172) (lf 2056395) (lf 2056395)) (node (lf 141303419248833) (lf 891787498379329544) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 88253503491431971867082756) (lf 1135039060579942512) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 11953940559313576148996) (lf 7822239236948668891180) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1892547) (lf 11006861348) (lf 1892547) (lf 1892547)) (node (lf 3309873) (lf 828743700665794580) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 1335429) (lf 3178821) (lf 8560262110191096102934) (lf 1335429)) (node (lf 127005875298439) (lf 85771571675164) (lf 127005875298439) (lf 127005875298439)) (node (lf 1035945575395639430) (lf 954857687458938924) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15906709733) (lf 15570526312) (lf 15906709733) (lf 15906709733))) (node (node (lf 1188989886728839172) (lf 3219847) (lf 17181868148) (lf 1188989886728839172)) (node (lf 855780147877691534) (lf 14362476630) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 7449665551) (lf 7896161326730020814902) (lf 7449665551) (lf 7449665551)) (node (lf 16980484331) (lf 891820488761327684) (lf 16980484331) (lf 16980484331))) (node (node (lf 1543675923) (lf 107212853723164) (lf 972886377069412422) (lf 1543675923)) (node (lf 93696104730989123407855654) (lf 774706000279437342) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 119311441649815) (lf 1130484879457419272) (lf 119311441649815) (lf 119311441649815)) (node (lf 1135041812513980596) (lf 8707502788712033533960) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 972878684649324680) (lf 98966986276916) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 16980091061) (lf 900818886352863272) (lf 16980091061) (lf 16980091061)) (node (lf 1826911) (lf 1130512367651176462) (lf 1826911) (lf 1826911)) (node (lf 3408135) (lf 8781713103371979554824) (lf 3408135) (lf 3408135)))) (node (node (node (lf 4630585349) (lf 3424597) (lf 118758396592166) (lf 4630585349)) (node (lf 3825541157) (lf 109960827043880) (lf 3825541157) (lf 3825541157)) (node (lf 48933166948361) (lf 9297978763947629002798) (lf 48933166948361) (lf 48933166948361)) (node (lf 7449927751) (lf 1130504672546062372) (lf 7449927751) (lf 7449927751))) (node (node (lf 13624270987) (lf 107212853870620) (lf 8560262117887677497380) (lf 13624270987)) (node (lf 1369155862459154472) (lf 810733698323644444) (lf 1369155862459154472) (lf 1369155862459154472)) (node (lf 16309215443) (lf 954868682575216704) (lf 16309215443) (lf 16309215443)) (node (lf 69826438324271) (lf 972886381565771846) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 10537312403) (lf 10603749406) (lf 1044953867785797712) (lf 10537312403)) (node (lf 1515577) (lf 95668115193886) (lf 1515577) (lf 1515577)) (node (lf 1549291054346960968) (lf 137997836746760) (lf 1549291054346960968) (lf 1549291054346960968)) (node (lf 1112522164304265398) (lf 135249057988616) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 990878240020267148) (lf 12886237248) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 12953575607) (lf 109959619084328) (lf 12953575607) (lf 12953575607)) (node (lf 12986944728738600517712) (lf 747682760227078164) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3277079) (lf 127552879132686) (lf 3277079) (lf 3277079)))) (node (node (node (lf 13221666949) (lf 3318163) (lf 135253084520516) (lf 13221666949)) (node (lf 15772016811) (lf 954858788178526254) (lf 15772016811) (lf 15772016811)) (node (lf 128107668906121) (lf 8855401021365870575662) (lf 128107668906121) (lf 128107668906121)) (node (lf 1908841) (lf 1130538757407031332) (lf 1908841) (lf 1908841))) (node (node (lf 95118293082253) (lf 117657408553027) (lf 1153052357631524902) (lf 95118293082253)) (node (lf 64324987297813) (lf 7895990175650529263644) (lf 64324987297813) (lf 64324987297813)) (node (lf 102762974726248130400518164) (lf 963880279876485192) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 7584211049) (lf 130852286480464) (lf 7584211049) (lf 7584211049))) (node (node (lf 47832447049751) (lf 131952334995496) (lf 1153052360986968152) (lf 47832447049751)) (node (lf 1548467) (lf 9298059819944828796958) (lf 1548467) (lf 1548467)) (node (lf 1827037) (lf 10403020812) (lf 1827037) (lf 1827037)) (node (lf 9445872513900345131228) (lf 7305739390291907379208) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1335331) (lf 14228676692) (lf 1335331) (lf 1335331)) (node (lf 140750441906360) (lf 7084333445201925619756) (lf 140750441906360) (lf 140750441906360)) (node (lf 876647) (lf 738675561106538518) (lf 876647) (lf 876647)) (node (lf 3309861) (lf 9076870019049658892302) (lf 3309861) (lf 3309861)))) (node (node (node (lf 10134560903) (lf 3342697) (lf 2097232) (lf 10134560903)) (node (lf 1062952877763674252) (lf 12214992950) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 15906414733) (lf 8855337974269622157364) (lf 15906414733) (lf 15906414733)) (node (lf 131957033566408) (lf 1130537658029604902) (lf 131957033566408) (lf 131957033566408))) (node (node (lf 96217938927759) (lf 878297595318222876) (lf 8707755023276515573828) (lf 96217938927759)) (node (lf 6936804533563976614036) (lf 109961632350236) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1761367) (lf 1080981566769725526) (lf 1761367) (lf 1761367)) (node (lf 16443662515) (lf 1071984265065775208) (lf 16443662515) (lf 16443662515))) (node (node (lf 118209782145171) (lf 864786790463569966) (lf 118209782145171) (lf 118209782145171)) (node (lf 4362575925) (lf 900814488306286632) (lf 4362575925) (lf 4362575925)) (node (lf 6510321749) (lf 1130534357749841932) (lf 6510321749) (lf 6510321749)) (node (lf 1157563658807279808) (lf 9076689871766028861448) (lf 1157563658807279808) (lf 1157563658807279808))) (node (node (lf 99517413499013) (lf 16913031292) (lf 99517413499013) (lf 99517413499013)) (node (lf 117111478853765) (lf 7379562415175108132908) (lf 117111478853765) (lf 117111478853765)) (node (lf 1925283) (lf 12349300792) (lf 1925283) (lf 1925283)) (node (lf 3424565) (lf 1107966880113098772) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 1335431) (lf 3293509) (lf 91270471270436) (lf 1335431)) (node (lf 1035927981061849222) (lf 864777999537930270) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 57729259987013) (lf 123156845821996) (lf 57729259987013) (lf 57729259987013)) (node (lf 16443613413) (lf 15973179502) (lf 16443613413) (lf 16443613413))) (node (node (lf 9731907717) (lf 3441021) (lf 7969741127546529169444) (lf 9731907717)) (node (lf 1071961176664227982) (lf 16912613500) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 12322920488879407022094) (lf 963870384271835190) (lf 12322920488879407022094) (lf 12322920488879407022094)) (node (lf 132507057823917) (lf 972885282054144068) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 10134659219) (lf 819741998096760862) (lf 1098987168514834502) (lf 10134659219)) (node (lf 105015777091751) (lf 900806791724859422) (lf 105015777091751) (lf 105015777091751)) (node (lf 9076798002144061571270) (lf 16845438984) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1135041811574325428) (lf 675614716265152520) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 253979) (lf 1080963977066709046) (lf 253979) (lf 253979)) (node (lf 9298023808193998979228) (lf 963870381587218472) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 6510338079) (lf 1130522263255973902) (lf 6510338079) (lf 6510338079)) (node (lf 3326217) (lf 129751768203276) (lf 3326217) (lf 3326217)))) (node (node (node (lf 2483200005) (lf 3473751) (lf 108863999754296) (lf 2483200005)) (node (lf 57728185999397) (lf 138548129792040) (lf 57728185999397) (lf 57728185999397)) (node (lf 57729796874249) (lf 8265006131814288850990) (lf 57729796874249) (lf 57729796874249)) (node (lf 6912794663) (lf 1130512369127571492) (lf 6912794663) (lf 6912794663))) (node (node (lf 24740957888517) (lf 9664225320) (lf 9076843009546522525732) (lf 24740957888517)) (node (lf 12282405043) (lf 1080949679992406044) (lf 12282405043) (lf 12282405043)) (node (lf 1744981) (lf 963875881829974080) (lf 1744981) (lf 1744981)) (node (lf 132507192058031) (lf 1130533262130511942) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 117110136283283) (lf 1135014319085289502) (lf 1071984262045827152) (lf 117110136283283)) (node (lf 35737953542185) (lf 9297969747952281223198) (lf 35737953542185) (lf 35737953542185)) (node (lf 123709622509769) (lf 1130533257969762312) (lf 123709622509769) (lf 123709622509769)) (node (lf 1024123) (lf 8560027915313891016712) (lf 1024123) (lf 1024123))) (node (node (lf 10551816850382935736334) (lf 1080973872671359048) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 12819292319) (lf 1008923970718318632) (lf 12819292319) (lf 12819292319)) (node (lf 1585320401457315920) (lf 1130512368053829652) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3440925) (lf 6125057700878335901710) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1006706695) (lf 3514795) (lf 127556637229126) (lf 1006706695)) (node (lf 59926403964941) (lf 11678122030) (lf 59926403964941) (lf 59926403964941)) (node (lf 1044953874296258696) (lf 123156980039726) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 13282160193960349040712) (lf 1130511269750145062) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 10537246853) (lf 1335440) (lf 9002893914660080746552) (lf 10537246853)) (node (lf 93091568025198314593222676) (lf 9297942725255005323292) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 134705007239381) (lf 138551887888456) (lf 134705007239381) (lf 134705007239381)) (node (lf 7584194641) (lf 135247849717787) (lf 7584194641) (lf 7584194641))) (node (node (lf 10256777044239291965446) (lf 1597480) (lf 1153052362060709992) (lf 10256777044239291965446)) (node (lf 1564851) (lf 9298122870339612098590) (lf 1564851) (lf 1564851)) (node (lf 1810587) (lf 1130494775330652172) (lf 1810587) (lf 1810587)) (node (lf 9335178535360133824700) (lf 7305793433487435923464) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 417827) (lf 14362001475) (lf 417827) (lf 417827)) (node (lf 680003) (lf 8855220876281263800364) (lf 680003) (lf 680003)) (node (lf 106994141370981130044981282) (lf 1130512368188047382) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3227943) (lf 107762072190996) (lf 3227943) (lf 3227943)))) (node (node (node (lf 11208351879) (lf 3309933) (lf 134154915053656) (lf 11208351879)) (node (lf 3154468903) (lf 12886081600) (lf 3154468903) (lf 3154468903)) (node (lf 129755929673868) (lf 116560312827956) (lf 129755929673868) (lf 129755929673868)) (node (lf 15906726091) (lf 1130511270958104632) (lf 15906726091) (lf 15906726091))) (node (node (lf 711647915559436422) (lf 954848888547205148) (lf 1044942872669454404) (lf 711647915559436422)) (node (lf 9002857884217955877012) (lf 954848891365916700) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 48934106488855) (lf 1080987064327864416) (lf 48934106488855) (lf 48934106488855)) (node (lf 68727329415253) (lf 1130534364192292972) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 10134659209) (lf 11678277678) (lf 10134659209) (lf 10134659209)) (node (lf 4094074925) (lf 1080958476085461032) (lf 4094074925) (lf 4094074925)) (node (lf 6241820701) (lf 698140415144149006) (lf 6241820701) (lf 6241820701)) (node (lf 3195139) (lf 1062924286098538504) (lf 3195139) (lf 3195139))) (node (node (lf 1026915284114751620) (lf 138549404876924) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 8412670170696942895236) (lf 8855301941074556616748) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1876069) (lf 13154345028) (lf 1876069) (lf 1876069)) (node (lf 3211577) (lf 108861718052886) (lf 3211577) (lf 3211577)))))) (node (node (node (node (node (lf 155655) (lf 3522875) (lf 135249997512726) (lf 155655)) (node (lf 88858040197222780681601030) (lf 783712106733486108) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 98531217821732469624815622) (lf 7896107278036934131756) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7852630117) (lf 16845946950) (lf 7852630117) (lf 7852630117))) (node (node (lf 7305658333200028598407) (lf 3228023) (lf 134155988795496) (lf 7305658333200028598407)) (node (lf 61026049777679) (lf 13422952520) (lf 61026049777679) (lf 61026049777679)) (node (lf 7449747531) (lf 12080627764) (lf 7449747531) (lf 7449747531)) (node (lf 13429788193594314408036) (lf 1130522266074546232) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 79724190736521) (lf 10940022812) (lf 140750642348100) (lf 79724190736521)) (node (lf 65424767508531) (lf 123155772080156) (lf 65424767508531) (lf 65424767508531)) (node (lf 103367511432038939215151174) (lf 16912466044) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 139104664576213) (lf 1108016360619688046) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 12416360585) (lf 1008905279020490804) (lf 12416360585) (lf 12416360585)) (node (lf 8389107741) (lf 900815587817930792) (lf 8389107741) (lf 8389107741)) (node (lf 15101304989) (lf 1130493675953225742) (lf 15101304989) (lf 15101304989)) (node (lf 3350935) (lf 8707836055084459556872) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1335443) (lf 3375433) (lf 118758262374436) (lf 1335443)) (node (lf 57727112241189) (lf 1134993977180651550) (lf 57727112241189) (lf 57727112241189)) (node (lf 57730333745223) (lf 98967723868206) (lf 57730333745223) (lf 57730333745223)) (node (lf 15369543845) (lf 16846340214) (lf 15369543845) (lf 15369543845))) (node (node (lf 1006739467) (lf 3408255) (lf 1153012775078117412) (lf 1006739467)) (node (lf 4362461225) (lf 7379409283991684235292) (lf 4362461225) (lf 4362461225)) (node (lf 1728595) (lf 12214845494) (lf 1728595) (lf 1728595)) (node (lf 16980484269) (lf 1071964473856475204) (lf 16980484269) (lf 16980484269))) (node (node (lf 29139004465171) (lf 963857187447791646) (lf 8707908146763358076998) (lf 29139004465171)) (node (lf 135801968320663) (lf 6641602572536254922782) (lf 135801968320663) (lf 135801968320663)) (node (lf 9076798001593970114710) (lf 828747552714588168) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 65427854778423) (lf 101164197019656) (lf 65427854778423) (lf 65427854778423))) (node (node (lf 1269907) (lf 1135014320695902262) (lf 1269907) (lf 1269907)) (node (lf 8523358271) (lf 1080969471201902632) (lf 8523358271) (lf 8523358271)) (node (lf 778271) (lf 1130534357884059662) (lf 778271) (lf 778271)) (node (lf 3162383) (lf 82472901722126) (lf 3162383) (lf 3162383)))) (node (node (node (lf 10000343173) (lf 3342681) (lf 17181376568) (lf 10000343173)) (node (lf 57728185999369) (lf 900814493138354220) (lf 57728185999369) (lf 57728185999369)) (node (lf 110514274869385) (lf 7896107279136445759534) (lf 110514274869385) (lf 110514274869385)) (node (lf 16577847527) (lf 1130531060825522212) (lf 16577847527) (lf 16577847527))) (node (node (lf 9731940491) (lf 98965710725172) (lf 1153022670817132582) (lf 9731940491)) (node (lf 16308920467) (lf 7822194192156302082076) (lf 16308920467) (lf 16308920467)) (node (lf 48933972254741) (lf 138551351017536) (lf 48933972254741) (lf 48933972254741)) (node (lf 131957436235950) (lf 1130538759688732742) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 14295408773) (lf 95668450738216) (lf 1108016358136594512) (lf 14295408773)) (node (lf 12953526455) (lf 8265006123018195828766) (lf 12953526455) (lf 12953526455)) (node (lf 14564368585) (lf 1107970729612066824) (lf 14564368585) (lf 14564368585)) (node (lf 2056427) (lf 747672310303211528) (lf 2056427) (lf 2056427))) (node (node (lf 105014031999119) (lf 1135017065582231619) (lf 105014031999119) (lf 105014031999119)) (node (lf 141300197744825) (lf 15033172008) (lf 141300197744825) (lf 141300197744825)) (node (lf 123709958095064) (lf 1130533258775068692) (lf 123709958095064) (lf 123709958095064)) (node (lf 3440927) (lf 7969885230639977381902) (lf 3440927) (lf 3440927)))) (node (node (node (lf 2617368583) (lf 3342691) (lf 17181491270) (lf 2617368583)) (node (lf 130303739125925) (lf 12080775220) (lf 130303739125925) (lf 130303739125925)) (node (lf 1925323) (lf 138550143057966) (lf 1925323) (lf 1925323)) (node (lf 13282160193960214593576) (lf 1130522264866586662) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 25840603750411) (lf 138551552508028) (lf 1044936275599687736) (lf 25840603750411)) (node (lf 103916265447573) (lf 7822239228152575868956) (lf 103916265447573) (lf 103916265447573)) (node (lf 134704470204565) (lf 131955623329876) (lf 134704470204565) (lf 134704470204565)) (node (lf 141303419347177) (lf 1130533263338471512) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 12282224791) (lf 11543085091) (lf 1153056760509939822) (lf 12282224791)) (node (lf 1466523) (lf 9298239963929923944478) (lf 1466523) (lf 1466523)) (node (lf 1728715) (lf 85221547048972) (lf 1728715) (lf 1728715)) (node (lf 141304224686305) (lf 9002893888271801679880) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 1351717) (lf 1135030259721961539) (lf 1351717) (lf 1351717)) (node (lf 1613893) (lf 9297969755648862617644) (lf 1613893) (lf 1613893)) (node (lf 1876131) (lf 1130537656955863062) (lf 1876131) (lf 1876131)) (node (lf 3178801) (lf 134150351650836) (lf 3178801) (lf 3178801))))) (node (node (node (node (lf 1106053) (lf 3506497) (lf 891795194960723990) (lf 1106053)) (node (lf 100617059360903) (lf 1080949682140479516) (lf 100617059360903) (lf 100617059360903)) (node (lf 963880284776317062) (lf 7896161321232462676012) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 7852564517) (lf 14496784472) (lf 7852564517) (lf 7852564517))) (node (node (lf 9740205152082650513412) (lf 3342711) (lf 135255903092846) (lf 9740205152082650513412)) (node (lf 105015105872015) (lf 1135023663994601556) (lf 105015105872015) (lf 105015105872015)) (node (lf 7449747471) (lf 864791192469504054) (lf 7449747471) (lf 7449747471)) (node (lf 139104396091627) (lf 1130534360702631992) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 9731948684) (lf 1135014318951071772) (lf 9076843027138708570180) (lf 9731948684)) (node (lf 65424767508503) (lf 138548935098396) (lf 65424767508503) (lf 65424767508503)) (node (lf 119311441748167) (lf 698136016694919176) (lf 119311441748167) (lf 119311441748167)) (node (lf 139104664330421) (lf 8707493781512778776584) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 101165137297544) (lf 13087703092) (lf 101165137297544) (lf 101165137297544)) (node (lf 16980123837) (lf 11677319208) (lf 16980123837) (lf 16980123837)) (node (lf 2072797) (lf 882790748645785614) (lf 2072797) (lf 2072797)) (node (lf 3482023) (lf 9003056017858387312648) (lf 3482023) (lf 3482023)))) (node (node (node (lf 872488965) (lf 3490127) (lf 17181212708) (lf 872488965)) (node (lf 31338833174537) (lf 98965710602280) (lf 31338833174537) (lf 31338833174537)) (node (lf 57729796874309) (lf 7896026214343152943150) (lf 57729796874309) (lf 57729796874309)) (node (lf 7047274567) (lf 747687708499165220) (lf 7047274567) (lf 7047274567))) (node (node (lf 9597722763) (lf 3539327) (lf 9002893903664964468772) (lf 9597722763)) (node (lf 7583670313) (lf 9297870667660967264284) (lf 7583670313) (lf 7583670313)) (node (lf 14430150867) (lf 8855392024062220468288) (lf 14430150867) (lf 14430150867)) (node (lf 69826572574767) (lf 140750642962500) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 46732801187861) (lf 1080950779504255006) (lf 9076870049835984470086) (lf 46732801187861)) (node (lf 9076626847213796245654) (lf 94568603549726) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 53332287348809) (lf 891797947497889800) (lf 53332287348809) (lf 53332287348809)) (node (lf 135805928259798) (lf 118756383326216) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 10478164998020038606860) (lf 954868679756505152) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 4228243487) (lf 1080973869248479272) (lf 4228243487) (lf 4228243487)) (node (lf 14967038111) (lf 16845537300) (lf 14967038111) (lf 14967038111)) (node (lf 3277077) (lf 108861181181966) (lf 3277077) (lf 3277077)))) (node (node (node (lf 11074117765) (lf 3473755) (lf 127556503011396) (lf 11074117765)) (node (lf 11611234443) (lf 94567664697388) (lf 11611234443) (lf 11611234443)) (node (lf 128107668906181) (lf 7896161322331974303790) (lf 128107668906181) (lf 128107668906181)) (node (lf 16577781927) (lf 1130534359360454692) (lf 16577781927) (lf 16577781927))) (node (node (lf 86321394720901) (lf 109960827043907) (lf 9003056034351061729318) (lf 86321394720901)) (node (lf 31339638464533) (lf 6715398554930970476572) (lf 31339638464533) (lf 31339638464533)) (node (lf 102762089264516544363790356) (lf 8855392028460266979400) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 62129856946257) (lf 127553751547984) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1237015) (lf 98960543219752) (lf 8781695132953935151192) (lf 1237015)) (node (lf 516123) (lf 7822320294045380313118) (lf 516123) (lf 516123)) (node (lf 761939) (lf 698139315498287116) (lf 761939) (lf 761939)) (node (lf 14020088513050138345532) (lf 9002758780282980319240) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 999903581552459926) (lf 1008922871206674499) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1153027620231151800) (lf 16912449576) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 140752589652184) (lf 1130538756333289492) (lf 140752589652184) (lf 140752589652184)) (node (lf 3195173) (lf 140747018469390) (lf 3195173) (lf 3195173)))) (node (node (node (lf 4765048839) (lf 3228009) (lf 15972810832) (lf 4765048839)) (node (lf 846771849111306380) (lf 954863186225037366) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 13624713357) (lf 105565196386356) (lf 13624713357) (lf 13624713357)) (node (lf 1080992019110461640) (lf 1071947981182058534) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 96216999387275) (lf 734173611149213724) (lf 891820483728162884) (lf 96216999387275)) (node (lf 134702591025301) (lf 7822284264148849655836) (lf 134702591025301) (lf 134702591025301)) (node (lf 9002984002601856041108) (lf 1135023662786642004) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 140753663525096) (lf 1130538760896692312) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 14429905047) (lf 1135014320024813612) (lf 14429905047) (lf 14429905047)) (node (lf 2056347) (lf 783720896249823272) (lf 2056347) (lf 2056347)) (node (lf 1663131) (lf 1044920335097200652) (lf 1663131) (lf 1663131)) (node (lf 141304157569248) (lf 7969885227341442498568) (lf 141304157569248) (lf 141304157569248))) (node (node (lf 88255274414894044227608610) (lf 131952335110256) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 97926681115941660810297348) (lf 7896026213243641315372) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1892515) (lf 16845668388) (lf 1892515) (lf 1892515)) (node (lf 3195187) (lf 9002893894868871446548) (lf 3195187) (lf 3195187))))) (node (node (node (node (lf 1597573) (lf 3195205) (lf 8707908120375079010326) (lf 1597573)) (node (lf 819750800901554310) (lf 86871082598430) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1646665) (lf 8855401020266358947884) (lf 1646665) (lf 1646665)) (node (lf 16443580645) (lf 16846225512) (lf 16443580645) (lf 16443580645))) (node (node (lf 9731907719) (lf 3375485) (lf 17181884534) (lf 9731907719)) (node (lf 1071961176664260774) (lf 15033565280) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 12322920488879407054918) (lf 116560447045686) (lf 12322920488879407054918) (lf 12322920488879407054918)) (node (lf 15906726061) (lf 1130512371275055172) (lf 15906726061) (lf 15906726061))) (node (node (lf 3422724115) (lf 89620801191966) (lf 1044943972181082182) (lf 3422724115)) (node (lf 93696104730989123407855638) (lf 783713199668396062) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 118211661586583) (lf 698140414741495816) (lf 118211661586583) (lf 118211661586583)) (node (lf 1135041812513849524) (lf 8781289765007005958152) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 118759605059720) (lf 864791188308672547) (lf 118759605059720) (lf 118759605059720)) (node (lf 12684992669) (lf 12080021544) (lf 12684992669) (lf 12684992669)) (node (lf 6510338135) (lf 85221681266702) (lf 6510338135) (lf 6510338135)) (node (lf 3178761) (lf 9003074032256896827400) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1409392645) (lf 3359063) (lf 127554489745446) (lf 1409392645)) (node (lf 2751766537) (lf 123154966773800) (lf 2751766537) (lf 2751766537)) (node (lf 57729259970569) (lf 819750798149206062) (lf 57729259970569) (lf 57729259970569)) (node (lf 7449927719) (lf 882795697320525860) (lf 7449927719) (lf 7449927719))) (node (node (lf 7453250302387237781643) (lf 89620802043934) (lf 9002983975657512042532) (lf 7453250302387237781643)) (node (lf 1466419) (lf 864776894657396764) (lf 1466419) (lf 1466419)) (node (lf 14430134419) (lf 8855401031261475225664) (lf 14430134419) (lf 14430134419)) (node (lf 8523735143) (lf 1130522267014070342) (lf 8523735143) (lf 8523735143))) (node (node (lf 12147925139) (lf 13087522846) (lf 1071975465952673872) (lf 12147925139)) (node (lf 35737953558581) (lf 783713205037154334) (lf 35737953558581) (lf 35737953558581)) (node (lf 123709622509781) (lf 1130522262853320712) (lf 123709622509781) (lf 123709622509781)) (node (lf 135805122822326) (lf 6125057697579801018376) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 990895282651873428) (lf 12885450816) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 12953575599) (lf 1080980466318344232) (lf 12953575599) (lf 12953575599)) (node (lf 12986944728738600517712) (lf 1130494775867523092) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3326231) (lf 130851414065166) (lf 3326231) (lf 3326231)))) (node (node (node (lf 13221798021) (lf 3375457) (lf 17181474884) (lf 13221798021)) (node (lf 1417261) (lf 963865987433283630) (lf 1417261) (lf 1417261)) (node (lf 1044953874296258756) (lf 117659421818926) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 62129454227529) (lf 140748495478820) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 10537279629) (lf 131952335257712) (lf 7305793459875714990136) (lf 10537279629)) (node (lf 93089501971846011145191444) (lf 8264925057125391384604) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 119311307530437) (lf 123158724870216) (lf 119311307530437) (lf 119311307530437)) (node (lf 7584211025) (lf 130850138996816) (lf 7584211025) (lf 7584211025))) (node (node (lf 47832446984199) (lf 131954482479144) (lf 1153056759033544792) (lf 47832446984199)) (node (lf 1548459) (lf 900806795349000222) (lf 1548459) (lf 1548459)) (node (lf 1810643) (lf 738675560435449868) (lf 1810643) (lf 1810643)) (node (lf 9445872513900345131196) (lf 828737103596027912) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 303139) (lf 1135023662652096579) (lf 303139) (lf 303139)) (node (lf 565315) (lf 7379481350381815316524) (lf 565315) (lf 565315)) (node (lf 942183) (lf 1130493676490096662) (lf 942183) (lf 942183)) (node (lf 3326245) (lf 9076897040647423164430) (lf 3326245) (lf 3326245)))) (node (node (node (lf 11208302727) (lf 3457387) (lf 127557845188696) (lf 11208302727)) (node (lf 8707709974640019669132) (lf 1135007171320184886) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 15906611341) (lf 109963242962996) (lf 15906611341) (lf 15906611341)) (node (lf 7449976939) (lf 1107976778201088038) (lf 7449976939) (lf 7449976939))) (node (node (lf 96217938911371) (lf 878307490923020316) (lf 9002902928456405270596) (lf 96217938911371)) (node (lf 9002857885867424759972) (lf 7896161312436369653788) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 48934106587207) (lf 138552827412566) (lf 48934106587207) (lf 48934106587207)) (node (lf 16577880275) (lf 1130534363923857512) (lf 16577880275) (lf 16577880275))) (node (node (lf 100615985488007) (lf 963865983540813870) (lf 100615985488007) (lf 100615985488007)) (node (lf 4362575917) (lf 954857684640038952) (lf 4362575917) (lf 4362575917)) (node (lf 8389402717) (lf 1098963530625744908) (lf 8389402717) (lf 8389402717)) (node (lf 141303352131776) (lf 1153030365385375752) (lf 141303352131776) (lf 141303352131776))) (node (node (lf 125906229502117) (lf 1335422) (lf 125906229502117) (lf 125906229502117)) (node (lf 15369674949) (lf 7822284272944942678060) (lf 15369674949) (lf 15369674949)) (node (lf 1990851) (lf 16845832248) (lf 1990851) (lf 1990851)) (node (lf 3506485) (lf 9003056024455457079316) (lf 3506485) (lf 3506485))))) (node (node (node (node (lf 1597575) (lf 3342661) (lf 101166076067876) (lf 1597575)) (node (lf 8486322024707295297670) (lf 954849992085504030) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 40136939708425) (lf 1008900882987483180) (lf 40136939708425) (lf 40136939708425)) (node (lf 15906676933) (lf 16846274670) (lf 15906676933) (lf 15906676933))) (node (node (lf 13490004101) (lf 3506557) (lf 8560036937906308562980) (lf 13490004101)) (node (lf 8781505959233624260750) (lf 1179774) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 6510223433) (lf 123157516910646) (lf 6510223433) (lf 6510223433)) (node (lf 16980517101) (lf 1130522266879852612) (lf 16980517101) (lf 16980517101))) (node (node (lf 12013707411) (lf 864777994370547742) (lf 1107994367903793222) (lf 12013707411)) (node (lf 135802505339063) (lf 1008893184392364062) (lf 135802505339063) (lf 135802505339063)) (node (lf 8191327264458147414166) (lf 738675560167014408) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2023543) (lf 8559964864919107715080) (lf 2023543) (lf 2023543))) (node (node (lf 221203) (lf 12215148598) (lf 221203) (lf 221203)) (node (lf 1564735) (lf 1008906378532012072) (lf 1564735) (lf 1564735)) (node (lf 778327) (lf 1044920335231418382) (lf 778327) (lf 778327)) (node (lf 3358987) (lf 135249326424076) (lf 3358987) (lf 3358987)))) (node (node (node (lf 4630683653) (lf 3490135) (lf 12348686392) (lf 4630683653)) (node (lf 57727112224777) (lf 9664708648) (lf 57727112224777) (lf 57727112224777)) (node (lf 57730333745161) (lf 8855301942174068244526) (lf 57730333745161) (lf 57730333745161)) (node (lf 16040927463) (lf 972867689868099620) (lf 16040927463) (lf 16040927463))) (node (node (lf 1206980094170578948) (lf 13087408168) (lf 9076897052742051069988) (lf 1206980094170578948)) (node (lf 12148170899) (lf 10469310492) (lf 12148170899) (lf 12148170899)) (node (lf 48933972369477) (lf 8855446067257749012544) (lf 48933972369477) (lf 48933972369477)) (node (lf 131957436268774) (lf 1071965573368102982) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 10537312389) (lf 89620801896478) (lf 1108013059601662032) (lf 10537312389)) (node (lf 1405154423445291048) (lf 810734802801426462) (lf 1405154423445291048) (lf 1405154423445291048)) (node (lf 15101272279) (lf 1071941932593037320) (lf 15101272279) (lf 15101272279)) (node (lf 1040507) (lf 8707601867903835865096) (lf 1040507) (lf 1040507))) (node (node (lf 10551960965571011592206) (lf 1080973874818842696) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 12819226783) (lf 1080981565829988392) (lf 12819226783) (lf 12819226783)) (node (lf 1585320401323098192) (lf 85222083919892) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3490077) (lf 8781388847497343172622) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1543577607) (lf 3539297) (lf 129755660517446) (lf 1543577607)) (node (lf 3020201997) (lf 95667176325166) (lf 3020201997) (lf 3020201997)) (node (lf 1044953874296242312) (lf 1008901982499110958) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 13282160193960349040680) (lf 891803996086911014) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 11610988677) (lf 1179715) (lf 1153029269094957112) (lf 11610988677)) (node (lf 101716973740197) (lf 783712105525526556) (lf 101716973740197) (lf 101716973740197)) (node (lf 134704738771141) (lf 13422805064) (lf 134704738771141) (lf 134704738771141)) (node (lf 7584161873) (lf 135250333057104) (lf 7584161873) (lf 7584161873))) (node (node (lf 10671546515) (lf 138549404860456) (lf 1153055660595642472) (lf 10671546515)) (node (lf 1564843) (lf 963857190132301854) (lf 1564843) (lf 1564843)) (node (lf 1827027) (lf 1130504670935449612) (lf 1827027) (lf 1827027)) (node (lf 14093884496544902529118) (lf 882780299124572168) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 1351843) (lf 14362894422) (lf 1351843) (lf 1351843)) (node (lf 1614019) (lf 95669054717996) (lf 1614019) (lf 1614019)) (node (lf 1892581) (lf 85222218137622) (lf 1892581) (lf 1892581)) (node (lf 3260711) (lf 108861583835156) (lf 3260711) (lf 3260711)))) (node (node (node (lf 13355835527) (lf 3285391) (lf 135254426697816) (lf 13355835527)) (node (lf 7449468971) (lf 105562780975168) (lf 7449468971) (lf 7449468971)) (node (lf 129757137682572) (lf 117659824472116) (lf 129757137682572) (lf 129757137682572)) (node (lf 9224444023324234301610) (lf 891813891691561016) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 783705509597364358) (lf 954870333855924252) (lf 1062957271447371844) (lf 783705509597364358)) (node (lf 9002857885867424645268) (lf 8855401011470265925660) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 65426915254295) (lf 138553498501216) (lf 65426915254295) (lf 65426915254295)) (node (lf 68727329300565) (lf 1130537662727225452) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 14563860629) (lf 11677491246) (lf 14563860629) (lf 14563860629)) (node (lf 4094074909) (lf 11543085096) (lf 4094074909) (lf 4094074909)) (node (lf 8389369885) (lf 1130485979371716622) (lf 8389369885) (lf 8389369885)) (node (lf 3219847) (lf 1098953083654373384) (lf 3219847) (lf 3219847))) (node (node (lf 1026919682161262724) (lf 138546921832515) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1630279) (lf 105564659515436) (lf 1630279) (lf 1630279)) (node (lf 7315726437) (lf 16845930564) (lf 7315726437) (lf 7315726437)) (node (lf 3277113) (lf 10066984982) (lf 3277113) (lf 3277113)))))))
set_option maxRecDepth 524288 in
private def p35923 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1bcc31185faa5a3131c1f752cf8c46137c93046c787be1b1a966c313257521d640488750cbd3e86019802f1f414b2e31c8505080d4b269548063258f21cc048879b90aa1e6a198c64d00f2104a197c32f06ba0cc2962c6170ce1492e0eb924aa577076495d52c384f6040a960c1d9061a08c4105926f0cc94afe0ec822f04124af625d8090a57718c4035820a881b0f8420652b983b20454185820b02b61f7c3dac87f0f690bfe03f841085f70bfc1aa82faa56f160495ac5ab0b8d479e04291e6a56705a42d7852098e3050c2c684ec97cf144c2064be197ce31c41c28be097cf0dec1ba837717cd4ac695892b3205208ec82152b3847e091c80f52b19e623c9c11e8f22a55f077c02781f88e3b1c0457c47178e3a178c38b52ad8b0a1d9c2e552ab8ee21732954c62f0cc54a9e3138200a54b19ec36052a3815e038a950c6f30c461c5294fc3bb06514a762f086c0a537202443a5299815e03fa94bc0af01f51cde3a187728e671ccc2f587368b9f0edc90045cd8b9e15542e65295915e201e1a88813100d0c5e18b929391521fe644887f8a5231cc439783270a3d4a3e192851e8373068c0dc528d8b5a171a441c89511054a2e05780fca513078c127802aa50f0c341055285876e0f2a941c01d0bf54a062518a38a4ff0f640378406a4fb0af41b8527b83c2192c2fd45118a223dc40378f4a8a23018403190c889771b143cb41218242144425d527988a619aa93bc64b00ee086a93ac08f0f9f1f3c939c8950f31222643787eb91121faa938c661041249be362886aa4db224c3f3526b811e49a641088930f2d499e00d802101f9499621e84231a61498e12682949d233a441678dcc906b224441a526187be114492fc04b07f91bde2fd87450dee15c292ec63f0cd9226600687cd11261dea3c4c8990f1221642dc43ed87ae0fb292dc8931041496692c9037044240a292cc239045a407292bc55d0ade11ea92ac30d173507c60eb81f08e971cf43a55253852a1b0a928c63f0cd5493e1eb8603085e0fb2926c7a50fa1492e1678605007a07ca924c6030866198a3fdc33f0fb2224c3fd52478e1e1d62922c1690b5e074a8c5c3bd2315490e2c483f108f549060ce83af01d2070a91fc70b0e0e17ea91ec85b10ba203a0e7c1a5039d48ee2ba85310b6948e63c687c6a46f066c2dc84c903591d6e2c7875aa46b1d0c3ac875b0de618742fd43d583be012431282ed03fd0f4e1ea835307a51dfe3cc877d801a1dfc3be441581061052919c5bb0ec648c64518856882b0f8428d864d082948be0f08321043948b636a862b0cc948ae30281f089cb136c2728570a453185c3365227858a0dc2912c58908fd488e15e832a8ffb48643fe47ff90fe1ffa910c3df03be015c015521f895e15c290ec8450a65486e22287d6a3a7001c00091d28f5b22543d64da59b4e36942b8481d90aa20728e9c13323a614ca90cc8950f9d485e37987348faf190c90a47878f0e1f5a05bc1a9016d2116438883f90fe21123e1c83f0f85103e1f0840ea42b0f8420852138c92194414b520d87c24832908c3570535481e90387c2a3131aac14d482da31220b2907c67b0d7d48363288410a417193c10e421f83c2087a3dfc5870f7d48261cb81b6a40f229442b52058272051c01552038be21c52900c24d053506de2c681b6a3ff162427551fd87c210528fdd1e10b7547e61f086510829477e0d191dea3ef0784328821ea3eb0e341e851f390321e9644487a4a3e30e3c1e851dd83464772414c8a510511ebe43f87ae90f7222443d51ef8de61c4a8f6c58308f5474e8e987aca3d71d0c3ad51e9912a205a8f3c6510439479642b8837914a20da8f1c7bb10b11e3e3c7882ca3c3460442c483f914a225a41dc85d107d1e363c6883aa39b068c8e651df8b2247761c681b8a3b7207442a87d4a3b3163c24051d7871646ba8eac81723a7225442151718b2245c28e6c5932399474640b889510d9473e0d281a901f947361cd81b8a39719ec35451c98fea224444e51c7849a0a5a33ac5df0e6119ce33985df0ce947162f585f10d7d470e2ef85e10d7d47063c8889ea37f02e48dec681235d46ee323873096830ecc5a0519d870646728dcc8a3112d46de39f85a50d5a1d7a8dac38b079545d61a49174a36712cc01551b183c607941b851af849a09d28d6c16f032146ae1598a84a3531d0c1cc86a70eb9463e39e918ea34f01cc051801101f946968ca83c4a34720343ddc89b0f7546861f183e50ae1142e254850a84ef037c0fa8276a33f049437d84eca33b15fc341874ea3370af48ccc24d07220dc28cbc19b0afe06b28cad1811019464e1c9814122d546461c88274a31f15fc3a6518d829206628c5c1a502ce073a408c6170cd51b1e31183fc8d8b224c3ec41038d8a17a436341018202006408147938f2620428c4c88111551f9644087e4a30f04740155185816609d20e8c1a503a1460e25784eca303226c44c517b8e7e45ea8bfc80b22fb22943e1517b8b4e067435683b30ec6070c8bcc8ad0f9321743e448a3914a228a8bbc0b904e915461e583550655126e2a8849aa2eb0e241e55173914622944055171834603843dfc39703711e463c887bea2df128c8b6c5990b7506de0d18143036d45ae0d181b6a2d3066c2bc8379035916fe0ce859d074a07022dec46708f115362df854d0b79) (ReplayFast.packedGroup 6 0x11ea964d2c921514d2e859822d21354d168e89334a4df49bc99a533780ce0a043188208a66b180c33052e98c92104a239c47325dd4b8e12c82cd0f154b4e2469022a5a30eec19552cb8dca19ca964c24321654b06061802aa57f470c9285291a38a4d7a938c76d07a5491e4539181109548de2d681d0a163161c0da489b913642c421190b4a457090c114909ea33b192c10d48a58f5e003244dc439084242ca44ac6510825224e3218412912315e491b488b8c9e4a42440c631258121fe03092be90ef10ac96448698c6249c204ac63101291fee03087fa90cf109c9a2486580ba4d2a431c061266d2176368933490b70184974485587be4b4a429c06f25c521461ec92ca908301bc420484f83ae48aa426c743248d06b60cd81ac837b06740de41c3833a070a3a8c73d0ea107be0eb81ee83db075c0f641f383ae07ca0d7c19b035d06c60cd81b087d30f5c1f443eb87ae0faa0e2c19d038907060ce81c0837f06740df420d83b20832103c1d9040d101e1ec84068413076410447658e7e1d923b0c73f0ec11d7e39f875e90971cf48ce474d8e7a1d323a7c73d0e9d1d8e39f8762902710cc96847cb90261f2a3e0c8130f811e7e42e879e8237217408d482f90ba216a404c85d105d1e1640487848f3b20243ce478390aa1e0a412c855104919e644086788087224402147f591221fd23cac89b0f291e2e44d878a8f5322943d440ad914a02b23c0c87f0f01212643f888a8577225415d47a3912a1e8a3bdc8930ef519e643b86788c2721a430945dd90ce1772402c8650bb9200e43185dc8aa7214c2a947f1909a154a3f7c84f0aa51ea642485528f3f21442a947959096154a1a8c80506a11e2e401835085771fbc15d47818fe20aea08dc7a9023502b63cf80ac80e31e5403840438f16010a006c78100191dee3bd800c8f071e0c00647858f0a003296ec7530c3a4b722f8c5f10d514c960d19324a6df192420652b78a6e4ada977c06f25dd0cc61f08330a61310a498442ff87c20bfa953c1df254d04861f28120a48b0694922475b8e861d6a920c5a72481492e11e924aa36b0edc8da47bf83461efa091c1a70245086e0f0821a8433078410c41b3834606ca0dac1a3036908060ef820083ff077c0ff41fb83be07ea0fec1df03f9085e0f082168cff1d1c33f47598e861d623abc7430ead1d563a1875488270f8420942c983ca0b220fcc1df03f107360d281cc83a706940e941cb834a072a3aec7430eb9463e1c3918ea4170204905451b8c9a146a976c08125d947de04291f6a353163c8d4536d805617b410d536b82be00aa983c6cb0d7d09e6219930684e709cc1ab8278a6d3111c90a51d5a5b6475429a536780f247f2968c03f25a149c61169270a4ef01e48cdc64924290a4622583e10a260cc2146c3bb2335087603b81e124ee192c146829104394d9632586e30d7d4d8e03b92fa8fc720243f1536188d211fa10ec21d06330c641b8535f8c8e1cba938c1d905061b54938535da4de1982983c03f2492474496852bb84624aea3dbd3070f6d0256118809524de198a905c1e1064e482a9adc5670a4d4d660f083230c9e086297dc1e125f52f9e3268be6a6af2164419c89b10654d561658132a5a30f5c30192d0a69f0f649a752178c9e0c8c90b5353810a47e21f7c3d707dd4d460188090a69f13f420352df83b24b7a9a6d20d065d4d2e31892e8a69301fc8fe53478c0618ac36a8660a68b180495452fb8c9e4bea94dc79d253619829a1d29b0f394d0640b8090a67f12ec045533d8c86105c90a451b87c2020c28d8412a57301ac95c533b8b1213b299cc64308230f8403c8410a467166c919533785a61fea43cc89510f11fee117830d0ff602523d3c8930f4d4cd6131860926254cce3ec82b4a663008408252eb8c3213849754801914a20041a852fd8c864bf2997c115098e00fc09952e983b208ac974532d8de61cba995c8090f6d210618592ee9043208444988410a654ca61f08643089a10428f3c1e123cd13ce39493070fc513be277855709e54c560379314908f0454263815b0a661edc4048846a64f185c372925c87fb0f7c1fe53258b1a06d2991c61726431904336526d8ace158428e47d9a4da1f6298fc3b506520d541e5531d814228ea98dc6452633114c97f47b1807e131c08a83ef02b6205444987b0a62f0c3c39453158c7211cc04ac1d901294c4e33b8688a62313d4399530f8bda17bc015530d84f603fa971c3d906264b2c9778473a5c62092237c47308de15c297ec61925f94c2e0b78196a613018c31c52a58dc24a92983c809111d218644a88610bb94c163588d04a607078410e53018c86111497fc6190ce14a1e0ec8061012b18ec94340938126000404a52fd888a19aa97dc32304394be6370863f0d854bde370920ea5d70f7c97552f58dc21b0a979c7bb0f8949ce12a8370902f49cc40b420b83b218ec189820aa5e3190c1f0844908214bae02a92eaa5df076431e820aa5db191491752eb889e0ff2974c28104114b9e13d81048c730f6431c84fb080d21d643a87e2a5770c2c16987fb25754b96007801f0c46137c1fe52e390aa1f82970c56108f14b7e1418208a5bb1aa42f88712a5b70f5c30684c507dd497e54d86ad153d14961f0844724bd148e291855f0a494b6602a818ea41b021490652d78a764b562578520a5a7)) (q (ReplayFast.packedGroup 6 0x161ca3c54cf81aa06cc13a826f027e533aa68c26f299f18840ff54cd870e15fca65c6810e9d53260a082f8a98f0e2ca4754c5895e147aa61c0d52399530637d82f8862b081418a47f78afe1fdaa5fc5ab0a7e1722a5ec097020952ee9c2847ea973049417d54b782920be2a5ac07d005552ce13e8314a9631a848f554af913e20bc2da54ad8d4652ae06c8274a95316b48c554918e7e1c9415c9490a9030efca4054a787661d84a52d1790385528e326840c905b20b424b54a18ed6340a3fbc2b907021c0409782db0fee1fd43c8889d03621d4405c868104e9527e35c8762a93b1c94679501b8d7203a480d93311fa9526e8e482daa93304940d65497a3721d32a4ac79f1159524e41a84cca9234a543b2548f876e0f42a46c3b70535136626c8570a917169420087250a5a12a428354898b0e4e6aa43c7250ec1521615c8800a8fb16aca3e5483825e06c2a40c0f5246d51fe2a285810b9151f629b85c8907720ec45644118c9a1042a3dc62503f551e606a81b8a8ef014c0fc5475876607143b09473829e1c7c19654718c3607ea8eec58723b951be0748c60a8db161c0dc546b8106103aa34c3b5068e0f3a934c061085218f40489269080d519e3089400a8cb08d4a2c54638c36518602481fca8bf05bc9bcc44d26f11f7ea0c82d10fbd517602e808aa8b74ffc3e78092a8b30104a0c91db25b5461e03d9186a8af18f41045455a4ea5002a29c79b0125087e03e821ea8a31b7c332533180f64cc40bd544f806649d4a1c544d8c621814a25c6df0cc1512603f919aa88f00d49a092daa74b132c9d2519d80fa4672a22c04f03f907b616781eca853189ca145443846e183c16a808b0f9e07caa0fc053283d5106313805727a148be040922ea87f014c31282f303fd50f641c8506a747110c9d1543b806221daa1cc605280150de1da9174a86b4f8c0495433811e4f8e3cd93e2a53718bc21580330c0a4a6aa18c6050c561b549f39400a85f00bca16c05d011d50ae28a8443112950a602b83fca5374a6c04747d38fa607caa13c60307d94f6630893d8a84b015c9e944e780aa139aa11c60f28014b7e31b92dea843097c060541f8c36507617581fea837021490d541985a2183c0f954178c220fb233fc4670cfd505615e832c8ffb190c17f47df8ffa0cfa3e9c7d302651ebe3d787dea82718642278670a823023c25d8208a81f186c338540d8c861124338540b8c8a19c2a04c08127a5501e328821a84d30b9413454058dbe108c33047a18ef61e84060540380e6041c057939ca80300e412f81f0a7ff00fc16781f2a7fb20d43f853fb8c4a07fa9f2c041083a4f940f953f9857a0eec1964889856a222433253f78aaa14829fac5df24294fce1c891aea7e3036423e53ef8292460a9f6c16302454fae024807727a54fa630d81fca7cf48644368660a7cb486443692a8a7c721cc33253e18b0213ac9efc55f0b8d4f760508bb0a7b7010430893d9059e1e1e40f878703e54f6626383eea7ab08e421993d486830b3c92587fd068109a613481f8a7af13f42108406a72f18fc9cb53d58c2207c48ed83eea7a7191430d93d1a606086c0ff828d03f94f3e31381fea79b0e2c1e5835f04e94f2e31381fca7933ea427e8820a78f01240fc53c580f2113405153c380f24ca23e9c7af0fa54f06025845301454efe19a8192973b0cd4197830b17394ef60a08393277716448b553b9808218149dbc661276b21b49d8d1e907d949be318926e890718c4119820888fb11f42ac8482903700fc40d539d8c7a01bc362930d04114d3e54a8a97269714ac54653458d461ba210fc2930c96087a8cec29323394cbe9a293a69f5301b49a740ab81563ea298ec34707954b4e2dc879510b14b2615e82f4a3e7193c10d509b84aa17ea7fdd1d10cc93f6e091802a81574e740554de9867a299a055d023015601dc8fc483f87720f42055c0ab1f51199e30480a70076098c06091f307d914d631f92f68157409424692d3082e409480e80ab08aa112c0c692c9107d02ae9698de90156113481140aba5a6105c812866701564d2c41f40ab815614d2333d0b5045a199a6f4cde9089a426c98e4de9a4564c7241fc6672165206e26383ea8b670d5c0dc44f98c021972098c5ff0db21972055d2d30302061c814806703b20f5c20b902509f202e47fd8ded1bd23f6c01f8813098e045440a881b0ef61ebc41f80ab026113e620b8ffb1f3613e47ed4535a5a6111c81044f9807e029c9d84131a65e04c429a853306fe15e40d785b309f24ece3d487b8a7630f5c08a84c70ef620541f553af8c9247f29d6c58109d549be99b86df24dd199e99b86df0d8a199a9d5c58308f14ea609e8122a74f00ec92753a58c1a0fba9d1c4e107f91ffe3ff800ca7430d4c199539f8c8219c29cec48d20494e6e1c6916aa7330ee40e553978dca19aa9cac07701454e4e320932ca72329c40aa8a92a71f0784325930300564e361618122a45748ac855822d21314b4e9698fa8a71716440da53898b124e1e275856708f54e162b085c6a5a74df49699024a70713fc669466790d6199633385d10cc94e062d681cca6ff045401b80a70ef9139e27386c6a6fb01e4207537b99a60554649537980f2224a9bbc63f263128de24f8a36a6eb11a405b53739c7638f42b850a996860ce459d509ba13608a485453718ac2) (q (ReplayFast.packedGroup 6 0x6a492492211a5734ac21b843d1d3134ae699842f1a55492668981a9034a49246858d3f1a3e1b5412f823928721f443f59599056a343c13d811301f5492621f8245086e10f42158e991d96359c7d08ed5204a3ac436a825f28721f443ea87eb0f360ad41418e6328563ba6ad78dde9a473ba49a38e9c9a2f1e648f494269a27346c1228d132b02348c6b58d670dbe4b1cae08d570c0a024c3cd88730cc218a431692491a2d572636f8e089a4715bc2ae81a9034e570c69155c78a76104a691cd1b1a4637aaae2c56f034e15740d495c3a44211eaae0c245258e0f840d381a903be1884910802b1ac200b40298d4f01261e643cd91e910e64e949a393351aee35cc31686310cf635e46ad86f324f54b1e0d381a91ac6570431780632442358401a92c7266957066ab8d632537018c94d5307811e018c70152db8226473a924c51323f9485e11c94389a87144c90b4d2787e600aa689c1a70352344c6938d0b1a56488468f82392872486443681a9034e488468f82390cca1b7c6994d279bf609146938d431a8f514c4394d438cca1b7c6b34d279a4606a40d39221048a024c3cd88730cca1b7c8124d23805e091412f9439289e1f4400287a50181345e1228d791ca6513ca18806100ba3c1c73b957f1b51344eac08d13048a345c3cc879b23d221cc33295c12491345e68982450125344e98386031a16349c01d95c3047208b468f8d231a2e204c96d8d13287e350a68bd2fb1a8e18b429485650ad620548f4925b10da197436a8d3f0c9648bc68b85211f5247f469755c3ab8618b43188d4725f6348aae1c03b0c06069c0d1866304f221b468991e924320fbc96d9467097a350c68f82ef00a60532983c603034e068c12193070cc609e4436887323d248643cd80931a16344c01d946707de4b6c68f84bd1a86014c179814ca60f090c314862b2b8a1e6443695c30cca19ec98355c58c6218bc12181a7035247a490c88132b821994439879b0126342c6978d231a26519c0f08d1f00a60f8401555c3812634faae0c62b0c52180c36595c1241e34faae0c03507d956fe33d927aab7b18b433155bb83ea09baadcc06304760242987c1a703524c3aadbc36b06c206a40d2863f0c8a0a5c08255b58c2a1b843354b91859e0c345c855b38c32113ca0555b18d9a197a3e7c7cf011556be02f808aab5b029c06055ab9c06107470a55a980c606a40d281050526356c11595a78c7a5632ad2c6db1c29568e20b843d28923ae2ad0d5a11d6210ec75a55a1884a10a4765559fa6820fb2abfc1a9034a0a4c082487daafe21f2aced2190fd1566e2ce9552ab330a1415a55978c8a086a3ecc2830c6e018415a87d904115656aca8285050239baacac56f0aca15742b58d892b270a0c6d2559183520694082558f9cb60a046c7558b834e06a4ac5558d83520694082827b2821562e0fe81df0bca00aaac4c3792b0f0e941e25585ab0a088411b8d22ab0b38bc1158d1eab07560c11c822d1c5d560e72282211cd117562ea865eab0315bc2ae847eaaff20741f6557d84724f9c427557ba43221b432f484d8b160e54426482189f6208431c54418ca20214a20557985da07eaabbc531150d1a46348869b0bf555d61f283e10a3d55ce0f181e10529555e34f858f095e14e41f8955709d216f491f55718b361cfc0cd85790f2955be129829a8d330f7c1f184788d1f1a6434785faaadb1c2438685faaad70ef42d78179039d55a62f585df0e31559e22f84590c8647f2ab2c3bd02ce072aab1c5af02d20732ab0c499107b1e3c41e555f8b5e05a40e7555d877a05dc0e5555b8d3e1202aacd1e30b71555e334840908ad55562b385610a41554e0e19551a40e16e2aa7c53b2a8d2d362cd859d169954fe87e8f7b083e445aa74c73d29d154ee1cd8758a173164ca9d50a19e7e42e411990a085bb472416e429d8b2654fa14cc29d06be0a62aa6c143264954961c99524aa971a7c23c554989521ea2a74d4e90e9d551e0a184eaaa8b0394085554382da065aaa0c587232554fe0a0953aaa7b035c8e6553b873645aaa9cc0d7036954de2d5853f0b8d547e2c2951e8433193c10c42db8e020b6aa9ac4b7024554ce1c6931caa630e3c3b59468aa5f0e3c3b583d0aa3b16a41d987252a3954b603e821689a3134444e552b8d5e54a61d985a90ec5549e1a39284aa4b05040d955238c4207f280dc7252035530609294c0aa430edc8ba551f8ed647aaa8ec1550eca45e40e2518981ca4622a8dc081042d546631081faaa2f0e24a34547d8b0251f21e7c38d079d54560fd86250c421d72a89c0d723bd5446081915caa1f0ae40f482d8aa1b228ca6a550b873606daa4dc7012935134641a84d0aa13083c94f46938d3a1a4c2fd5507813a044aa82c3a70ec153562d294d4a63b0ed498e550387021c043a65501872e03540d98135027e025c94494cea9630e64a5854ff8b06171aa7bc0d129ed53f62d383b329a953ee8ce832ea9f31abc3b154f7818a00aaa7ac2bd05f153ce06c86a7297553c62b0847ea9df11a423f94ed88f653ae30f83fca9d31e7c44f54e78e3e053c19754e589da159c23f54e381b2044aa4dc38129361d323e3c7f90f8d538629f85cca9631614a5854df80fa0a6aa69c39729a553764518762a9b712cc09154d9841e03cc14a54b18ece52c2a6bc7670b9953563568762a9a7) (ReplayFast.packedGroup 6 0xdac1b083670c2a14d49cf829f066635f66be8df11b36364c7628ebf1d6a0a1c18984ff185d366e70e84951b3636a427e8313185e1ae464e4d7d9afa376c24a8de4903b09b440e55c3801e56de02280049dc7069c0d48ee2ab57069c0d485f30bea00aaad4c66d2b4f1a8c07153b18c8e1b0a3e9d3b10f31183e30782d50fa503ae0758796ab470114051559d834e06a40f0808500554e5e2229396928b49d40f847a7844a023a103c1a7035225120a8c2eb09d903ae0ec87a70d8a082410380eb0bb205443bd558f8a9214fc206558ba61e4852ac0c5a90385519e21295a2a723003c0824a219442560297cc07d0209288651092f92721515676a92df1cc5501e2bf83870e9d4f9e1158e6ea2ff45fc1e2539186d60d84002807d052e01cc96dc1a52037044c0804a99970e03a458e4a9394ae123c538c48d1d7d2966042940694af15bc2b2855d0ad6365c6d2848b1b25288697c836b06c2001414d8a2100ee043496d8a5714a20ab43518a4094af15bc2b2855d0ad606941538a1d14fe03a435c8da494434be40028a211a36043496d822b1b1239bc2478e6294430dac97c8361053600142b2855d06ce15ac0d2807500f2025c0c6809b25b6171c28f93e70c2a4e7c1998a212b2a294c52b849f08023ac2510ca2114b229c45498a992722406a9f3c077266738541168df0a5f31b8c71552e78456091473452db834a285c2b7836b0aca0d842ae856b053628b40748d971b4a565424580851b2549e690b959d056949461408b6ea49b0a0c99992de914b2294099466f8c2a19ba77ac4fd24d138ee02086111c76519a729cef51ca610742198eb49deb3a5475084271d39394e7298eb89dc717942f3802a9cff56ac6fd4e5388363b8a71dd1db07d9375690b860527cd3616211842f1d292076024958a800b2074002856f0aba07846a6847a9a7f1b9c33648519bd608d46fa481d90a2207269cc4472891258e2b785650aba15ac6b1825f26e5207669c836b2b8a3824002958106c20a5469f89632b2a355c6b0803904be35cc90b87d10faa1e9440e8d85274e563a6c2d5ad1b26012c98793689ae7367c1408e689ac338bc1408d849aaf19ec97c49639a7e0d841b582951a720d64ae2826f000a355c2f7896304be38ec9b492569aaf001492b8d4d834e06a41ef804b005534fe1b0836b052a34e4ae280051ac6356c6a68d5704420a041f081a7035234fc4a3802a9a7f15bc2ae804b08f534e64288e091a6712346c04d2f891a363a428c35906d6571413780050ade15746aa8d0b1a5e11ecac1804b1bd6097c4284d2fab02001430a95b70dc249e492b4d0b86d60d84926494583be01240154851834e06a44a18945005500161b5836103520694ae580051d62214476a8d0b052e0414693c4951b2d344e1688b709a17342cae58d390c8a21441b5836104364b6c14d4851800a34ccac08d0b2b9634e430a86e110a208ac9018e6290a3344cac0867b1a16572c69c86e10c7e1b0c0028d331d62018c428836b06c2349c14a95a71cc5349eac08d0b2b9634e437086152b9a495a689d5cb1a1634e4ac08417011521460d381a91a26488492447eda5ee35ca002d5811a16572c69c80050a6a34bc2458d3e811718543f64005ab02342cae58d390c2a15bc0d385650aba15ac0d48851082e10942188d631d2a48849b9823704be00140458ebf0fdb1b84928408b8352069436b9599056a4b9c6c94005805e1fa43f687a30f360304002808a90a3560468595cb1a7218544288d631a4e08ac6ad92030dc2122c6b94d27834e06a46938d57244249242458d73091a56a46a64d2780c6560430a8033011e1e648f494171ac2122c6b986e12b9a356c246863d2b1a3532428c8511baa08dc1ac836b03ce09bc0d381a9128625145ba8d2724ad375668595cb1a7256042b785650aba15acae29373005e18542458e4d0dc2495cae6945490a300bc68595cb1a7215bc0d3855d0352097c73f879724b63bd4ae1856f0aca15742b593731c66018ca2a92ed25f637544288e52a8ab018cac295ce9deb097c01795811a16572c69c86150482515477a848b2b8a393437092572b9a573e717848d0c7a56346c255cd87be18fc0d381a903c200ac1f9866a9deb097c2b781a70aba06a477a5455ab9615bc0d3855d0352018c77ad5c31c7539fe68595cb1a723bd4031806100be397c6ed92ed1cfe09040494ef5805e023269cc56f034e15740d48d6f1a72097ca2a4d399ade34e47678eb90ade069c2ae81a91dea5156ae18e449deb018c212802f0352069411b848b011e515477a87990ba21e8cad68d9f2b1a04141498e68ab97342cae58e149d97573474e84311d95573621a843b1d31572e2b7855d243611eaae0d39f0a4156460b78194a873398c2188e5aa67f018499f92dea6133b542188ea6a58f1b8497e526b892a3622926c2972b21492601780351ac1480e322866c9a57131c4104a7b9bf6107c7014a4b9a56292c52282a514f5292e15182ab149534ae5208d2b14b53e8690186a89a570ac45284d1fa49a0302689c033005e355a687c06324d64c22685d2491a26105c0d381a91a5648847d08d0b1a3e34cc12f8039047250e421187d11a5e1e94a2495ad1a1d3e860d481a71a2634ac9109249082e091421e842b1ace3e848128eb1287251243ea8d970f365172924cd13034e)))) (q (q (ReplayFast.packedGroup 6 0x29c670e92df1be1216e1f691db03e107b693a8d52805b07b40168e031c12204e2458e1c805b0074016864525ee3862016c02d03da386400e8535001e397c7378d0b24d500b60f68e19003a081c4098535040600b40078d0b14ae0184101808f0f2e1b1496f8a7128a9204e007800500a229ea0f6c00f000a00740f692f100c2190c027804d00a200b400a800f002e386430a82071d96204c42d8db11443023c3cc91e9282d216e0288ecb00c200b410393510f321e5c8f486c525be0fb402782071c32174430882091c9a206e13d92a490273b2c03082071c3236ec71b9351267e510c3cb8ea71d561b1433d85fb0de63ab431d885b2b1a363a0f6c01d001e001402788131be2348c028802d040e350c5108d5501261e648f4921903da39ec9ec8e3283db003c0028051009a013c2b5855d09d600b40f6881b1c6d07b61038e191aa607b4a0c82571d563abc37392dc9aab3a7471f8e850c22516a6a9c61127fd28862b5800f1c3215949768535144214848fc4d43801e00140268dac9a47003c9784813801e4cf400ece19003a204c70a843d086e3552432c1df009e00aa409ce15003a38644098865006a3552432c01d1026378c4098d77040e348c6a1805b00fe21947314d439a46204c7318061040e18c4ac688659b2e4af44324d23840e35dc00e88131c32366c6a38085011e348cabf93471da9348e02e8d96902735dc00e82071bea354c0078051009a013c6da86df1ba255fc73986031a8e4d1c99a8e4d1b9218b4a2d8f071d1a39a49a393a510263c046a18d229ce738dc3028ea70c56351c3304dd18dbe0144027804d07c2081c70c8e731c6e36ec6c7860500ba023c3cc879b243221cc0f9866105aa18b43158eab1d5a37447534e73840e493c734c81f0f3a024a6e8c67b0de6187493d4db5840e024c00e8d53009e013402880151bea35dc103879b10e639a4762879b10e61e648f483e1040e386472d8dd11b6a1b7c33d8649274a4cd4739862d0c3a39dc37985fa9d8b081c3cd8873289939a671b8e2f0c061b7c31886609aa737d46bb83e1003a081c70c81a70352567423a8e691d8a023c3cc879723d21b149278e371cb6077c432802b00fe354a762c1a70352016c030802b03be38ba734c01d1bea35dc1f0959d040e39a470c8475040e1e643cd91e910e6493ca268e5a9cd3023c72bc0611be137d600e8de51c3135de00e8e191aee379601a84751bf5378e6aa8e189aef35dc1038e191d62018c0478d9b8f3247a4a138d549aef081c6bb8799260d35de8f48d77249e37ea6bbc4751c31356e30193b49aab11d474c4d5388ea363a00ecd9b003a352e002836b06c201f414b901a803b007470c867b000a366c03d807d1a96081c6a98d551ab63ae47348de310a64ec477c4d5b9a96366c6a982071ab635bea2987e09ab7081c6a58d9b003a354c6aa8e190cf6001403d807d2762356c72f8ddb259a3b126adc0051b3601ec03e805b040e379436f8e631bbe214c76f4d55800a01f402d827b01e6356c75c8e5f1aaa120a6adc00500b6356c6b78e69005e18f4a084d5b800a016c6ad86df14713556002805b0fc21e6c047802f1aa9356e6b38e63005e4af42414d53a8ce3b3c2158eb0803b00146cd807b00fa352c02d82070d964b6c00e8e5723f609ec6fa8207000a016c6a58d9b00fa01ec3658e5725ce35bc6ad8d530c5e120c37986c51aee21ac3008660a5cf001402d8207005e023c3cb86c5000a366c03e805b1c2a120c6f8401d800a007400f86911c314b6e36582070c8e379475c8d631cbe376c7588ec5005e10f495e92cc9bcb081c6a9802f25b637947348de310a63be296dc42b2865354e6b78d531ab635e42158852a3f7366c80dc08925b5395e75c8d631d6200bc21e94329c8b18f442d4df5885637962128ece9b3702246cd4d4b800a0224103807f1a9537467348e6f268e396a075cd971bbe359c7318dd1005e029c14080ea9ba350bc6aa4da9a3f61d3a6cdc2071a97043451d4d3f9cc60a046cb42079c3234fc10392e71a96207400280851a7e081c6a5881d000a4b9c03e82451b3e3ae42468ece9a97091411b8e44840f081c68d4d3f9a96081c69f881d1a360014040808300f614d49f38d9b092a08ac72f4d9b845636226a5cd3f103a0014103836b06c206946a586430c8a18fc04382972035352e69f881d000a003c9f486150d4619b240ec04f103934fe10395850c8a34fc6958d4a9a7f081cac282370c8a395c695c6151a7d28861b5836126b2537c97d48518eee1d62423c16f03252076310826d03f9081e4238df100ee081c002881d10a1211e10382291be90d9e3209318840f15942b58187031a06046cd820703c24bec6a6852106ce211c44a8e531ba2380c7078dad1bf6388c0368d2a908f07846a68181031a061c0d381a9082e027c987802b26060f841808dd11c0636b40368dfb1c1e13f4423436786d60d840d286150c8a4c0c10d83470cda14d43388a2101424a2c14d4207830206342b2856b06ce081c30a844d2b824de2103cd9b06ce0f84103958286cf366c1b38d7da39e19be083800486cf366c99983670142027c9878615034606a4ad4800486cf18540c085650ad6063428f836b06c20d9c9cf83331b520274987866f0dc20a546be4da9ab6e028a6cdc181031a026c039807700f24ccc2b2856b0a3e) (ReplayFast.packedGroup 6 0x22526b3c057254d358ea7e923122dd35861dc955e9aab0ecc3b04d53870e15fc3dd9181035a53048c74d4f872a052438782f89a971684a434d438b5245f445181c1061e1d8269fc59b0b7134ce06a95249a5f035caa64d278b2e15e42dc4d1b9ada35ac2b84d0b86a609c25a0c393036d2a66053803711492a4e2ce873f0b7648cc42b86ab22fa173c07281c294f70eb45a04a718ed247c252bc5ad0eda172a510c5b912c748c43b0450b8a56142a4abc167077a0ca24a4c297053602bca5a48c58afe06ba461c6a304e922fe2c881b890ef1a9c3ad48658e4a334a238c04f04da0802236c46d08e215c242dc61d2b7d204e01a860310ed1f862cf84a92ac21422241c06109051a5e310826b03f919be22993388adf3c4c1108f108abb069c0d4886486c3144c3994207a6ba0822045c07b02f500b603d8104803b007468d802d011601cc33740eb9bf6383c20d8e02811700b410380972b86069c0d4808b00560f842b7408b86c20784ab989471be20a046c0402dab86081c0d381a9011600b40f088bf005500b60458005034a4a2c04580052b86386452b81a906d6069c1b08295005a358446188c5005500b6103802d082e3864ae1808b000a11d40d481a301c6095c07581a70fc21e1c1f0844d1d423a6401586df11ad022e04d802d840e00b42ae800506c201dc1b58073052a28b404580791ae628d469f842308723ad2045c55d040e3864045800500e60d8403b836b052a5654516455dab8600b470c85650ad6295c23a8697261e01e403b807300ea147c05587e11ca618fc2ae47e18352068c0718257040e1e1c5104697ab861a5c05147878c22216a34bd5c31c3206a40d180e30d2e03ac03c807700e6204c2ae40998c2201043c3402d929200b403c844b2b86562a016c01d1a3600b47018e09091a35f46c0402dab8600b404c82071c320dac1b081a500ee01cc14a87e11cbe3ac46c9933705021b7c3ee8a990fd6361415a861f08ea095c0fe89628fc301cc6c08207013200b41b0807706d601cc14a807500b6069454c83d9040e386420e84231d32398c6ef861f24c211d40ec933709c2359c3ed937f1b7d00b60168e14813300b43f0894908a2570c04c8eb91d9e255c2468d7d1b3d255e039848d1b3d02661038957013229c252bc1a30352295a538ce19034606a492b8a5784da038a4abd257082e081c70c836b034615941b0856b0352026407182570d2e255c03b807300ea157414a93b10a4e02ac302885b14433a546978e9892af068c0d480e304ae069c98789570056295c301885b1442409252bce9914431b7c46d4957a39e255a42dc04110b5255e0f088131526295c6a18eb081330264ae481a70352255c4aa802a8f0f4e9416a87868fc3007468d8a21082e00b41038e1908a229c402287e101d63ae472f8e951d62041c9378d9294e3081c002809914751f861038e1906d60d8402280eb020e026414a87e11a6634fa510ce19129201dc002804501d619bc2b7ce091a66380a016c01d005a115468d402d805a19ca2aeca210ade15942ae856b1daa3afc2468da494430dac1b0829714e1252600e8d1a8fdb010430881f08fc3069c0d48947129200aa075c1a30352569a016ce190dce38aa00ece1906d6069c1b081a90112007401680eb0fda1f840f086451a16288453d83df08ea00ac03e829b021a29c2685c4172b691f8670c801d01d6105c04580eb0fda568470c80eb0fda28841b58361052e0074044820714f611d4975800500b629c4086807b1a4e1f843cd8d0b005e00c46a74d27a5be51542128e5e9a173ba421295af1bb529c60d281011526295c24a8eb094433afc2128ed48fdb00b400e8e1906d60d841f0959d0fda001403f829514e256541b0836b052a02240868a5c8fdb03ac20b8e1908ea0f84016959d06d6069c1b081a90fda01fca249439261200ac14b828312f91fb670c83e1005a567400e836b06c20a5453880eb1c3211d49848e090862123c6c740eb81d61fb4701481386d60d8492940eb81d600b41038e1907c2567423a8d0b1026395c6fd83e12b3a06a40d3802b03be288401a808f0f3247a4ac685d107d9204e1f0802d2b3a204c030805d1b11204e1b083e1005a56741b582950352069c685802b03be56ac075801d1c3211d4321820725ea204a685c0eb003a386423a83e1005a5674103836b06c2016c03f829514e220744094a718c864a92409c81314e23a64a2a80352579204e72688131d4d29c651092df0fc21e6c047848f006a363a510ce2f1cb6204e0198a2081d71fb40168207000a204c02d801f1d625674041807f01d5204e92b8005003e00b470c801d01120dac1b08a711026567403f8295021a294c96395949027001402d87ed003a081c70c8d63011600bc04787970d8a204a538d257000a016c3f6801d040e38642228d63005e023c3cb86c50a6a204e02d8ebf25be397c03e8a928fdb00741038e1900c6204c017803114e249246a78d6725d635ac049879724b618e46bc864109161fb2538ce191bca204e6938d0b07fe00b41038a711026295c5498d43892a3b52409ce19103a07840d381a900fa00ac1ef881300c6081c047879923d23a64a0b902494e3018c04787970d8a29c2693c01d0a6a3862691c01f2505342e70c801d0a6a352c2b785650aba15ac6858da5091a3b52685c48b1a4d)) (q (ReplayFast.packedGroup 6 0x55a43984a71877229c28cbc387232d3e8625984b105911e161d486af0b42524218bc167263d04ae1d68725062e352a093c12702561e127a1c61d1f41255eab281671e86255aae9c6212ba5576e1078294abb30b0c1b855d7849a46bc138804f2bab186c0ff55d3809207faae8d17d11464a0c1b29188ab9f185c33685eb0e295736340847cab9753942b39242a32f1eec8c0919705a6463a16dc12f05b557261bf857d025e06b2ae2c57f025e526aae1c80d2b830e841e251bf870e15fc3dd9181237d46261d991889cd30eac73455b98bbe1c528dfc8c5237e1d3aadbc3ad29a956d63dd81aca79f015c9e742d78f7a1fd416b55af8c2e1c52ad5c24910010f361db83cc8ea315fc1c38751118956a613a82712b4f013c9fd55a1a89e1ddaacec04f009a0bd2acacc9f1a0256363928cf0a887510c405558b876e29c2ac2c3a729a9560e14d829700fa4a2aac0c025002e038aabfc5a907660702abcc3950e1e162c3ae556187665602aadc5890902159c278554f872654eaaa3d4c100920bd2a9dc141288a5492a8fc5eb0cd954261c492849ea308c47a85503891e1d8aa80c25301964dd2a5cc6fb297153e630d861705f553ce6b9847ca9e31aac07282988a7314e425794e587e247faa6fc61d0d51532e9638762a993078c0f08296a94b54a41d985a92949530617a945503f952d6039928a8ecb1c943b252738e8e49caa53c4af0a72527e2c483f109d117a62f486a882ef228c0bb94878d5654a20bbc73f075606748be88a32b020c44072880104920a6a0b8c17702e200aaa3cd47301020a52188c3ad0b52355418881c085831d14160547385360a54a33c64b2605487e2c4921e9e4b3cc479282271e45516e00780fea88b5154a2282f4a8af225c3a752838b520ecc8be88a32505515617a862505f139be15e8e6ea8a71f241a8544f8b1e1a7c3ae544d8b1e1d72a21c8a31aa950e602892a2a32b46548c754318b1211e20bcc5af02f2074aa17c79111591dfe3bf8090a72f0ee48ba47518f821d427a1d39706593cde7a18f37047a3d2a9aed35d1e4e40c41199042a857468c1e2542780e601dc14a53d582d6542216fc39105be4f52a0bc5ed0be61afaa02c7690eb53d161148f44a7ff0e1c8cb53e78ede0f4a94dc3b30b524a6ca9453e5875a54329ecc41d1ed94cbe1d9932ea7af0af419451678d72459a9a8c0b926a11d464508750a7ab099c1b853cb912e228c6a553b58abe073a9d8c283211d4e9669482431a754e8e38982f6a72f193c03e821aa6ff1904398529980e64a629b5c5a30766352c0aa929aa6cf4d9c11d822f20394d9e79282231e454d769ae8231045e3cc29aed037048e3c9283cd07920f61b3483b5359824a06529a8c79111894cfe6a988a6a65f093414a91c701ca1aac9979580a67b01dc8f9533785360a54325933380ee4c0a997d1792a514c3e264874ca3ef16846ef41f78d3a07da10cc21923ee085c0408522a6131624a72530786f61d32823c773208d1a3639b8e2c8d1709341ca86a10eba0bb413845d38d1a174c34552fb8eee0e5443b52f787760a6a97ac345108d4bc63518272a46b468491a52e78e1e3a523adc69f0eb54b762d2949ea5b701cc03d8190a59b06140e752c79d1a22ba953c7730ddd4a960b6840b0a454a6e8bc81c0a5073554a3981c0a4eb155c2b38480a4df0794765526b8422471a8fcc3a723f14626a9491892b01495e7158e2d0519494e8c094caa493470446252378aaa53c2919c573232547ee3a3825106e147e644b88a123e3350c74651db82ca4daa8e7c073014546660af94daa13706640c9901b80ea028a638c53b095e31c2789c57f0e9d3c460d382bf23313c1e2bf83871e0e06b276fc541032d03e607c8ede9e0f47048c74f01978e0cec64f4ead83a202bc756414b8e260be209dc13b029600aa74ec5891d393be61f8847c9dd30bec6b984ee9d6b0d941ab836b1d693b7e07b802a9dab179c2f2836506ae094c17c82f700a63b3e09b802a9d970afc0154ec58b120fc473184e8816b02d4057847a9d7f0a5c758829a9d73094c14f4eb5a362426c1b84eb180fa4c0a160c2c106e13abe1ef83e108ad06f60aa81bc8e6b178c2ef87349d5b073c0e88eab80f603fa753c45f26ce115a750c077042d3a761f884789d3307d41394e9587e2151c2774e8d8f260f12742c5472a8d39ee2d181c29cef0e940e14e73872e038413a4e6f877a0dc2734c1550b460702731c56708f1397e37e886083ef0e440fb8e5b849a09c272bc6bb0d7a17ea729cd332a01393639f92329c7f08ac99f4e37885256e2687c4291a1d38ce11c944e9c3b1614a794e0f80824f526fac61127c937c631794049bcb10bc9974de3885e49ba6efc3b129f1142e2cb850a9bb71804ade4dd18c324e5a6e4c4af2a9d36fe01895ae9b77163caad4db58b52529a6d8c393299136b611c94308e8301b49eb4679847e4a6a0cfc039282d046e0cf811a83431d0433c40ad834202b23c0c1dd0f010aee0ee82ba9aab16a46aa4d4b875a352a462c3871189369602094169b3f01bca2b4d9b8c4a55e26cbc57b2a05364e01f93a49b1f0e5ca3c4d8980aa4e8a134c04f04d13616041942a9b0308b499b4be787c22f9a6bec3b9246d35e61c681b688e318842384d7787c256726b9c057279535b61c7951e9ad7164ca9d4895810a) (q (ReplayFast.packedGroup 6 0x1c144418842ad631b5c92656af84c22dc2b56c0d708f95aae18086c525dd49fe017927e8f4f00cc3d356a980c249fe115808e90fb18f493f485d807621f442e56a7885a108487c5031a04a43a47f6c2d51fd93c9e80f9031044a3c9ab52c52b1a4d29465289504ad47225419456a18ace156427455a3acea568a4b1c59b12c55a7e2c484e8a3ab13148ea569d81b209cab4dc76b0eb1460e2c08537230547862bf85b523c2463aae6c0b92b995a669ff92f3a5e60702a5bc2bd068a52dab4bc38b26395a562bc8a10a80b0e3ca025693abea07a481246958c86103233fc6950cfd5a46352870b0eb94a5639f824b252a377a268cd970e021342b47c37f03595a361d88a20862f0d1c18b52e782924b9a742c58d1d0938de0198e369bc708b46f142bf86f20afa0dec3ab0379466609c9198a5bb0ec496e436b8c2e480a1acc36b003a1a041ac827495270ecc54954758b5251d24a4d4c9129153a61bd94e8a9230eb4a4854cf872e533a5cec14f17391ec61eb87b09b5315dc6d4568b875a30a29f6c37927d90b1e0d382c6a9bb166ca6e85b8ad131454b3b564f87c20784b274f619ec210bc7c2568785ee139c17a5685870a1d32b41c5770af2243ab40c383035d597e17c942b86a60cb215fc383057d4db60f0936c90cb219464953eda85606ba861c13727d93d4e30c965e9e8b3d14861822b1ea53d161208f4496bf166c2ce859716bd59fe2709430acfb166c2ce8a28a2ef354c462836522ed59ee42c85baacf30af40bd56778106104ab3ac019001e038ab39c6510bf559c611f82252195595eb2a8f612cae3e12b37c5df082559b61ca875c94a32944456496392c616eaa6ed4dd10ad59ae1ae835305ed59a60308880acb3077cb2c56678a8e1172b32c3a71c990afe1c38c00827b004c15f813d298136b621e8daca75312cc9d45663886e43ea737c1a51cdd59863509578a74b4e9412082451d1104ee09d916aacbf01441fe565d87ca17dc2f687310a4d596e1bc81aeacab5954884841f224559660f18270acaf10747b75655885610dc8785653a85211f2b28cd5b26694fb625b93ecac9f1944348564d82de4f5a0a5c4b90295592e30b861b05ed592630c83fcac8f1c9465c564586f20ddc5654a4f949e297c1518a7eac872d642958b5aac8333e42958ceca13b0e54ab6875c9443166c5104f49861a2e8279dd09d1e92088479d509d846e08ac84e563f8b2211e2b1ed0ab2b0d58ee0a78f38ac73034c01553a9857e4ea2aa8c62128c14fb615f93ec837f1674aa881be89bb35cc27582f309d1136626e84d895f715dc2bc857515f558de3dd81aeac6b0d740914ecf809a3b3ab12d115226a10ac7bc5207857e0bf258dcb4b2c4a2c8a58acb15163542ae1bc837706f62b327edc18703023f6a84fc079213301240514f3da40e070279cc59d2aa2070279bc049239d0bae0c882eb032d088e1118f3d1e72089c11f8f369e7b088c12382311e6d3ce679c82332131088e79e909f044608ec79b509fa18a08947ac4f3da156427c1178f3c964b2c9465c56338dce116ab18c2bf026e048aabbc07b00fa4f5a519ca2d14653b2e8d88ecb06e140e603c811096e70a14140903894a320bc2dd4a45aaee2a32519ca51148a28cc5b9562f8bd6177c3894b2983be079459453a380f601cc0ca4b33943628741538a16917f035c45f4b298bf2179c9d14b1b96362ccc1508b28943328641518a1aac5b16740e1562b8b3a0e94b14c5bb240e070ab13ccb10a6232a2b12c33b1685554e2ce81be94670a845194b258a5632c258bc55702452c565928b1705462c52592c2a7055a2c92a2ac59d074a554a0a5d455029528b65158a41055a28b2b11c5970a0d28ae15182a7145529161508a44a313228c8be824d07764622b10d5c925e639a2b0fc01b001e053238cc5f70bca1c625b1c3a7074a2d8aafacd732a324abc23e42d7825e0b5cae4529da4ba18fc94e4f13870e1eec8c088c51e2602e4afa561da3721d3ab0dc2b92c0137262c68dc883db00d40f656198c42080218acd670402188423c408b862a022aa2dc01128b5585e0c081ceac2b004400780fca52707fc00d85e305910c56010801b01f505661d6872502b24a4c18a548386fe15f4a415613842e3a84040818eac0b164409f96048f0b092c3c25611868e0f4ab07c15502551f1e15c83390b520ec43928155062a1f1c0e2560d867a3302b05c2271ef558262d792d4aba30eecae85607a8f654649578d6728ee556a3abd02f28f654643ab560581ba06d2b01c37b0e9d1bde32686f6abdb177caf64ca187560ecc650560184960df43c555ff8d4639ca360d1cb0cf61b0241fc38d107d57f61cc8370abf7465c3e255f987f20162afbd1ff254213b2afac68104e552161d494848deb1bd438a46f98df212dc16455f387321a9cad491a885b30ae416c54cb874e532aac6d5ef0ec51d96ac68c9e858f1d1416383708beb17bc2fa86be82bb45f4451918882b316843b2400782ba001c0ac4877873221daaf8d5c92382365aaf7c387114e22bc746d1971d1957b62f086c899fb57b467e8c5eabdb1ae43568c5a8d83177c36055eb85860cb2af4c3b92bcf0e2c1e855e58d3e1d5212ec25d100121fe214863d10fd1bce3798730abc7190c2fd4cfd8d6233f2af0c3550659577e25484ce82f30ef40bc55dd8de6) (ReplayFast.packedGroup 6 0x19661418b86841b131427d8ce282a319640a8820d082e0db41ad856306c634746b996cd0c8a18fc33987e3295a0a5c75681011c0e360c69a848d1a21360e2128e0a9a3b05441068e07173b347420f8dfe946315b42ad847b103a11e2461c8c31a623acc21d8eb69187230c69a84211a6d230e21284291d991f8e2b6855b0fc635cc23d47e386da0d6c46146599c2e08340a88657a4ca34d42158eb282a3083402481512baa4f3c32b96dd1d75195e0a893cf009257541068231adba372a0a8c20d02a25b7432b83630cb201cc00f874506b61d0c1b48e17031a062430d83cb05f21c4c2a287371d9228c46c141518cb201dc1f384170c4e5b340a88b9d285201cc03a82310fc52e7673284211cce06345ce47e3882e0d8c1b6829506d235fc6cc84210846367470b818d273e14ec31f83290fc508c60a886592d9a025c1f3836300ee01d41b4848d1bc2125476c863f1c2e08c473e4151841a1964b6680731d6636540a88ebb0c7e123c7604a318e8e1d140ef8e170c3617ec31f84951c3d054632c8075041a377403b8e61012e0d8c1b482311d0206340a84231866a08c4185832914612e761ad83691cce39740c48b9c9cfb0d6c1b48151031a062473e8b9da59e0be20a8c20d082e156c2b496d92dd250a41ea81508fc72e746c58d8d0fc636aa5cecb9d1cb239e47388505061e0a146174b9d892a3a3c78487e3845214145ce46598092083432c83df0bca17b40ff841706b60da432b96dd0fc64b1475d8dcb9d461064768465986b60da47778dcb0cb24f3a777c4170092028c7778021041a0d6c1b481df0cae06240c68f4929ee51140fc4f498ada156c23d4eef80920da42b481df0056137c6e5c4170092028c106836d06b6195c6b994ad0ce6372c7778eb3084e3b42777c43908423aea6e5ceb72db63b9232bc6571b963adc20c8ecc9b9710b420d8eb28caf3a5c74d84211d3d137e0c18189024508361068dff082e083426f86572e06427c1f083ff0e8e0db42b6836f06b6158c1b1855b06d215a40ef8d730c4e4f3cb6685251cbe1bdc3248149295a471c32c84ed07aa5b7c21c86df2dde399c6e0c22d05062e3232cd2cf0fc5137e106970109be3a8c2fed70103be189c72f8e6b1ae608ac6e544df841a105c21e843f09be09140ef8e9b0c4e5b3472f86491cca3b64b6686292dee018443586c507fe5bca26fc20d07c2105c3a3856d06de158c2ad81df0bfa196472f86f71cca3a6c1b18369279e50a4b6b82ed09be0cac7438f491ddd195e10697011a7634b46b98dc10cb217fc32b8d3d0d462f226e0c1df041a34b43138e5f1a4a5b343248d410ac60f842ad87470ada0dbc37b8d492e0234ec69a8417285212f4b668629279e0b2c21c86d31a6e137c6a286f10e0a220c436822d0cbd0836b818437041a105c219842f1b8234d25c2cd411a4a0db41b18297045a2e126e0c1df0e8a1d1c1f085fb0c52397c7668183031206349be8e651bc2370474184f5045a4ae23f1c1890bbb063417c420dae0610cc21b84170c4a18842ef860307ae0bfc9fa805b0106021403c8d191a4a34dc69e8d451a2218c49438d410cee0a1c10696f91a9108360ec86f1062617743f1820c824f049c2ee5705850a2f72b81ce172e03077c30d8d50970b0a0c5c25673806a493a72fc7470e8a0f84b39468790f2397c34347398916387a193c7450c9e0c9c39c56ff8e8a193c39756f98e8a5be2b7ec6df1a695bee69a84391a6d5be632685130e5d5146b66944b2dae10f4a28544badf210f4a2556f99d66192476c96f78daa197ab7ac0612de7360496f8ed91d6651246cc56e780fe03fa9a1c66126865aa2988c79724b64c4443e55e38e8e0db41b182951b421b2424686491d754a1e3a3836d06c61924a2482950d913c0e368924c9b975b343248ef704ae018492686d71da111ce239887c9aa31d1c3a283e12bc521d601780311aa1218e43a9286812b5b3431383df0e8e15b41b785630ab6077c37b8649012a3c24366908c812b5b3432483e72de63bf473885ff00c2025420b843f28525bbcb7384df1b96218c78156f38d9a1b4c7694c4d805e023a624cc4d0d5a3122b78c4df0e255bbe75b8e9f1dd61924b6655b18bfe56c2b76c35b06c61d0c1e58770add75bac69b8eb7083e3a7ab75d6eb1a5a10a474b56eb883610d4698537f8e8a4dfab71d6e31d3e10bc76656e99d0e109c74044e389c61c4a709ce130872382ab73c6271b115b1e43586c52d8d5b9628a946aadc710cc6ff56e1984231841518cc2adbf0db41b1829706d20cac7708e651d063b64186828318655b76b6e8423085e3a5ab6eceb3083a3a6ab6dc4231d995b66b6c841d084e3a7ab6cceb708663a5ab6bc6011db51f9e15a87e70fd61b144378d9f0cbe180473a56d58b8e1cdab69c6490d915b462ef872ead9f191c36456cd8e8e1d140ef83df0c4e17eab65c607098a0fa2b64d22d28a23b62b63cdf31b02360ab62ce671b023672b4dc38f2d355b0e116806f040d5b0613081f080cf019c1168281040d426603b9098ad7f190c33842078c62081ab5ecf25047e08cc80e56bb9a7e48f4ae056b98d5e3932b5bc6a30dd55ad61c286831b51203e406880f2d671eec8c0882f112322448c755a78b5a0ee40e74027a75212cc013802909e2048c312923f0de9210e17695a68baf4f2427e85d70a66))))) (q (q (q (ReplayFast.packedGroup 6 0x5440308503011e1e6c43994508e0728c40d08d7304ae5b34313815103be34c4b808e5f0c9234ec69286df1a8208b452c8888812b068451896cd0c4e0f7c3a3856d06de158c1b1855b06d2077c04a8d311a525c0472f86f70c9234ec692832b0ca735241868b84812b068451896cd012a19447034095834228c46b982572d9a02542fe8ebb1d02398431f824100c25ac4760409583420a1c51896cd0c52054432a93a5012a20743298d651d02398401786df2572018444082831d8e191c760465394625b340a886491a8e5b2204aca311ae6095cb668ebd1d1639b4324809500c2493477e427d8dbe2eba0d0ca3103425b343228e1704fa28c40d0874707be1d14313927b050e09142458efd103a044c51d427d8e8e28c41ef87450c4e35fc0d0ca312d9a068413e96fd0dae34ec31f8d4084fb0684365828714625b340a886df0dae09f477b8efd1572190440e87031e1200bc68784a31dd6113c92a942884fb28c4b66862902a218fc7798e6b103a35c401792c3257106860a88a312d9a06843298063050e1c1431f86471de639ac77d881d045609f404787970d8a496c977887d0e771c945e8470589860a1c51886271ae605443a3874503be08ac2458efd1dee25743518bae8ca734ec31f8a8283430684541865507fe28c4b668653050e0544031824509861c14047802f0e06207475147058f2e5aac9884703891635d2261c48b1ce1068632a828714625b340a886470342018c12284c31cda207413e9432898728c412280632d9a191c143850302a2130cb5445038caa28c43138151006209f440e908d1b8e220466d8e8a898705449f1427d9462189c0a8802f10ea336c5d941a194625b3432386ab07b20a1c31493cf059635cc12b862702a21cec6848d251a920764116806f110234a41768cdb1a8a34543788ddb0c021f9c436886b04fa220c430925b0e061c1443e857b0986140c24281a10fdd0a1e51896cd0c4e077c3408a3914a60a1c69d86d91a32214c6984d199a760db41b18e5f0c9234943748d41052e3702429ca311ae61a041b6835b04ea05441ef86272d9a28e452982871a761b642ff8d7b015e0ffc6d38d251abe08b4b61864704f635244298d1901b23aaa6d3ca39050e28c431383df0e8e1d146bfd27b150535ee69d87470e8a34440338d250ca249ec6bd8d30850f294c5188d730d020db41ad82752d9a054473982870c96369c93286cb1afe365475d8e610bfe019a6bfc287146235cc340836d06b609d46d392650d965b34323864b14a618a40a8848d1b1636ac6d091d100de17fc330885310d635fc362925b030618e4b624287946235cc340836d06b609d41438da71af53cde06c8d729b4f28c49e7805707be0da42b481df1b4d0a1e5188d730d020db41ad82751ce60a1c7604e73946235cc22380d9213d0a1e3408a311ae60db41ad827514620a1c22393cf00ae0f7c1b4856903be123c6ca8da780e6041c057928b2442476c7678122850f28c46b980d9213e0a1a529ca311ae61a041b6835b04ea28e4b6697010c7e357c22980d91e6e294c6bdc48d0916369a6afcd311507122c6a04a398d0250745418a38976735c46ae8d7b2cd2357a541ca312d9a2a0cb8086490dd12a0e5188d7306da0d6c13a96cd02a22a0c31f86450cd2036451a8ab9091608ac7304ab9845639c2541ca311ae60db41ad827501720224b6681510e86117437486470d7a39cc06c8a83048a2ae45c38bb3176a15fc1c381af285e4b72541c5630ad21474044845d1dca3aec77d84fb150528e6a0e80890d0228c46b982572d9a28e42fe86dd2dae1174b6356d78c7e190432296d71e06122c7304f0380c208ac78156d78ac615a428e8ec11e123bac738822b09f62efab63ca310c4e05442b6855b0ad250a45d7847f274a210cb3fccdb267528e636c8a311ae659fc1228a38acff28c434096d91ae5578e66d84eca83b507436c8a31048a578c6b9868106da0d6cb3f8274a83b28c46b9868106da0d6c13a95e32d9a5b5c325941d089e39ac36e822b2cfd578e51896cd2dae192ca0e844f0d0218a46b981510ada158c1b1855b0d961af423f80d91d5a0404af185ff2d8e091433056d986da0d6c13a56d794625074221844f0d0235cc1b6835b04ea1ba436e967f048a5112b3fca311ae628e606c8a38a88b3aec2458ef6a83b1a0451896cd1ae605442b6855b08fe0364a0e97010c921ba4b3f541da83a5112b3fc6dd1509511670f848b1c0d507651894290ada1a04b3f96cd02a218fc3258e171be636bc2ff8031268708cc31886df2685504614192b8a13348347364d1d84863a1a098d6cb23d221b40984a53850e3b0214fce8106c60da432086451d8e3474730428780921aac0a8836d06c642648e78e611b2a0a7c1438a52a7270a0c2414a5984f60a0c52c8d24a66b1aac35c920d052e2e1a95cc22b00c25042943c22d1be549963a3836d06c61afc081864b052947466d0822d1b1525764ae8bc89ddf493c8e88eeea4ab2ec42a18bc6a3a73bcc9c9908c9ddf18bc36c933492bb19a44ae4ec980760fb2751c48b1df925764ae85fa9d1f13ec8e988209cfb08b41218e589cf313ec73c4de189221ea26e5c7450c9e0c8c3984d9d8e861dba68ec32b045e495266dc053283908362b4855b09d2158c1ff851d1dfe3a94773820d21191f8e35886b919b5) (ReplayFast.packedGroup 6 0x1b1a26fc6091d910b8e3f7907720d2108c82d41d7908a2c8a013c107030206340508027241a061c9b180450a4618e40eb80ab01622eb466682391fca132426390870d8e413a058c0b11ffa13fc83241d7a6c6148c03b8187012a50a440e855d04d20f5410e86e900d2333c66682e3016241743699060816313f427d900680d301a47ee84c51fcd01a626484c720a5009e050810703ae483431c84bd004e075c058936303020284906810705c6148c0348ffd27064192034c4bd05e2208403680691f4d0bc62468fb885c73ffc82c906920e601b441040b183ae14cc03b8107008a064c17181e123b655940588217077e51ca171c0a103ae14cc0c9920b241a009c25e807703c2041c02282e3163a031c015816102c62e6c5d6936b17690b8e17184df20ba3ed4178908889bf090c81e8fad208a0bc6034882085c741dc121904083af14cc08380450306137a013c5330142041c022802705c6214c0c1818d0a760bc444a80a520b241ac1ec81d71fc23ffc81f803d24960454036889885c7028408382e30306214a171c02703ae14cc25e80a1020e0114171886f031a14ec1788895014a031482e83d9083221d403690431fca0b3c01e8115114921d60f38fd92016403411a82cf259e11d417d96af202d21be050886e85c7041c0508423085e0b8c429853b259e21f2171c53300ee0784083804505c6137e06382f180ee078401584b309be4e3c1ae836505860a6c10b42e3818e46cc99d40278a66028403b81e1020e011401382e310ea108c2178f3705e2220431284ef0a7621f644a904885c7009c2998045204a3cdc43e818303020b8a43ec0a11e6e01dc0f0804511021894277853b112a416420e904a804f41ac050810710ea009c79b82f1830201140c1853305c713bc9fd82e305e20364a6040278a6601dc0f080451102189c31284ef031a01dc02281e11102177c10d86270a66009c43e488183fa07fc9d494f690fb01dc0f0810710fa0934a7b829b096658d243ec077008a07f495785df1daa4bdc9994027808a01dc299855d032614ec04a864b2666086c9e883bb0bc6009c2ab938f018a21f2013c045012a01dc2ae864b27a217842f1933304360eec29981930a76078401394f710fb4abc397941490eb02ac29d887c8a6712f4050807703c2041c0228189030e48140a480c503f221d4055902509ea14cc43ed20d1135211632d8b648a67409c80f902904861b7c29988450cc921d60c380a10e062ec4050818910df041c429d20d0c721fbe3f7906b084e41623f7c439084241723f3c5810b8d1c161e983cb071e1dba381c239046a410a37bc23521cd197611c8e168c73416c7d9848d20d1177630282391be1140e5e38cfb0cb6335a1f7c04107dd10262c2969a850f015c04a8d77288109f642c916e82a33ea46ec40959c1628c49e7835b06d202542818151259e13842ee41a181b2043a0a8c1a114625b3437b82870c9e39f40a88a310a060a1cb668647034219546b983f1268a09f2143ca312d9a05442b18569050e18e45e08bb10812147231cc2870a0628c40d086f72d9a05442b185691cfa194428e83f119a517f61c391a5280d0a1e14384f50c7217f2143c1a10dee0a1c7738d1d0dbe19745e48eeb0dc63bc237bc503012a28c4313855b0ad20f54af1465d89ea18e42fe848b1d6d18e604a8a31088e4df22fece0709f6389a281c1a10caa02545188d7304ae5b3431383df02a21d1c3a285630ad21494930850324f6193c36f93450a3a18e45e68bbf0bfa1ae444446398ac628c431380950a4a49842b496cd0a06193c28e81a10e8e0f7c3a2927b0dbe35cc32a934519e6090c2fe848b1d023adc76384ff030237722fecec11e1213ec77545039462068432a8d730a061b7c9a28bc9146206842818627012a149411684c31cc1140e5188627012a49840d082871ae6140c7738e670d461b7c1168bc88a07158c5188627012a149493085692d9a191c28e81a1050e35cc1b183690a0618e42fe8cdb06561b7c73e8bc917822e845e886a30e4a4232281c5631462189c04a852524c215a4b6686470a3a068414386291ae605443a287430e26140a31cc5631462189c04a852524c215a428e81a1050e35cc3a2874309921c4c31c45fd9b7a371c6e785fd1b6d18e67618eff1e1a39d42fec6a30dbe13ec1168bbe8a0717f477f86a30a0517f630086df0a061974351886b1d7a39b4846925b00de18e2281c6df176e33841168e791cc1068604a8a310342114c70b41a1812a5c0c1438a312d9a4f3c6b9815106c60da4a1481a10a063af475d8e810d4618fc32086451d823b1c1958e610dae0c346484503829212f4165835b0ac60da42b482f9259e140c32086730a3a1a8c8e98dc71d1e3b9a281ce891b8a3b942818e6b0c9e3a3c77d450384524c542458efb0c8e3bda0d0ca3128520254313856907aa336c0c6933a812b28c431381a1012a336c38185030bfa28c4b66862902a23aec6de863f0c8a00c476094111cc1140e3818a310c4e025466d93cf05da0684b6686291ae6095c1ef81510e8e1d142818ec31b7a180401882450dbe4d0ca258e6110de21cc93d87eb0f363b0415a95991b7e09ec6ca8ddd064254b2281c1df1462189c72f8df314625b3436f93cf0e06077c3138e5f048a158c1ef855b0e8e15b41b786f7012a0bb40d082870c52)) (q (ReplayFast.packedGroup 6 0x1b224a8d25912a1338637283d0934f0d1c8da49658a52257247dc35d22e9138e27182f491db441c890841f1f0523362aa85268b1b0f7c1f281430b19115e22b94170d960f841f183df119a3f742c8963f08f61b8c88391212282405c31788bb103a4092466d4171e12115c35583e307be402c2cd890b0af2136472685bb069a0ecc1d688591fc6269c3dd81af017211ec2aa918a918309843c348bb8c06010411c93b688af505c1f183df1e12115cb1f8750907f0394a52465d81ea197222bc83f08ae505c35186811e121aac4668eff11da239c45d88a7230215dc3a78385118122ee35595291175233648a890f11e623c42bb8385116b5874a94483f88ae505c37086e30d461a0478486ab0be617b41f083df107e3bfc48a890f11e61b242cd8577070a03d41df849f0e9e23ec44b845b11461d8c1d388f721de072a41fd4171e121a043518457116a1b8c41f88cd11ce15dc4b2874e919b505c22b88b50dc620fc44b88a311da1aac2cd8763074e23324b2c37b070a259222bd4170dc21a8c7848eaf19c2115a877c18107a50c861ab83210529115e3558a0112de0e0c2cd857907c20f7c24f89c908ae14a42dc94dd10b2239c1d887bb130606bc07a90538172043a757c579282e1b843718f090d560f841ef8ce1140224f41d994dd0a525a9c75789c893db06ac8058fe32a521364453896f0f765a02482c90509b227b2821d5a500394106b1b8858a07f0254138501787c20f7c8839121083a45027f1cfe311e140361c18263035d402e50084d91229333e04a836d06b609c2444cccf07c20f7c825888920b1236e25188da9327243cae48992a00323d426c89829fcf15e42ba88fe9fc7136449e48d191b612944684b8587c20f7c5c2953f083a10ac7af4b8587c20f7c8778b85222d3f761f183df0dc258fa7ecd23d078937062b98dc09f6b02840884fb3825e3bea7d6c9372482260237bc2390ded3e9e2c484f09e5f02549e84f2787c216bc0b4956b2cb93c262c78dc09c130f8c1ef86a31c113bfe1f183df0b22035c23d4efb80d23f8a72dc6a11cb53bc63b4884c9ddf0e6c38a458d8b1a13c2745c3891d153b962c895389dab107c7984ec9a14a08ac7a04ec187c60f7c35380d923b13aae1a483d29d4702840cc4e8fa34606b2745c2bd06860be26bfc3b129b925164a285431afd0bf617e818b05ed3a268f48da49cf3053c739c71f0a45397e25189049c374d9c7934e098b2203842404e0390b246046cb4ddd829e16fa6ecc59b2a09371691885b492bb0f841ef895c9b830f8c1ef954a9af735ec2e687671b6f170c4fa4d7b9af6369e2f685e50cd9343e2c2874307c60f9468747518ea227d26bfc9c909b223ea6bdceaf1abd343e0d28d0e9aef02c48004d758b56147a6afcc91138935261dc92448cd71b2c3354d1d876e498a68cc60b2d81345613087ec9a1f16b42b84a53877e557a51cc55522d528c69ab84ce93975954214843f086a43ca4dfc41b084e3d8a491c4331ee1226e826905b083e3cba3a8c4d9121519761df81d08b87160c26c85c30cba1d442a4865d09b2170c3a885c70b5628e244cc48b211d1d4607585f30bda23ec4df8587139622643a886bf0d5a41ba44cc9cb137e17cc2f683e10d7e1ab4830475181d6272c4df83e307ca22643a88570913316b444d465d89b219742c3890a8cbb22642e6907507c2419c32e84d901d6170c1f183e50ae216b42a4889b9396248c246848b2949226607589c509b2170c32e889b07c20f7c22b86e71132242a34cc5830d3122661f183df2c7d1ce62c1928c8cbb03ac1f083df146237fc7168e071bde382c39c80410dca1b8c70b865d1dde386a3a8c5f30bda1afc3568e1e8b87068c48540eb87c20f7c07544d987c20f7c3a884d901d7226468785c301d6380c20c8a529a1f0f84703841d1a1e385a2e1c94507c60f9464885c10b8615c2648c3e11a1e0b8a4a2c89907c2419c648841b14a6420244cc94507c20f7c6ff9057209237ec210889b209913661ef8ce120961d446708d0f09b2222620e906a89b31d441f08ce11a1e4174219905b1c0e0f7c73f87490bca0f8c2fb88890df61c4c26c859523c22792444c75107c23384687905d086627942a688590f76222446289d501722262687c4171a1317b42f2867099c31d4420b85ed0bca19c4667c3e107be333c8248423209d333e20c842f20b932461f083df20ae10648334bb38bda17943354b85886e4f6244cc3e307be0f942c484f109020494340889927fd2ae61a2964c94b3076c0ee878a94a73824705889b20e928e62f685e507be19b4753495d814211624a2c3df20951d463a889c49137170c2e091a08ea3226c42c88810ea214a42bf89e50b3216e23a8c8810ea122961d383c48ea31d444f248818b06220244dc3df11351d461ef85990ea2216444dc7bb23022314ae694068ea3226c452875113a92296b5289de913715fc2dc83df07c211643a485e50bee1d4444085552aea1c4c4ea83df02fa01a244cd1c1280d22263dd918127fe132c8c748838df60494783488187c60f7c34c847b0d0221f605c8875a492501a3a8c3e307be0f942c484e9286211ec37d868101721d4218ecd2301fd0c6618e831890df018c019894490a71814330484580c249fc40b84de90430e34a4747ef8e1e52da31cc3850d0615dc3a745338096) (q (ReplayFast.packedGroup 6 0x5bc291853b0b1a0f8c4fd83a7005227942cc89d5131e15d41ba85b910ae217c3c985928bcb0d149fc4457802e24dc1f189fb074e00a44f2859908ae54146da88a9115a1e3441789df0bca28842a6854f091a588a2f2c01f0052279429789c48b8727ec01489e507c61664a8288ad105e007c1d38a210a9a15dc4688f0911cd115e4ef801f005227941f189c5192214bc2a588e108ae51542bc8d2f1215115e4fd84570052279400f89c50a5e0f8c1d3849f01d215344c0885710be46243c9896d06ee164e1e28025866a574200fc3e30052279400f895d12ca151c47a858d28aa039447b401f804a007c00b80fd11ed163600b893689b345a4248c23b024a4efa17ec50520b5080628087a881d700a447a89e480532a4c07589c4802f00a400b89e50a8a35ea00bc9fb0b1a1d0c0d280290b1646842d783e30b2615e424882010bda007c00b85f7074e34fc4b782fd1442215c42c83350e5e151c22b88a30f764b741de8167065a45a44c08365024a0a6c07a84d88b1b16343a84593921616362c68028892314a417ecc91138a25744704029805227ea0dfc3bd02ce0d14a0a40298922170c4f28fe71e4e164c0df83bd2316059c2aa890b13ca3f9c0df83e305fa17b42fb872f005225bc19a832d282a0d5438c87590eba1a7c3bb459389221d4226cc0a3031d06fe1f183a705fa06fa248c4d90b86279479383e109220bf482d44919e4e277c2e189e509b227542cc82010aea14ac254907b1c22383424892d289b3170c793854b0bca42e40c4839b0b260a742e183e107be1c646b5875d2c6613622f2c5c31e4e00a42f685e50bee1cbc3b98713212e425422b8993057a0d146d845c39526170c68780eb13912ece07a9564952715246bd458d968217942fb81b71dde16321a7c5a10e7e12a42ba85b510ae228c41b87610ebe141c1a78de093d7370469f49b98eee21da4b7c5791a7e48f411d4945a2fa228c2df8e792a0924f635c94dc922b166c487c4a51b8a377a482c5af0cb923d677f8fe684770de445241ed847607b2478c2371a81236e2d8877689b300a43bb43e3805226e21a6c387036100a61a6951311b624144a289e507c616642dd8857114627ac01488f111ea1364805893d1bbe2a4c80048f5869a3b0401448f191b624144a289e507c616642dd8857114627ac014891511e2377c54988f4920b0d34014894513ca15cc2bb85791b1e3b0448748db869a25bc014894513ca544c76084a312090f8e1a680291d82251401495e912de1dba1a6c34d12de251446d89e4869b27ec014917113d625144f2859b07c60f7c3a8890b0b1e1a9c2bc84810b7602e442c86ad0f7639341a681ae93d725bc4f548fb876a23ea5c2c59b1bbd28061d896b893eb0edc8e349d981aa09ba4b7c0291c1225ba4c1c5291abd23ee1a19414911348ac11a82390442431217ec9d50a56277a118c3b1252906fe22b8a20805317b42f283e10052007c00b85f707be009411888e12a26028422c85290a82151c4c194050e261cbc0fe811101ca0bf40df888926da0c5c22b88fb132727d44c7870113a923ee10083e122964594245913085fb0e2447d82fc837f25144f28fe70052005c0a68993068e06fc0c7499388ae402c6da8936930708c41ef83e111c202846d3845a92df50143a84889877208042f680f505364e6414c8357245e0f2a118c9c504622ecc4444231840208c468486e8837f053c0df8fe2846327144a289e5093e08c2479c3b511db578498e42318d02007447689c5192214a44a289e5280a08c44c180b908ee46842ca896f0aee52bc479496f8a5225bc4878579070641042da498391da27146488529128a2794a0283e307be11ec2b985890b3216d442b885911461eec8c088f31402276496e89832a42264a479c74f280e0e1447948ed938a0f8c1ef963f071a1644648894513ca45ac0c4849f07c20f7c5c286e711d92176304885c9b6f0a2c18c4b9d8ede0f422f9c0951c8638e42628e50863b18ac45d423184020f846db8ed91d6608c424a8d9884630f846db8eb3012a40943a185f30bca156c1ef83e308f21aa423d8231020e2e747d7423187c23acc1008ed90c6a0f7c74d8095204a1d0c2f985e50ab60f8c23c86a90d960d6c2f685f7004a0c74a4786e71da208c445d4db78e8617cc2f2855b07be0f8c23c86a9128a279424f8db71f5f0f7c1f1855b08f21b2c1ad836307a21b9c1f083df1c2e37fc703862f11753abe3c4874e9b6f02542b1855b04020f841f183e51c9e122c9b949ed812a09848124945928a1dac6db495186da40fa4a2c5830b9616ac6db95310bda17dc3978457212d23fe1a3927091ef23dc10083e120b23ebc247906091ef080447b848d09163eda47bcfb104021254837488183160f4a22bc9a313f61c944ef420188ae27942e189f508ae279410094170d330e6c3b3875a8403505c22b89e50d321a8c784820107be0f8c2c1847b2b023abc05c86e30d5623dc44089d90afa27b247bc9451af50806100941708ae279434c86a307be0f8c2c1847b2b021a0475786e31e1235ec35588f7121e245447890ab074e16a43b188a723021d3c2bd894511fd0806a0b845713ca1a6435180170bca1b8c2f685f30d92523c1c482010dc235ec00f85492c224c0c4a84f4b846e088411c8f4a92a322244a84eaf88ae27942f985ed2902) (ReplayFast.packedGroup 6 0x22ee6cc84231b2921be7358e61084639923ecc18d05c51b8e470848306da1d141ad856306c6156c2b48181031a171c70b87d910de1b8c14a859325d214848dd931d0e6d21be73284391ccd1f662b1856926c6148444a47199da23bcc36e82611cd60db41b18da1052a0a045ee919b0dd11aa68cd85938dd21aa438c875917ba164c130848f1b451d662b685630ab615a414095928e331e1c76c97051b311b8e1b6836328920a5c32fc65f0e311aa636f86db1da5197e2b18363020e1d622ffc31d09060c9471680950cbe17fc35486e3204a391c690843d048a2dd2371c7d90dc5213e31788528dc73b447798d3b1d76182c11b86c1884a21ba354c5ff09061d1c3a1861f0d521b8c36094451da11b0636087d98cae08e45ba46c1812a1f622ffc483012a1d1c3a185ff0c3e11d435486cb0dc61b043ecd0251c7a122c72746c184be35c468686791ac917fe04a87870fc617fc7258ef31d7a1b7c33c45ff8fc602541308e471c7a10f412285ff1a8e37c232fc31d064a38b404a86c10cbe1f8c3ec8e4704c23bca3f1c0951a42098469e47d99c5a0c9418e86c10cbe1e1c04a843d0fb2392c3028033268642623ecc787087a091436f80950bfe09849068e31175e019c37494491b0d1e1e4f68ed28cbf1b041ff80950f0e1f648128ed31a6a08e430280330db6197c42747d98f0e025424186c10fb2348411c86df0fc651243748b7c8fc71e1c04a84830d821f646908239241a34441b68363052a494469247d98dbe10f46048a470dd2512408847878d8202543a38e471da23bcc69d86dd0c1608dc01981f10fa221ec3f582b504f64c4cb698ef68e3315b42ad847e8cbf1f3490c86c510da5bd438c862d0cbd1b0624180950e8e1d143a1861f08ea1aa436586e32c9e1b043c390251ad23b64732828307c91e1e1b68363052e1f6411687868fb302546928e311ce236b46ae4787812a18c43c387d91a42393c6ac843d050600bc95c47d98c0a097c3f18d0c8f0f2dd45b7843d05063502360c0951c8e34ec6b88ef71cd63d2c12f87d8890702541b6835b04de11d44a8431d864a385c3a88e2d012a0c748128e9b0472120c76c862b0daa22ec74d96e3086e063469a44839d36025481287470e861b8c4668d35086e1e1c12b86c129be09ec76d8da5102a47a4362886d090623423c3c437012a1e1c81248d19bb61c62466cf4906c61d0c08188d10bce55cc8e5944904ae5b743c3431d8ea238b42b6855b0dbe37fc217831d119a1b8c4de847b11a323449328017008a0da42b480af1fb523460399264919b387c470862b085e1b7c45d431d9c5a1d446ff842f0dbe1d1c46688d1063a4d946a0431d812a0c7469048d18ea237fc46888e1812a37ba468ce2d119a1b7c33c920d1c0d233621786df012a0db41b188cd1c62349411c8baf176a19e43718e61266a39c2466c42f0c061b7c04a836d06c608b45d786e3052e2e1c1418e4f1a8201049a147e3887a00cc9a14759ac2e4a5a3a8c55b0ada11e238ccee11b96399232cc4bd0e2d17ce36d860900820984abe4325802e38b43a3856d0e8a156c19281e10c8a17ec69587188bdb2c745da85f7170d0c9671683250c8615b42ad93011a5611e22e1c36d06c60a5c04a835b04e2170c3a885ed0be63b342188d368be710d42168d348bdb1d642f982610bda196473645f38ad2156c27480951c6217cc1418c448eb315a42ad84e916ea30142f685f28ea302541b6835b04e2393c4788d411dd63b642c9843b16e91c6630c84788b87025472e8ea51a5a38e475482611e050c967168e07064a19cc37286e7031a02542e185ed1c6208ac69045ed844208dc69245c3812a0db41ad827106c60a5c2e18d83176a2e1c5ba86b90b25170e5418d34864b38b419284731c0d16362c68c550d5a31622c6c6b90d6233d2261c7e3189111ce2b485630a3a02541b6835b06c619cc37286e7052e09c423984c31cc911ce239858d0b260a0c5c384011711164e04a8e4f04c23bf22c6c09504420a8472190251caa13ec2108c4688e7025423982211c86393c72a84fb05062f62239cb7508022de2192c5630ad24dfc2c683250a3e381c2c684f526fe0c0432084730b8617b497787db243234ac33994130dca164c38c84191a2a3b4a38cce9b09163aa22f6ce65084a106469283671cb9170ea0985930442399420c8e5c8b27025481284191c7111ce04a8def1be60884239458d8e8a190439744e3812a1d141ad874306d2185c27195ae8abb005c1dd824d057a0a3478881a906b2567401595772bb5115e1b2835705e90f9611c825f24f10f8e3a1877087c3005c063963887bf005c06792c081d7005c31095be8053005c2ae8004803f0ac41568bc8802f007c4c1801701d6164c1ef871f0b1a115c1f189fb074e00a44f283e107ca27542ba8f39029e23348c9401781d6164c1ef871f0b1a0f8c4fd83a70052279400b85991fce16e479c885710be053c8be87931f5a242c2f2823b1a86268a1efc457003e17b2075c45707c627ec1d3802913ca16641ef9505144222b42bc882f0b8615340758dc92d0627ac72f459388ae007c2c985ed8a76357a2c9c71f0b2627ec01489e507c6268c4ea898f0aea0dd419b96ba8b27115c1f0816f0a4614ec2c985ec8bef4b748bc92408bdb0f8c4fd83a7005227944ea89810aea24f22c9c45707c2)))) (q (q (ReplayFast.packedGroup 6 0xda600b927a86c7005c91f4361802e17ea015c01700550c9e2188da4864b103c28c851708d90c7603c9368861b014c9e9420d8dbe50d20a8c1511e56106c7944151886a10a4824402786d20d8c0138151064e0c3419283e3063a0832192c51b06520d82186c30d07c6009c10683271cfa054404a835b06c60da41958df3064a062417a8daf1bde37dc5c88e26864b18c473e80950cae5124192843d1d06409476c8ee10c0a1b54431432586d20d8c19586531a510c361f1832702a2083432a802706da1d141b18295061a0c942418d8b050a39c49af851310dd120e3a282810eb24d7c28988ba864b009c10683271cfa2e3a186c36d06c60a5473e830d064a37cc5c782811b2210bc6cc430d86d20d8c195836d052a025473e835b05ee2e3c5cb8ba1061a396471882d11ce90c3604a836906b60bdc1408d8d012a0c3472a8f0d1b560b441408b8287df15dc2cd8eae87c7009c10687a7064f083490683270cae0c9c1068655004e4e945d843279c5a009c0a8820d012a0d6c2b183630ab61d0c1b4832707961cdc0c482f522d6151429f81832dfe073c6e9832d26f61b8a193d20d063b381c2118e0a85a712a413cc57b09a105460a88027012a1d141ad874306d217b42718cdf04f20c741068027012a1d141ad856306c60da42b482f718ee0b4c906888b0a3a334c1f1832d064d0f8e32a817d27490c9e649872506723a4a16ad1f3065a085a13cc31d241a0c7413c82d50ad215b404a85630ab64dcc19384e307c61c7c24143e3863a0b542b480950ac61d144458e54864f025427a84fb09fa39541938dd685ab009c0a884e3012a0d6c1b482d509ce0bd45ca8017004e0c7427187450e8e07840a882d50c4617ec27385690ac6193c28e827907c60fbc27d8bac8be7225c45192dc87df3a041678dbc87c717fc74942d5804e0834302827909c60f8c16a82d30c5e4aa4435887324b61e6c7d48df705a238dc6f3817d1a890f8e04a836906b6009c17b84e318ed09e60a884e3041a009c04a856d0ac6156c2b48e431d0e181411e862d1d6e4aa443692192496370c2738eed07c650640f780391a3611d413c415189c60c74106802702a23a7c90680951c863a1c11e86050e8a1d0c75b8df525520b2c1f1886d23d248641f787ed097a1c6c30e827984c23b9a0a8c4e3063a0834013862d11c237fc2f98e81047218bc3028813255209e4694886b1b7205f492d81508be718143a285630ad208f4a2c85f30cb2204c76187d9008218143a2874323d248641f787ed03e612f4165871b0c3a1c6232cc6050e8634c46a28df525520b2c43691e90cb20fba2f9c5f31c0d1f6643695bd11163b1a2f9c23d27b6516430287450ab61d0c2b4862f1bea4aa4165886d10d647a492d83ef1f5212f43ec8dcd08e61c6c30e85f28fb305f46e9462da41a0c722f9cdc71b9e18b42f944e3841a0c74271920d2db63ada271c42708724834759431d841a138c18e820d004e1e9e73e8bb08f0f46e46aa44e3841a384c1b18027041a39f41b484e302fa0ca45cd8dd31be60c2c6fb44e3804e02541ad836905ea2e5427182d28ea30cdcae045c38822147a271c7450ab61d0c2b487150e2e188c27544738e2e4a8427543e39d0e0b4477642d59d860b44740429fa39e02aa106ce17004e38b404a836d0ada1d141ad855b0e860b541f195af041a5bb43738271053e11cc27182d325d611e2271c09506da0d6c1388b9516e21e1c218842509c6098471c93011c79138e75293011d7911ce14f80951a5234843f18d131a890a7e04a829f1a5208d4690429f812a08dc1208e34841b38b401387430e8a0f8cad7829f0c32185433986e5041a48342e1420d812a0db41ad82710e8a158c2b496eb0b86222c1068e811d6e38f474b94651d85083604a820d08e638d46908e431ca238e41208063288d11ce1308c0a853f005c3a38745053d0f8e00b80950e8e1d141ad836905ee592c271829f87c635442fd86450c82230c239829f1a610f8e2f7867085ab385c716802706c60d6c1e582d506c61d0c716802706b60f2c3b983e30c32012c2a283fc87c738b4013836306b60f2c1f186e70ea10b562b1855b2da90b4e04a82d51c6a39441698db285ab3a4416882d51b711b8e5aa8aa716721aa6af88b4e8cbf191499945ff812a39541678dce8bdb139c31182f50e29164e0cf88171899130e03087a68907147466943258e8a1d0c31196f0863b5bec21e843f1d99009e71687450ac60d8c2ad87430ad20c742ff804b004e187ca758187031a171c276871522ea1cda013c017063a17fc02583250ada156c37184c309064e54013847e8987158c1b1961689071b8c192831d11c2120c1b68363098609ec14b82950d560394a2485930f0e09847798ebd1cda181436f96c28b273034a528b2a89870c9418e85ff11c217b437184830cbe1aa43ec84c30b260a042468bd70e33098475e4593891a3982261d2150e3219243748593098639c2354cda11b161aa44668da11b1636646d18d950c0a1b7c130806f040e30342fb8b2a8bdb1b8c19285ff11c20db42b1836300ee01d403981d3052a17b4466c239044239aa3ecced11da6399430286db00cd1b8e192831d0bfe2384241836d06c61b8c03b807900e621bc14a80970fb20a04520878704c2123475e47d991763682371ce2d064a0c742ff86e30fb1) (q (ReplayFast.packedGroup 6 0x49e06c92f081c325a4093838b2cb20384350894281c30e2c0f181df04de03844f881e303be0e2c13780b92cb21a0443a8906824f25a40ef812704e6036446e4127824e25a44da86a303a907963a195fc83ab075415582a712a907564bc82b3128d049e09389b512d207844fa889b0be9049e4b481e103be20fc46e827f03ca049c4cf89a306560cd44af891703aa25842f795ef12f90cae1bc81df078a2034789895e83cb077c0f1899d120d049e41f812713ca257a093c37903be078c46e899d04fe20fc0f087491e262a0c09387c5101a0d4c1c8829513160394458895503ca23344cd41e584fe07840f2832b253e245c4a9814f2aa50cae19a9587065522c61bc89bc907f07840f181df056622c446b899f11c623a41bd83a7107e22dc1df82970d5616943b188af0f2627b41e248b183c6077c4ce88b106f2241a458c1df03c6267413f82b3122223bc496899f1272049c4d1893f1e2624a4453880d0b36541445883c50e3e246c19a89c49223077c0f1899d107e0acc0ef899513de2444ac3899f101a3c4c4fe499d872e27624cac1e103be0cec1148235067a26a47188e2f051a265241fc2b303c2077c41f8a4706a60eec19a833b045208d4b2c8889133a1b9c8534a47948e561a41fc1e103c60a5c14a86ab107d2a16ab082852a512a0e0f181df01b209ba0f8c0391a3e07c24cdc91b2c5a266a4fbc5492519276e15c960e928727dc4ed89e5128525365b9894c93b7276c4da494392aa0ac44a14a418a9217324fbc1df03c22a0c92c49ed846a08a480e49db871e0054353965884fb1eec13e499f8732396a4a6cfab05063eda499c181031a1482458c38706760f122f3c6fb0bcd181e2d594fe824f049c2fcc5832a6d17be78987c486570acc48b41d5929a250c1c881e503be0bdc44182f482a70494ada4127920e17bc2fc872f133e27dc1d389db0b420cac2d089f10afe22c41d3837903aa52a4499958711ea17f44c488bb27da202c0a781530c0e45f44518a4103863554a94898b014e1c8c3908677024d0cae4f881e103ca0cd4197832b029e0d4c1de89ed1266262cafd81c093db07940ef89ec933f241c4fb899f0476202c4518a84933f267c19d8958950b276c6a5899e948f202c8be88a312f929060f081e503be0d149eb835313db0bd40a48b2893d71b9c23e4971931e3e7413189ea919b0e841d188cd04fe25c24f5c2611f35274612f8e0e932315dc9834989a32a0f124bed56129e254a21adc59d0af20f149f6880b017245f41ad48cd874a0e8448d45e7824a460a1add545038509fe0f081e3077e27aa071c59b0ec5005600a83b712fa25a415089588047228c400827f0ec5007635c80e92a39005600e85ef0bce19b400a895912d20d6c0f081e3054225f46708296803b00544ac81e103be4a1c4668e46802b00541c78a92802b29045428a93071a0e240c383c912d200742f785e703c217e40ef818d0e2a00544ac89d109de4c6492c40158bce17e438a86810bde00540ef8023148e038c05086710dde2644341895513da26224c8c99112be27b60f489ec952725a400e81e303ca0dc40ef82611bd52a1652083cb071a00744ac81df03c222242f793190bce19c4340801500460284071847c950717bc2f3866c948f098c1308fa29483007452081df12d209848174a41803a078c0f28a4106e2077c6f5826112d129061e4895903be078470d49d193e227444c549df93be3b224f5c0f50529007600e89eb236127ee7f5822d1fed27b60f081df217608b485249eb871225644c585ef0bce077c0f092590cda078c4b481e920561b84150829712f9274638089d093cb1a9c1cc965893bf08dc1108f4e91370e2c351965882a3054444d49d58b0652ea4e4d6bd1e4a40dc11290288257053c09549bd866e26f24e2c1e103ca4b424decf132b85268e1d283a7127d264e15c95c4931f098c12f902a81d70d4c19440db8776093414d81a3072e0dc416182c501d6032406d802a93071c3c9f749818c864d224b6c49f09462a124b2c6a70edd25768f389f492a30eac6534949937e3d7249ec29b299203e22ffc2bd0aba1d1404a89510bfe0bda47ad17f0381006600c800f11e924de15e834505f1242e39e857b0f2919fe2d686e2893b100424e425584aa19fa47bc3bf01ea072a47ac5ad0ca603c40e648f18c2e47ba468c38d0b0e51b4468916a91cf165c38d48e1896e05cc29044858e7e12142458795114e1d7a468d5a70fc635f23c4c59b0aea1e246cb40eb849a03aa461c24d240203ae14a91af01d609ba45dc3791d1e08ea445d17d0b7d21be3dd918127fe467c3a64863a2fa490242dc3a7144109ae133826b06e1026e04f809b0055205e11592de8fdb00d421880612b3d1f8e057804d002d1f6621a80928f4f07441a981b88eb30bec6b9955a8e6f093468591c6860b01fc20742bb9b0212eca2e411982320c1415d87b302b51c6e2ba85b88e334ffc54c88c48dc7160c2e5469382c205ac1f045b78b3a3cf42db4017802e461a09dc01702751a4600b909c8d1f005c9374659802e3b2a32bc0171d9d05c600b81708ca7005c8ed40f9802e03e2316c0171d69188e00b89488bff005c42d45fb802e1a4a2f6c0171cad15b600b92048a37005c3474519802e555a28bc0170d21138e00b956c89a3005ca7b4483802e394a1f1c0172511) (ReplayFast.packedGroup 6 0xa0c1728651052619ec36442819e6a01bc81d9089047200f436d8d19243221b414090650ca20a0c429862b07c90a0e20b82fe850310ac427405da112017490c886d00de40ec11c860520e637c483286510639017611c869c80630a040188f35088e0a0a018c281082e00c4816805b2112017471982870c1d0b96847862b0daa214a143c05b211200c481682391fd200f468c87d50f361b6c037903b285a36fc33c843f200e41946c2907e850300c4816805b21123fa401e806f20760a1c7cf82810577483483242878472181437042818c5e08e43028475211a1b6cabd8d188063039402d90891fd20aec0188f350502189c02b8e23050d0aee31380571c460aec79a82e5050f01dc1438f2f20ca192c24a908e85cb0aec79a80e500b64224140d03b05023604362886b0506016c844903b045a189c02b8e231c4e149418e8079088e192484782990daa0b9430588dd064a4232305d0452076016c8448fe9200e4aec84992cf03250b9603c818103fa07fc84f8b8d27520f8c17294ac8577016c84482450576113e20b820d20e50aee12282bb20764834141d065038f1234839405b9fd2016c83284450cde3cd4018941b207601bc115902d00ae486ca148083097a401c08a8dbf0f321eb49aa95d480b741cc1788fe9038e01ec039807f00fa401c79a9065207601bc8168031022a016c007822b1dea41fc2279429097a504caea863f0596423c09987af25bd071e0e3907f24364194141889920e50a0e31f94128393063482241c7a4364194141902d09763cd471188d7207608ac7f4803100c2389c77a92690852401c27a80910f2e1b1440b908f0456018404887970d8a4bbc1808d9f04f64cc40e481c71aae015c3628d9f04f64fa4aea83910c164e7475691848c170e4408980ed04ca196225dc66f20ca250c9bb908e850741cc037903b050656cc83f428380de40ec14184bb0c163cd402580a28c1708dc21d8a3489771114832848b07cb46748474283a6363cd4089823708ea506c84690650c1609843604221888e14ec182406f80de419425d8f350c6e4154337908920e61b7c1108fb91a72423c14187dd020e0f947cf47dd8c6e415425d8f3500de41942c9c04b0b25088625d8f3500de419431b90550cde422483986df04420a046c083e50fba3e7c3f58475056a1f36130908c8c6f41cc3e68fb909763cd40379065044218dc8479449082e113484486310dbe4ee231bc7cd1f7212ec79a806f20ca088431b86d70fda38ec7cf8045020e4ee4844844d10811fb6037906509763cd403c8417085e1f5c84447cd89763cd4037906500f241cc6f1932921111b8612f80a703e112ee25d90550c2208843f69072897700cc030806f20ca088425d90890c0a1b8496f8d81211e3ee4a24841710211b8601987db24321a7690b8d190c1f3e7c23a908c897700cc030806f20ca0884222860f09763ee4140942d0f321e5c90c86c51a32082484685d108ea50047cf44bb80de4194a2484bb211d183e307907f087641ca307c06f20ca111430c8643006608846c496891fd2401c6df87991c7e486484792fd1a321b8484641e7886241ca037c06f03ce3cd4212907283cf01bc0f384c3a0aa106483941e78d3a1864037841700960ff425e822120e6108483f8183259e4bac80390931fd200f408a860e80df01bc0f38f3480df41cc019869d0c7a01bc110848b211e130c31f87990f2e48643628d190412206c846469da112181434e87cd1e6a00cc408d34320e51f3634e81e783ce41ca34ed089084641ca335c6c5280636047dc41e78c7a08842468fb903ce42243028df10d3a21aca018f9e83cf08842468fb900e6079c7cf9403020e20546d293c120a9079e110848b211e18f403781e7017238ec12f905508a619ac40887cd0d8a082413d8d5704e630243729096902300e431f8d192846423484986e1102119ae31e869d211218fc1108e3b20aa1864335469d8dbe1a724a1c48b20e5210699c901b20ca0884420818d20fe148c0588bac9083401c110904510823a243ed459380f2111c05144bb898612ec40b41ed8b2607b47cf87e31fd124fe30b86150ea924e61a38732925b0bb49fd4929822a0c3c0ad47ff87aa59fa34ec2391ba917fe0d384d106b1036eab280da867f0e9c2cd958c81b70eecab9824d052a083c461869d01b20d641b8838b17520eecab9891116462f3c1dd9573049a0a54107869d01b62afc1dd9573049a0a5490085ff041e230c3558bd1074a0c0494d9529250622b4af787b910161f244a5894f118a4ffc11d9561014e045401b833f00ca1ffa48dc273122f4f3c23e4747825e0b4a34ec3bb049a0a5490087450e8e333c1b4869d23851bde37b902491870eec1aa82c3058a134446149118776093414a820f0e860e6448884d1034e5762488c3990e860eec1268359244e230a2ffc3910bfd241e123943a91df34cca67426b812a09aa474c53b13050c3604a830c91c710a44df48e1885a5b2a46ec62b2b61235e04a9424919b0254a04481780c2205a45bc5af11c11fbe1ca87ee9163163cb48436d86be0db244dc09527d5218e3a192348f0b0df43c2462d8b42524209dc39302750b6e1c382da85bf025416f436d86da18b241fd43f04e517d62bb8bce8bdf0934aff432b9fb216e213fc86310ad078e1618161253d07561cc86a72955))) (q (ReplayFast.packedGroup 6 0x186ca064061805e40ec1728063208a00bc81d8061002e415401a941f1fd208ac04887990f2e47a43628d93102e424c84788430a6a3e7c422908c80c700bc81d8061002e415401a822f00da4af4031406d802e079c82a4063805e40ec1178061002e415401a9341005e40ec1178061002e415401a806d0ba218241048063211901b600b83ed20a9018e13d802f2076355c9d84031850600be018802f20e6018c036919d211e0294245906508920662036d0730062018c8228f35048200bc00b905508623ee40888a3503321124246906480c700c479a92ed200e017c00b9055086200bc7f4803f011a1e648f48d9321260dac0318f9f10860c9c8164063802e41540cf84df07d640b484684bd05da366c35087168063005c82a802f1fd200fc711889b205a00c40318fb91f3e41cc00b9055014e184412f95ad03e21e9411a8819208a067c0c6842d20fd018e03b919d211e41cc245811a8063005c82a8e23113640b430880772b2e191499983bb060200bc7f480450062467414581070c464f149ca9065082e11540b0907f200e01b404c40319f7201dc83980630062046e99490648063401c032801720aa388c44d902d0c2219149998301005e3fa41ff8419013241fc0c68030813302c43d840319c46226c816802f1fd21914822819300621154962909280c7005c82a8e23113640b43229333005e3fa4976904528be419420c818320fe08d49ed4031802e415420c8235013100be01784f500623cd40c4937920fe05f40584031a0e6005c82a8035086200c4803805f00c640b4a1f90930c1a1f4c0464063846e41cc018900700be005c82a8611086200d4acf4031805e13d43228081006247f483240319c460204186902d25da4114120801720aa41cc218808903c20ffc03181ed1f7200c40bf8458805f00bc1409073002e4154017941f205a184402092ed200e017c21882372b3d00c683980e5002e41542188089038d00be00b9055208a00bc79a8031023641cc2188241038f044451a411b806241cc052d19d211e122c15d4031805e3cd48228e2300624194224808520fe0c34120902d002e415479a90730fb21e648f48326806300bc79a8063082e005c82a8e23038e01f48ce830d211e40b431a84071d12208a017c17d00ee565c32293330776388c44d902d008e41140f0801720aa4fe419682c3005600bc20b844d20e641942468fb9015e3e7c11a8e3a805f011c0f080770c8a4ccc161802b2b2e388c44d902d031241fc00b9055272a03bc46182bb07fe106c2918bad18e607a46034017802e3cd401784bb211100be017906520e602948168031104a21cc2ee4031802e3cd40e4845120fe105c01790650c5e00c47d480bf82fa401a052c031014a50fc84940a58392105c01790650c5e005c79a845120fe02948038fa9104a21cc83986df09f1029600b8f3502fa00c2017c0171e6a19bc22381c92111005e0f790890442401c00b90650106486a00bc03103de4224106902d283e411471180550442401c466903b045e01840ec92eb20fe077c0928e211c4a0f6421482611f721f8c00b8f9f014a00bc049877f10fe49a43cc879709ee1e8c36292ef06120c0c08d80bf01820e0c125835084c3083481681ef2112388c01880550442401c466903b25d641fc214941f208a08bc6b78e44844300c40f7908925d60834816941f0112053c0cb420d83de4224106906528360a0a106c237006207bc84492eb20fe10a4031803300de40ec106900701221e643cb921924b63ea431a908f0442071e0e38fb884430a4c6ab8d1921190836037903b03c200c40f7908925d641fc0198055023a4bb40409045005638dc05287990f4641cc17881e10fc650847cf41ef848a113c0e4c03100aa0724130907f050e0884106803109ce424c300831d0062139c84982d1283207bc01c8f9f08ea1f3218ed21910da219c15d42618062139c8498221041a180402a84e1285253ac816908d0db6098416881ef0fa2486443d886d0baa1a22143d03b00620a1c270942905cb01bc8164287a0fe0b9421c9072844300c48228287044240b2143d045050e3cd4037903b05ca10ac15d42e5841a2ec2143c18700610a0e037903a841b00c41069045044240b411f8281830e3cd2110c62719b508360188055047a07268168627285205240ff405ba41a40ea018c22120ca016c84490730dbe108c02d9089041a0a0402e92cf2126180411090650c5e00c4330405d84860722018c05d205a189c106828124c212f422880311f7201cc02b8fe910da1eb40ff80a303060b2c08390071f3e045401b813285030884106805d205a016c140907321121b7c832907f084e18bc14190070e82209443984f921260f540c94283a11202840c09045048628ea140c22120ca016c844907f084e083402e902d0c4e50a414187ff05010a0e02e902d285212f4110906500b6422483f8427041a189c02b84db21261804141818103fe401c16585d685074224140d04504862ec2110c20d00ba40b431380311f72016c8448d39088e149418e908f0ca240ec1169073044241fc21c937d20fe12f427a921d2459088631382210a49083679a805b21120914839843d041901760188fb900b642247f4803d00ba0a04846828310da486490b84751f3d0a0e844828320ca1774839428380de40ec84482390ca2) (q (ReplayFast.packedGroup 6 0xc641f283e9a56e27721f2c57f0e7a06741ee83db07ca0e942d383250aa61f143e081c3118a039446f80b90142042a1f2c5490b9a0f860ce83dd07b6274c4db876d0b4e27a44fc890b114e53f21efc0a103290dae2c3800286c711a40e3436187b20f6c24b88d90d5a23aa193c73d07ba0f6c3cf94e9115a1b443b143198b4615240ce83dd07b20f6c4f9873d064a20e4284814f063a154c3f887c1106a1524193831912110c9e1eb83dd2a82263419389d30e021332193cd79241226dc4b582ad12b50c764f9857f0af6242418e89d2864b27cc39e8549033a0f741ed890b05be274c2bf8909063b35e414992aa86330f5c1ec905b209a4ffc223812503210c36a4987f086171bec20443098b5e5312181c4d30a9e13520e9c0f903a508be8758f93045e4342178c24d06aa0b0c13891af009e00aa172d17d11462a1216fc3db07ba1e5215dc3871b510a4e1f885470b12050c742808d270e12cc258813b0196026c334845e851f1624783918f024a227c9a89386850f01fc449428383fa16cc05b4281826a07f2136cc8119ca1c0467f426b8c02241a0b8c5ad02e2073a134c6a323ad098612980b6848b15ec19c82218572526a00ac0151221087600a85fe841b00543f14019802a006204dc0150135082e00a8692841300544684207802a15720fec01507bd07c600a83e083df005434841ed802a195a0b8c01502e1079e00a865281f3005407c41e1802a218a0efc0150bf5076600a85ec839300546a641c7802a15b20d9c0150a35067e00a85188277005428b4131802a138a08dc01509a1038600a8854817f00541b140a5802a0d82015c0150055026613581fc80d701ac105409180ae24b2047c5830b8e158469780d729da2752046ce9d0ace5392042c1b3036a0d4c2aa81ce80df163caf240678ade08ac11b8fbc802b00544ac80e1055a26d2031c0d7022501762c39536802b017400a40618b5a017e2a287e680bb095c070405b8b5a4ab2029d0a100a643341128f8c80a708fc1138f4c80830e4c45f403b914645f42d4803b038100fe2bb94af1b2d00eea738d54806b12bc29b8520805f35cc02984ee802f1bb433d86ee800714f495a4001805e422400b9055000210bc839400180023cd400b9055006a000c0178d5b211100c651c81ce8007000c81d805b005e422400b9055268e423c3258031211a19ec01d86cb007e0a4c361403f805e422400b905500023cd401a805b1f72345ca16403b80b600bc3329088806300c483f80032076016c0179089002e41549a3908f0c96000479a80350c061b6c330862f20ca02148399673103e1e74047805f23fa14548034031805e005c00080310a52117a001c0011e6a005c82a8035005e42243018810800341cc000908d000640ec037902d0092077c01790890c62016c00b90550dbe37940308de31f3e41947dc8107015e11c41368079254611dc09d4001805e4224001903b0c62016c00b90550c061b6c330806710da3ee48f4807309be3e7c08380af20e6493c000930d040d000e02d8031005e422400b90551c4601dc00186290c5e4194225907320fe1b7c046803b211a23048168f2f0c4a424c7fd88e0807700bc84490730dbe016c00b90550cca21b48f493a71f3e20746d2902c800700bc84480030dbe41ca001c00300b6005c82a802f2ca24222001c05b002e415401790890c0600ec7cf8041205a207484686db0cc221b48f4803f1fd250fc849800300620f5c1f484c50d0e41fc33b844b211e4194839919d05e1016e02e805b1e69017601782452111016e017908900ba016c8468091207601dc031908f005e42247118e270c420124aa881ff1e5e1a5c13382430ca2411483282df06321254750828f1f710246017822d2111018e01790891c46389c122822d0472090c79a903b205a411402486970439016e0179089002e4154122822d0472090c79a903b205a411402d8f9f0cce21741f28fb880b70f548498031005e422400b90551c46389c134821d211e18ac4a190650896018c8394031805e42240188f35048a016c439879b10d61b140489065002e41540188f35006a00bc844942d1f72512417f908f0ca24e4c81d4091802e41540188f35005e204c844405b802e415401790890c064aa43319065005e4224318805a80632ec401790890062017611c902c806300c40179089002e090c02e904520fe0f540c08187016213bc0348523199902360179089002e4154022804700923e7c7f4902d098e2742018c03100b501b61619534806300bc844822d0061018e098907e806300c4832907300c300bc8448631002e41543018df10dbe21ac6f2866b1f3d00c603080311f71018600b9055005e42246f19072806300bc8448631002e41543019449211e21a436a8001276d00be017903b05ca018479a806320fe06340308f3500c641fc0c1900708aa00c4017903b208a0cbc1858c9280c741cc031863f211e018479a93c309164192031d40f00c23cd4839852927864194018801720aa018c7f4803f098e01b484984ef23aa425c050848b0946423c3728a8a80db41cc0308f3527864194245908f264e425a031c02f2076018479a93c320ca18f4018801720aa50fc84984c5279202fa018c417006240b430d80632d7e4192031c01709850186017903b002e4154030841f086a419483f806f205a) (ReplayFast.packedGroup 6 0x37f47028e1107d6110c0bf818b2d4626921f2c19d07c90fae1ee83d909f10f961ed83dd0e7a15dc96943e1877e03e40e5430d8e7a0f5c1ee83db0af61c04186436187ae0f741ed857509890c66078955c85071584141430b80f259bc292430393c60226181808907d6244c1c688bf11d50c0e2d983eb01120c0c18c85a3061605544d583b5029e0f942be819b0a9e0d1ca34953106aa27fc2e8832c86170f942be819b07d60f5c1ee83d90a12113c41c873d106627fc18584cc86330f9418c852d13850c0e18c89c307ca0224296894109860fac1f283d907b635f4ad380e5029e1f82044c3eb07ca0f5c1ee873f0ada1684181819b0afa15bc418808906c214b42ae84d5099e13340a78725024a04bc37d95a7123a3a2c48c43618b421cfc16f883907d60c6449095a7029e0f84a548998811315b42d0873f07ca0c0c2be819b05be1f142b787b90a9e0fac18c80891cd257244cc951713090226181856d07ca15f40cd856f1062209c26183eb07ae0f741ec852d088215742678089029e0494097818f06922632181c9090b060c0c2b685a10a9e0fac1f2831904120d84490852d0ba90d861f5858327360494a8983030ada0f9418c83d707ba06742b78831099e14b4467430387d60f942bd8303280a2434a8988e4860715b42d084c307d60f641ed8303106220a424c849701ca1ab46be8903125e544c1b043038606153c2e5430387ca15ec2b983eb07ae27cc20486fb060604949cd89088adb1cfc2a784c307d60f942fc83d70b9224042b6858704124e6c1c68927024a175c2bd89e12a7a1d6c20485cd06c21bec294882b10660c0a2ebc5f907d60824493819d0b0e4e6c092854f07ca0f5c1ee83db0fe220d426785cb8a5217322e4c73f0a9e130c1f583e50bf20f641ed819b0afa169416f882b0932125c07286ab0d7225dc1db9211291d153e2fc89dd0a9e24244fc85a10e7e0fac3b6876b07ca066c2be84bb0ade0b7c4d08897114e27cc4f48ddf109625fc4d3896a8a9f0fac0d5858704124e6c09289f90b660fac2b683e50a9e15ec39e831907ae0f741ed89c3126a14b40ce84c48a9f153c1f544c387d60f942e4857b0986153e3b589f289870f942e4857b0afa0fac261890d23ba035c47244c38b920f942be83eb0632130c47c94050a9d130e1f5838f063254f43ad84c3119d17262e483eb0eda0c644e184a113d117264fc85830b9616b42ca85cd0a520fac1f283d707ba0f6c39f85b30baa24240cd87f109aa113c41a871f0e4a053c26789a1025e17222eac3eb07ca0f5c1ee83d927360e340929469099e20c441b856f0a0e0674392891c8ba31cf438f84d48b9323ec4c645b38bf227722b7c3dd07b61cfc2d087a887cb0f944fc44d587ba0f6426a43e587d60f946bc89d287cb0f94484456d8bf216842d489010412249a1f2c56d07d6274c49a8545076617340cd876b0eda27cc4f4857f07c915b61f585f92b4e52a40a789dd134216841f0878d1152352a2aec73f0b42113a2a7c4a112050d862d383608a7b54a428dc48f2ac114669ff857f2765145e2c2876b0b910fae1f589b6889f0f741ec844e8a1b46043dd93ff0bce463a261c4a111b100d62d580348923071c01583f909d50fae4fc88df07ba0fac29484911dca54f445f812513e60e4c4c68279098512461f585290e7e0f5c1ee83d907b624240cd853f098627742be85a10fe220d43c684cf099a14242838125025e1bec0a7871f0e4a26344d082bd068a597a1f5c8df0b064a3449a85a9033a0e9c39f831913860f741ed83eb13d2535c4f9837b011e24242bf87a9064a1ee4405814f092206b2047d605011d13e60aa8e69247214221f5c4a107d513de02886c689cf0c94271c4ff1aa90fae2d283d907b60faa270c51f0c9a0bfa228c73f07ba0f6c22844db8b0a136a26fc00f27e9136e3b385c889ab0b7ca1e44d3a17227ca22ac30108a913463998000898b4ff426744c38a8a274a25dc73f07ba0f6c2d094951a9511de0b489ba87cb1cfc1ee83db0b4a0f92238c5850ee11156399872500010a3e1f8828f0df63b14b50868110fa490a228d2dd0b4a5252227c2df10721422224c6fb0e9e1a047624319863216b420bc54929fd101e3b695e686330c6449a43ff8b7a02fa18cc31914821dac4db88df06320ffc15885491c3a25aa1ffc31914821d9c4f443ebab0a1ab441643e187ba0f64392850c864b06741ee83db0aa61f2c0e0431d86f6561a18cc54906320c742e6876d136d0c764f983190a921734a7f85610b2a0c7419283eb2912050c1f043eb8e7a06741ee83db13d2101c1f5857f0f52225c1ff44078e7a067445382df0afe22ca192c9f306320c742a494ff0b2a15842af873d033a0f741ed9513064a1ea43ca8897114e27a42a494ff0ac217341f583ffa80e1a0474e83e087d753f448943258afe15ec1f588fd29ca3a74921814901b23d0a18ec54925550c662d389f30e7a0c642a4819d07ba0f6c4fc8325063a229c3e287a91aaa1ee444b930707fe274c6cb84c9131a55049ff890887ff4adc4ee84ff2afd0fb6050819087d7527c47e436b874a176c2ec88a70f8a20346aa81c1262e561a18cc31906d627841f4c5490c0d0f96a4a94d486d70c641f283e9121255041b585a707d50dae1b589cc87d71cf40ce83d707ba0f6c2bd87f1106a1334380898c87cb)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4fda305ca671b2e2a32304ca8d153a1c045334603857a0cca300c72d0e56348a123c247045d17fe1d383b12d15074e1df81d288d71d0c2d784af2c120c2438385710c9a1cc405f817908d65b9a2fdd20d2892471a2f6c16f0bc907961ba875082db05b42f641d18d4246ba0b9c2c303c903e62d783bf03a2073c0b980f88be7150495245f196b21c0459d45ed82c600aa2f3c5f31b2d17762a0802b0136550a2edc10321a9176644085cc8baf0fc42a1845886c73be474e808d2cea0d8a027d1a9133e0e6434f91af009e07dc9fd45d582b600363da800c8ba34a4414b45cba38a0b222e4c37b232e561a018c15f026a00c22d9c37f035d15ce2f185f08adf01d40bd456d86a63ab22aec0b9246d153e2a78c7e892f0e9c24b43f387e611f22a9d1b91b2d153e3808ce289a712ec26945258a8e0a3a28dc7bb22ed091e1238f508a331d1491344f9824600aa273d2dd1609136696e8cf48013002438c400d8012003226ac0090ef5134e0048804898b002443044c38012200a25dc0090f051266004877c8583490462b41f7877e06943518391049a07dc9f982c1199e037c0ec8f111279125e1d18c5888ef03e4a8044518b1a4242227c57916051126224874c88870edc5ce444186aa255a10bd52d042e02049cc42f183be0bc21efc58314ad0aee15d86d12cc90f7625186ad2cc90f6e25196b487af019407383618f760d821b5c6fb26750d8600483870afe4ffc0d78115006e1e82188c3b30e7e06748be88a306222002017c1f928f600ba193c24d07760a3499782c1199e08440ef43258afe1ee444b900d280d0c363b6882086070fccab34009801227e2005c54707bd00261ee83db0606002cab888a700121f14a94859b0af20b7e42c851b0b75002600482df1ac224d216fc2df064e002400583030af20f741ed873f0336166c9698529064a1f0449a89dd097626841a381670fde064c186898c85bf0c9c181859b001615e41ee83db0e7e066c96985290f3e227c19287c113e60e1c16f88c5231e1d3c09280b90df61a04984432780120c0c2cd800b0af20f741ed957110b216ec39f819b25a61f1445383271ac214f449a400986d60f5c49a830307ba0f6c0059571114e37642bc873f0336166c9698379089e00243db836087af0c0c2cd800b0af20f741ed957110b216ec3e288a70a7a247a1b5c00b060615e41ee83db0e7e066c2cd92d30a520c943e09571101a0f5c0b388df11ee136400583030af2066c1b543d78606002c1ee83db2ae220341eb88cb11920de41d383c5067622f21ebc3030b36002c2bc83dd07b655c442c85bb0336114424f83d712e626641ecc0f51f690f5e181859b001615e41ee83db2ae221642dd849f0336114425d83d712ea24144d943d780160c0c2bc819b09760eb41ee83db0e7e166c9698529064a1f04ab8880d06f20f148b48335024a3a8c23b819286d711444ba432580160c0c2bc819b07ba0f6c39f859b0aa50c36092968e85bf002c0cd83dd07b61462149c37902aa168c47a413f874a4fb2044c67d23d5002e044800b13c502161dc85af08823522005c90913f2166c39f813f00160c3414989d711ca15d4298852b138e278404280a11276067416f87c501ae042c0729560852754f446f40dd81960374015413f8016542c4f9400b827e27e2004c00b00120f741ed819d074a1ea4192880b02b60c3c1e2413f861a04fc149432793ba14ac4e9429393ba14bc295836b0526125c24c429393ba14ac297836b05060a4c46983d71bf20fc44674293874e166c2bb832711b2233c149844286d71cf42bb859b13ba113c1b583d8889f0f741ed819d292a113a24cd1df2716050c4d744978196037429481e713a635e40db8143135a0d4c9da94e485073b9406b859105050f66aa683d88507581409a8282889f0ecc273444391aa14ac46943d9924e14ac492413f8b3615dc39e83dd07b604fc0db954d18e20d4c1b986fb2abe1d3444b87a9033a0dae06b88b8827f166c186852913a614c409f81692abe558c0428353073e0efc1b583d900fe03fc05781b90aae4acc38f8761114e46046cb88c687b3166c1ee83d907b6148c38f8761114e3804485436baac605a40a0952521860644057809b138504fe9de836b0b3615dc39e83dd07b61ea409f43eb8282430ca9281fd02da025c0c8436b833a24d209fc8971b2e2632042c0852ac604fc09a840886c30f741ed819d0f2a0daa186c30d13f20c0c1b089dd0aee1d242cd873f01120f741ed83eb126a358424b43eb8aee1cfc1f5408582d2557cab1808506ba0d4c078916b162e07f21b0c90909a6110c4db830d13ba27e439f83030b36049448481431ac2274c49a819d06c1110e4fc83030786166c39f8909061a02241ee83db0932110c85c844f13ae15d424bd2d30ee638a2227d0b9011214ec22744438b3604940a184970886275a24bc3d707ba125a24cc3d707ba278485c950b024a273424bc57514621c6a227c7732101110ea9e88d2888308340e743eb87ba0f6c0ce859d25a50f9625185b4861b2424044859111be34bc06b919303724734772960506aa0d4c09a828307ca24ac4f3859f139e261c0ce830c87cb04941f283eb13e50a0e0dc83530812072c3d381650506079a204c0f101da00aa1f5c3dd124a09e448c43e58b2e049427a83d707b206741f289d706c2) (ReplayFast.packedGroup 6 0x485417f903890470c144114173849a0eec0b94825acae272c4a448238c92483414c472388be190c22c4009822a0022390c14f006910162bb96028807100c20284d289871cfc1d8968d100e1c8439184c29043094c015481f84a6123240dcbf3054630da3c0c36506ae0be2261c781098520661ee8a72902f1c945104815ac8e3232409c0f528f223da408cd4b25ba2b3a407c5b910ae2016451880398824b7466447ff9a962d0a3f8c6b916690c46192837b23f20c4412d94068fdb129c3d44025804a1ee2246c3bb24f9084e109829881ab0eec0d18397049a03548d7848d0a32077c0ec926a8fc703bc079802a8053025401447e19906358c64347df964607a459747dd8ede57a23ecc531007d1f5696e8b6c8fa7166c6e2875e8fa3053cb4c47cd840a2dfa3e5c3b10e7e586a3dbc1030ede42423dac6b9093e39323d8d0cb0452439a3d7d2411561188e6b18c688c43003c311429387560a4a04cc621013115a636e85688f5b14ac47343db8b320f6a0b8c3bd02e1115627a845483df0e940f741d1873207422d2c04f15290c2e223830a890b169424247a786f226223d2c3a511e90d3e295834e8f43166c4a2479f870e203a11ec23d0fbd081e1c88206868308f41a0475d87321a843ae479787460e9c1d28b368f0715dc1bd832a8c6f15e41bc832a8bdf0cd428d42eb85463092134cdc525b9083e85582eb17c1037e15f81ae809f013c3cb94c7009e1e5c1db824d07161e0c6b082690d46033466782712b061b9406f834700523474945942726ba28fc9978a168053093401440df9ac209a412683b72b06037c066816d07161a8c1388ccf2a4217bc93381ff279e178c3a8820e8bdf1b9435e826901be03340b6838b049a1a8c1388ccf0bde54843b483b71a3a4ccc0ff93cf0f3e479c2f1875106e2116c8dd92d71cfe18da3cfd29328e51e0e3cb804f0b621e0a28dd1810a351e6e512879981d229723cbc04f1ac2177228dd4cd0a3517ee3578d7e8ad71294500452189462a6a1fbc58907ee13aa25acc610d723412178c4b50a450b461f1826e85930b447f6420f849a46ec164820f0ad60dc2107c5270a4215042fd4029841e0bc401483708f07548412695f30edd1dfe0b681948efb2d443be8b568dc30844370477d94f65352311c0130c451dee351896485e30b1410882f08eb70eac31347518aaa4b823a2c36502460f8a3a0c6a7107e46a2398c45d08b2186492e47198c8249b233ac5e30ce91be636a906e8de709d437482512d9d1b86396832e896b12d439846cd8c9a1bca023c04b008e13aa362c07500f2531234ec5770af22c3a123c36504a20cb439580a4810f102c0434175a41a1044197406d82ea01b2116d077045a40d2117c22f048e3d6c11990c68d1709341c594d123ad11ae2b5846a8c5f51244ae45cf8f8a45f43dd918110ae2242265cefb20fa132c82645cb8ad244ec36a91428ad31b4436d913c892b1bb400b86c886d30edc1c585cf1a3a12548e291c324e60da224ac3b7049a51cc2e7801b0b95123613a862104dd11ae2b486f906e10bae1c0837f15e50a3621f84331ebd013e0278a7c84ff0e1c13f41d38b5e05a40e9427f914e5acc456427784fe45ba07cc58b11d1013e027839122e25a54317824d01f20a3435181f727e609c413b967d017203340b686c5218614a401582eb00e601e47dd9067153e12542469664851b03e434e91710c5e03e40278e2d1c560a3435591c523760004529967d153e29d45088a2525360de418794ca84ef0e4413b40f98c5e013c1c891710b62236c3b99661133e07440fa80b901f259f42c780cd0d161b142358a448d8b5a542dc88590f76596c50846c38aae398a34ed25f212118460a485388bbb28943088a9e88d7430c2ee41ef874e0e845a241e18b1e07ba0bccaf50a622be2027ca7d02f2013c2d881e10d3a013c0bc846b15391a768b88a10809f45c45338a110d3a013c8b8859914ce2844b4a85bb144a0e9454695c90f7245f445181c32a062a7a027d17114ce2844361869d2d2a45bc54695c90f722a6c451804f14ba4b7454f46c39422194c54646c190b21eecae48b5883c321dc0cf8776811302240f046578aee2c3a2a6cd97161d11aea5388830a7105e653e81790613127c5434179a2e25a540bc859d0b76217c3c98a6706ea561c19e8a3a82f328945339171142216c42d78657073205a42a684af0b1611ac29d830925aa138432681790de621422a6ca450a9a1a7642c87bb0d2f57245464657ad2a16642dd885910be195c3c984af03ca1a5c29d84e08d2f05e453a46938b6226e2348c57515f117c62f88b6a8d1315dc2bc8af28d0f15e42ba8aee88d70694350858b07321d7429d8169009e11aa33ec3f901be11f233dc12f1175199e643866719d919e62cd8a5089c305a42d784e1256519deaf88cdc8cdf2a34335d5c91421199eae48b108ccb216442f87930b9118f631e8a908cc7037c48d4661a2821b348a24659838e13b232bc7bb2302182c5098a8f2b9229a2329d5f1153918f650a8a6b2be22a8231bca0d15022994af88a888c6b18d431b841d1da918de82e84371e5518d6824904f08563ca2318c04b00aa0642317ca7d0c5729741538a3a8c5303a4a2a46278b3a58a2312cc6f198e1c046584623859217ac98146118bee2972307c3a710ae47c442f460d8aae)) (q (ReplayFast.packedGroup 6 0x24d63dc87bb22fa228c42c81c32a52123c8b6492f853a2b6c1bc8c510aea31a43cb860f22da24ac4059589125b0cec5c7492b8b3a45f445181c31253123ca944927855a2e3a006c145001a2cd463385b11882315c493857511b63142493c3a50b3a0674a2a8f3902aa30cc3f78c6918a21cfca6e84a9124b124c969400d828a2cd4633859d09ea03e44bd8c4118a231a41d28575144216e4a2a8f3910b201943dd829d15b618dc8b4965b022a24a409680a7001917561c19681017606b401b85d4923f318462082b3171d19461a2816f0e5a0cbc3288522923b013c525462395b615e431142678926210a132c26704ca11f246bc8a90e4a1e344624145828a235c6139397188123862f595b891af235c48f891d077216c449295e9071603641e5876f0ef646a4470969c91af247446b88b912491106220931c924b235c5f288d705422e5a490c09701e2044248fc8d7028a31ba48ec8d714cd246e94c9398923321643d64917940a0a945074909894a5ad246bc14512124e5c46b46858d0a2b2246bc8d71991244e65c852f1951244640a916691af240446b8733102a0002486cb851a96322a462c579033612a429588c5069d24260a2939714f9231624285069013127c29785b4893720bc404849b0b691d662958af88d6b1c94574468585422aea315c72514e906e65c28b08810b16449cd80850371130e8c087bb070e23149ff874f017204943408758822f0ec439f824b070615e40cd8d2729ba5a341f7885710b2217c35a87250d0a20043dd8a590986045c0d641458c560514613462b8c560f0c2d887770206051484886b1190518ae0a2862b11720a8c5f2490781b21a8cb29812691d71eec8c088ea909b30cc22a8c68828b21343158041028a240447ccc6918ae1154619414591b205a447a809d028a14a46348adb11f2063a482c57918d60f74631419f833e319a481c49f2cf524061de82bd068a255a47cc33512dd094637782510c7e1b221f9c1f107e5234e0f88112909b18ac47c88d3109a0f0c34948d38396213648182eb072a234c14e83c30b621ddc426890092070bac1ca88d3053a1a7cabc89018d220e8c1518bf10d721154a6e8c190a5223d247cc8f9120218aa273c81109cd24061e185b103961dd40819091260a040c35c9090839703641c886a3039523f61c883c30b621a8ca56825111fa1b2431f92a691fb1dccb5b48f98c5623e48c99525019e030c0e648f985463094151859921562b2c611857925ba1ae445394cb0f76460419a91692cb610144c8812501721a0437d94f305f523d646c814511b205a404e819091d7403420248e985562a6a473cc130a62302a46dc3950e1e568442646918af21a4241dc2a31491142e3928d4b1076142a45cc0d90d46245c093484781ae043a12ec57f0e7a0c942fe825d27d912462c484908d6f082c46681f08d6714ec42344c58d661adc26244f9813a061c27c4745a55e224a16ecd970e0204bc16e43fb82c257aa119c3fb005508961128f41217608cc8524669851a19a211fc3552741089e1aa8122844b0894113823f1e9d089686782251f1d0a363a2828d10511d16216843908763d8a379cf7b2c4a109c7b646699ec23de2008c0112721192e0ea835f07320f2a177c0d11d31091e16a832883bb091c0ee8c5b054e2f12123cc3d197e0aa45d2405791720e6468088db0d4203648d48127295a46bc1af825127e2015cb30813105da50a433493450de61aac32586492446072c050810d08ba4d740728541173e2c7ca8e8bbc80af236c45c81270d424fc402b93fb235108561af834502de430c55c8247042a0f8a13ac19705de06420e5c27304ea07d41af824f03ce073c0e5855f01e2214c3a248e585720b5a46dc8db11721a9c06c827323524f34470c3d50225237e2ef91c31d7d2376040819691b726e445c48d9aac6430c20441cd83ce155c2aa81cf039a0d74078840903da048a46bd0c32ac6102404e80d3022523563b48eaa91a70af4ab2816706320d14076885311a3551c0c748cb914e1f14542462d86fa092c31648b9917230723aac53b095e067c439470b8b16232a383c58b0eaa1bac385870703b103ae1aa80ea919b0b0c09c94da917322e4a0288cc919f510c11d48cd99820ab45e348cb8d3e2202464c2ad05462e2a463c47d1ace25c2440c1f1110122e645c8cfa918702842a3819891831f2c45348558326065c09c8147012e00ac1298854917b1ab43588c5e8ecb1d9468048b9983a0abc5e348b38a8e3b1244cc2591001224e6b3951909011276250849c9123151c1f8956691071c7c2f6488188fa11fc1fc8469005521fe108932c8bab04a42ea487d87861a9242ac139038e07c49ba46a590aa32020f0c6a503c121ee0508ede90e71384ab147658e661d94000462d8d7218b2437c3bd12ad21b612688ee90bb0d1442e4813849a204a435c24d235e09bcae9810890d30ae419b960e90cf046c0844863aad248a2409cbb3077e204a430c0970055217615e954e90ab58345e34853826e05140154851829e4d62427c09703291f0e3e18e6883bb0acc1558b8a83b7076c0ee8800908b07d401548438b3e5522420c6af11691f1e15c87c7050a056241fc58109d90c9e1c8832690730e1c437482390461032416d2c72a090a4e19b829290571b5c8424829a1fa44d421a8f7a904f) (q (ReplayFast.packedGroup 6 0x24ea49ec2ad149924ee54a892f94ea115454f4925849a0752491c0011ffe141482c491f833a16e442b917d0766537451095612afe245e280892491f71cd49cf48e3ab36209607281408c0708443014821824a0b7a3eacae505be2faa3e8c72308be19b430b86151d8902de12980ef08d2031c05b47b78c9e148a3bfc1f108f907862ef85e103c116f62de86be8efb1624b4f96a108f212c409d470dacae20944e588e312451af690993488c7f1094891444f92da41d21b6c299052a18fc1b643eb8e3e2312179c82128e5084e35e821285e3115457542df870615e40d64277a5220a6209bd353026e0a620f6c5b1146e28d20dcc2f10a3d05061ca869f289e1c3438481d904aa0a643748645026104de14a91c5238619241b640c5849a0e44add4087ac5e4cb447d400d828206e40438389028a00342d2940506920bcc2278b5f079633dc1ae839f16b62c046a987c510b207040e185b9029e03942948197021e064c04b80c503d900360a081b9010e0e240a2834911aa2a548ba8cf716be0d741cf8b5b001a2c046a987c50382070c0a780e511a204dc3084141810e16c40a0834907a61dbc2d2917506be07520a0c1450c46021c0dc8b5b19e605041f5844f04ed05061f58141182e247c564414199e60d241d7859d07120b7c2bc8a95028216e42dd84a50c9659049738cd48c970e0c2bc859d033a1abc5c282312536229c15b814f0f76526446842df85be0faea898a9485bf2bfc1528ac884cb081455941b9810e188c0dc826505be45d41ae8349019e235486183af07120be44a183eb15f61844072959b0bee0852308c111021e025c0f842df8c4606e42fb8a9e84cb021c0dc862304ca0b7c1a485b127cd0b7e49780f90692033c4a3827682db14c466c414190b21eec42b917d07065a040d680b905bd033e86181412a4a030c06781fd02da025c0c74265828a188c0dc93bd0b62192c13286110ede04044b680e91f9d09960278afb122e1df41d7859d01d2070c13982648c9706e431193bd01f2251c325477d84ee24f2325c277153517ee41c87c48373021c311814503710fae29d814907d50e4e04e8860837328941a48389277a06e446a877f07960d7417c8b6b0b320e4c2dd849f16ae2a9c99f92dc8727215c42c88a31aa64b7455842f98a820be20dcc5b103721d243db86b90d622da20dcc5b103722d9c35887b683730d2432593bd01f225041a48389037214a41e5839f05f2085435c8e4d0946127c5a842f98726028428d811105eb08340cb41b9a77a03e44a085990b72215c42c88a30f7606e42fd834907125a041c180b9035a04941c9893b0efa0bd433981d721150bd61a4839301f20e241e5835d11a20bd417c94290ea64764234816d005a027408441b983722ac23a0c59b0c53127c13445fb965a17ec59845cf8b3216e442b88a30fa90f8e1c3859d2b363ce42dc91e300110bce69985a484e70e1c2e74087810e188c139894485df0ebc4274273854e2f02132c5f715410856676853119bd021e4a282f30fa2188c2d880870ee608541754251829214ec97a42158722169435194ad04a25ada043c5b1072a1a7c2c788db289e1c348619193128e18a429482eb0b4a52b406c827305de0f8c1278265042a1d0410c942905da05b404b93a3010d0bae2fb82ea928f15e42ba85f715f9251617986230bee33224a1c35f06a652b42d242f38fa2188c0a282f291fb036428d890685e70bcc5ad477f8aee15e455742f385e62d2c3bf88fd12851dfe0278a1885e72d2c1ca944f0d3e55e45128943295a049c483824f05e607d417680a10a821dfa4a1c2a3165d25062bc85751551113e2bb844e82330464400493d8bee33a248ec8a725b9214644b889f22fa1e440e0885127fd2106341838510811f4648e86230fa224b4497c5f71a0924b615586228fa3330c311891d0fa20104578891f8af209da48ec1450c462d2c1558b64909f03a4acd47d1923a2a523c1c5891071188e0058c268bdf01942ea451b8142044a26ecea3014204943e8819685bf0494497400da2ea0d741a483892a75002e0058349071200343a481450b622cd452e82df07a645d41af94ad0edd0b7e1a4838905be31442c48149286e45d447c835d0a7612bc26e82f485bf146c56d859d06920e242bb827f22ea31a41ae95291aa61f1416f451baa2629721f5d54723190e4e2a08ea2801700340a2891f166a31041d2837b07260fac56d8a5d124e2f7c1c885ef18a205243118c570a5e312c050835b066a146c00587c51bb9188e006892717be17bc6288a5d072614a425790c302920e44a5681270d4616248ff933b049e07d4440809102da213a2f7c3eb15b60e441d2859d0aee09fc3cf831d066a146c3e28859038616ec4948c68880b127c2dd43eb87d62d0462843eb872614a42958c5707d629721c9c3a50b3a15dc2dc878310b21eec8c08991080a1bec1c98adb0bde40345ef4393866a0e4c0a094f5125a30ca2f7c391074a16742bb85b90c6e17bc42c400980ca00240d6400d828a003459a8c6711aa318414e862292770af40b788d0925f0d241c481c10386053c072818f11a2025c04e836526ea1a3a006c145001a2cd4633892f18ae14ac62887ef18d24dac619492f98821e5c07c859d0a52314463485750a62312c52e829d01422b6c4978c33068a05bc0ca812522d2) (ReplayFast.packedGroup 6 0x12f442b885922fa1eec05d43cd870615e42ce852911050506a90814082b715e416595210b3a01040a484bd0a7612bc07c82bf079a056c0bc836b0e9905e644b889f22fa1e440bc43cd81f21e7a12ac2550b710ca60f081e282db25a485583a50b3a0b2c0a484bd065216e42948ee90df6308c3a681e102da225a194c96921560e942ce885710b245f43dd85bf0386308c004c967001109fe2948913051e2bc212ac52902670a3c4894115a5ce244a05dc1af035a02f405d815b00cb070c0e08065022a04cc3d584d5132e05544d841e38aee0e942ce832502db05b444541e182921eec3e0880d114258f44c8833512b105e60e0816da2fa1cf40ce81c303b600220adc3ab191905062d888da814f06640c785292c7501060538041127904c61588d04814f251c0a080a7165d04665fb852b17f1029e0a080a71596258486185290232056c0988a4c82b7050405388e702320e543a190c302b60af41a293d512a606a40b7809f0055056e2bc814117e205b40f0916f1841029e0bc814102322b2c2ce85790b72217c3c988590f76215c8be827f072a029c5ff85bf22d256240f0814f024a0cd41948bf0814f16742bc85b910b21eec42b917d04fe13d45ff94550b7e45a4b2d81e100ca045401b80a702b505e60a08acb028204641ca816d06f216742bc85b910be1e4cac3833510b21eec8b4965b006e5154053885722fa16fc08a8125029e01940f0815b09ea0ca40bc8c2082b7056c3d98967093107861bc860f184905e66b18bf282db25ac0a0c16d07e605e44a3816d128204642ea81e30a52251cb2190c3144a04c61ca869f03c2163ca2781410e1203cc0ec81f104aa1ba423f81310c861c620f1c947072a1d0c34f81e1289e1c240ec825502620f345af85b90e36216415e834527aa254c0d492c904221eec0f19681244202e423e43cd872a513c0f0870903b209540988599079a1c6e13f81ef163618da2eac27f16950fce4a38aac82f305e44a3816d042b0ac45b24179928e256c0b6c16d042a175408c893d0eb2430c1f981788bab085457c816d042a17541d283770b3a15d438d832b10ae0cd4588860f2ba22ba22eac11904fe2bc210ac21511c60bde1568bb8842b238c0b68119042a099c294852b0a62175417b82ad17810bde49e83950e8620941a2816f12a60bdc0ca4825a1860fcc64945d58e7e0e941c18579033a1e843dc880b2d02561c12c814101ca36d4ab0830728a5099e39f83a5070615e42ce819d0b725154a6e8f3910ae216430780650f76296413385d4842b2094b20821512562a7a412c579104a5152194c2bd077624dc2f2887f0651238e494811902da09fc4719627164a29f4495d0c307e71a7c0a080b701e60fcc01548e3876615e44714929823205b413f8cc8879b1cb42f6427f872a0d241e6416d84fe05b41ad47a18b3a15e430785bb07b70e94495416d84fe05b41588ce682db09fc08c83950e860ac41ed852b02da341467987a119460af41a2816f12a6027ca6047a18af20e941bb859d0c1e16ec495880b2b0e0cec5e443db8af20e941bb859d0b720cac42b83351a0a183cae88ca284ff09fc1ed85792a420d866b18cc886b70ac4584427faa422bc208cc11912be0464565811918262bec08c835b12d60d841d2859d04fe09cc3d081c310b216ec4948c248f430e1c3dd9181261e06b21b0c3a5070e1cf42ce819d0b72515479c885900ca1eec52c81af014e0d821adcc230233251c1ad8aad06b6046457d89470f422d6442888590b321c6a428c38310a11e861ad894716d50d6e1ad81190f422bec1c1859d110716e443ac85910a31eec8c0900d0e9d1e8657d81190f3e16742dc838310ae0e9431b82ad066a1e8465295d117a51e863078d068f3f548466343dbaa42330a08cc119128e54845a582ad1645046608c835baa422bc4188c2ad157d046608c8a9d2a42331c67583a5070614a429585311a0e33dc66e80a106b60cd405080b7062206540b78ca506762f3a188c12510a645a420587a10f7104661ed859d0b620464a908773151a32c41d2832522fa228c0e180e50f3e08541888c97068a57423cfc0a1021a02e443a86810dd6521c6764119870616740ce8529059614ac298827f04e61e7ca90893d11060e9419285bf078a070c03282ad066a04649ee885091073324b138b251aaa558405090c30e3e03942f9894882331cf41c1918f280e1bf412d811887b754841ed8cc70562340a1edd52107b625b459243dbaa420f6c15883251a0a228c1888d551106328a1edc3db198525b61588ce70a5633ca4b2cd63153d1d663ac8b0092c3259460c42f7857a0d1417b493d927a25824b5d52117fd1f0e5658c2317e21f0c8c749698aee15e456649658a56304a4b0d52114f9257e4a38b2e85ef254caa3409585ee02544a9495d928e256ea908b4a927b24f451d49598df63ba226bc4d708d9255e8f393030c8a11721e6c76907992556b2096430a564dac64b47b7a3ce1edc9814953857a4f540d48852903f592c33841a98352207a4a7d63f0ea24d6a4a3c947129e0bce47b816502be2ecc07a83bf013a0bca4a7c947129723dc0b2815f01ea25260f88108928f0efc4a182bd02ce06fc1a293d5253e0844aaf918b2aca157c07b8853031e048c1f08049265a0bea4a2cc991a9633ba04fc541013e06524a1c3bf2abe)))) (q (q (ReplayFast.packedGroup 6 0xdfc2ba85990b7214a42988329092e0f141778335067a059c0cb80a117590ca60538cba85df079461782a317dd0b4e16980650aea045c56d42d395e2019456582c385462b6a15fc33715d10a760048ae285134f9444b427f8012321a12ac8c125b902ee2cb8a6b01762982128c4a30d5a1f4a0f1c59903c60954295825084ab179c67b4251825e12a413c80bb1949078eb208cf9025e12a413c8d0683c30d1c38241b1825e229c3dd88332ae2520c267846101720f9c23d413d80ca314409e8d610b3201940a2815b18d2315c295812f095202ec13c8c34827b01946b0811918a231a42cc8c57017630ca08bc065028a358408b815b027a2be20adc065077205061a38440827b2c4427388a72302153208bcd6100ca00242c79405071e1d645659515022e04661c7931c822f040c2cc8145042e045c27388ad105e16d42518b08822f2c345618aed0d6204560f48205214503e629582d281cf039c48e40bd817a0512053c14506fe029c34f80f9231655ac18c81670abe48dc3a880b903e20f9c1618123024a2c940d887b90f7a228c41a811525ba32d4aef8cbc822b30e4aef8c3a81f305146208cc917fe02f60cd92dd114e1f2c64640bb91ae352a053c5990336051405395652ad6059c1de80e5188202f439f83b10d721d8c45388a9115622b43c687e5105e02ec1259601054a0a2415b8cb7195e080c1f58332817704641f28bfc814f16640a2819b014e02ecaaf839f017a1ae43b188a7115a1eec073882f290602e407c8bfd0a36128c91d8bf4817b33141528c028177029c08180bb014e16640cd80bd114e03e45fe84a3023209a207cc7cb054a322a073cbf70f96322205ec599121a377c26c40bb8b320dfc0cd8cb5191e33146018cbd07520ae425186b1049614ac2da88571dae2002053c37f0336310c6148bd5187230fc39f85ff057256dc45387bb0f160964a41406585e6252a020c0b70c2203cc0f895070055002e5888ae902aa142a004c0bb1682029c03280bb059600240068145001601045b58aad144a02f41518b4a817b0b2c0a4834911862d4c297811716d9029e05d8b41014e15e403282cb0012051455640a781761c3c03282cb029200240068145014e14a429784ef07e22d4a020c2cb00ca0102053c2cb001205140ad806580ca02f434e80a6817b2d0405d40a78596002400680bd014e019400580bb09ea039c07c82a304fd03e61518cc681cf0b2c004800d017a14bc032800b075e02ec0a484bd0b2e03e40f040bd81762d0405e40a780ca0b2c004800b075e02ec0a4800d09ea05146bc83890692039c294869d022a029c0c98097027a59e4aa3411580ca02ec1658d7900120034073869d0a5e14a41c4800b075e052425e8597022a52dc37d814103c3308c565838702f2463a08acd790d3a14bc2948115028328441d784bd0b2e0e0c54e8a8702f21d3c340808c822b14bc3e180f998161bec74a40e7817635e405ec0650d3a078a032c2cb0012002c05d800d03c202f403280e7054613d408a40e78596002400680bb0fde03e45f840bd859602ec5a081e10012002c2bc8af105462b2a032c2cb01762d040f087ef0012002c1d784bd001a165c27a959b0b723ce4073885710b205548be87bb02820a8c57287d52d0202f4032414181762d043f781411589078605d85b11de20d246a7835d0e0902ee1658009028a02ec0f093bd1559078616581e104aa02ec004800d04a2078a12ad23315f5094627a93bd0eb1078e165825083c30b2c004814503c202ec14e8aac83c302ec16580090016078414e81e30aea1a1c1518ac683c70b2c004800d09ea02ec14e875903c5078600480bb053a1a44165800d00160ebc0f083b5057a13d43ac83490b2e05142dc885722fa4a0c3d741e189ea1d643488f3902aa2ba205dc2cb0012003427a81450176590c2bc815b8b9e002a05dc0bb05960024006859709ea002c1d781e102b60504294852f0a5633ac66882a3164a0d2426e41e185960024005800d09ea056c0a081e105462c920f0c2cb001200340a0852b03c20d140ad839509ea002c46a8ce70c965902128c00903c70bbc00541e18596002400684f5028a25540a0415b8596002400684f512c20506165800900160ebc2bc884e81770b2c0048145144a0b2c004800b001a15e427a85b1269e0bba020c009028a2cba004c0090082251c5a08aad017605040ad83790af20104004894703c22dac5ad816d10ea349a0f0c1410af200240208149128e14ec2578b6b0b1214e441c859912062d4a0b6c5290a5e2dac1478b5282b700244ae40bb92be00260208b4101760024188800900822d045654009801202ec1bc8579074a0b2c0208b41033a12f40a081330e7a0c940f181db03c214a41f1414182820102004c0bb00822d0400487ef068a05b2004c00917e2306407cd36b1849002605d8379059601045a084bd0a7603e4004832902670ab45e740098596010407c84af0a7602ec1bc8579074a2d042ce84bd026616fc0e1815b03c200220adc04101f2308a099c5790f8a1e0c61140bb80822d04a908af100822d04a9080bb0fde1a24128859d0266095402087ef2a420afc5a08689068a21648c0874d0df6130a099d5210fde331a05dc0411682548457882cb2a421674020857902b62ffc0a08cc7079a02ec09985b881772ffc1c185790b3a) (ReplayFast.packedGroup 6 0xec40ad8ae925ba2fc40cd8009013e02ec0a283810aee1cf42c488a7230258043a782b70d024664490888082b70e042bb87251a96229c8c0874f0e9a1a0437d88b303a61f2c0ad8c0a83a7066c76e849f15e9069604f8283001202ec0a280bd011204f42cc8ca7070215dc39e82b907522c44612819b04965804403885911421d3c3a686810df622cc4048cde827b0e04634813d1866066c1c085770e7a0ae41d68d4b17be229c8c0878b04b61d3a0adc52f0e8104f62cb84f50aee056c45388ad230220bc3a7874d0d021bec459880915a1045619b825c817b16248c595650632059c2b080ed0d6e23343a2802b038e0274afc4089813e022405e8cf701c716bc0b4853b095e147c95980cb0d9a529a05ec09f001202ec0448c67028a0a0c6838b0f194a066c1d8873f0572352c45396011845022604f80bd011229c43aa80e319720a8c60c40e3813e02243aa859914e2002405d81450506038c66483b1102a1d844538c8d15e2066c3e58bfe81c702242cc869f01c604541518bf0822b002404f80bb027a0512071cca70012027c05d814506ea0e8c19b80e30af20cac9f6852f01723be466f40e385062c42044c009013e02ec0a282830b62040c0d281d3022a0ec40448d610b1a038c45386850336326c3e58c1881131ddc04481ec822b02ec08182271ac20e3c2c68c9d183622c45e1821703f60452113c777011232f20e9c1a50012027c05d8103028a0a0c2d884f50e66074c0f68217044e328c5f882af1741089e6a588a7044e066c3e58c211a96229c3e587250d5e1f34869422796121c943578f0521a61e1413241ed8e661ddc48841d3834a002404f80bb02060514664838f1162085c0fd8ca7184a4c1408a8bd0834b002404f80bb020605142d883c30eee074c22880898e8616240d2808883a7040c0e9813d0556328a0e9c5b107861ddc9829090817b02f4004809f01761d5447c41b986aa466205ec009013e02ec2d880bd0372074c6b08c5683a71d0c2c481a518761ddc04441b9813e002405d810309ea1ccc6348c330012027c05d872518c2128c3569146817b1d0c2c48283034a16c41e18777109a02f4044c5af2abe05a429d84af0a3e4acc90f83530c9a022205dc5890cba23dc17980b7017615840b2815f03ce05fc0f883f91126016205ecad518b230ec05e8c54819712bc43940bd8af20f7205dc65d11ee02dc2af816502be124204fc09f01762a3204fc0cb013e00c40a280bd017606ce52e85e71539050635c86ad14b5032e04f80bb017a050454a90b9026a473406e956300fe55ac6b085af2c0a032c0f3839b00620024525869f289e55a4aee81b90be64b944a74141828200c453e94050a4214ac2cd857504d229720a0ca2d00635814018815f08ee079a018c3bf07c2073c09a8031022f157c11340bd953e02ee141809e814f00245f2409f813e029c546409f814e02f404f80bb2b921eec42c87ad152a358453e40bb822e05141df81b3028202ec0b381190e3e2a542cd87ad23ca23120d9c0091ac2298a05dc00901762a520a0c00914c5045e08b8d6114fd045e00481170f7621643d68a94813f02f40cd8575014e027c0a295c90f721eec45188590f5a2a540a0873f0b360e9c6ec8d3f0b76038c38f85292566129c24387a882830f0c527409f817a15d405383bf0282059c54f859b05a62a5417795c9025e57c43dc87bb1176228c42c8335067a376469f85bb0dc21c7c294832d07f61834aaa9281147a07b416281d30366027c02a847885df002452182ad145d0b4e1d3873f06f2066c2ba80090a561eb44b7885b10ae216419a871f0f760cb4ae481af056e200412c8a42828315d40a082d3025e22ec19b8a7485a7002453341e3874e1cfc1bc819b10ae216442f88a30f761e4c6ec81af04760c1c44c41418012045c3dd880d0282079453c4141801229aa08bd5c914d502f608b80bd014e05020adc4e710222b520a0c575142a282c50386b91ac21d646bf4117817a029c50282a3140d02f60538a53152a029c004892f017a2bc42ba8a530b320efc3ac85b902ce12a442b88371146045c08c871f0ebe588c245834e82330d1c47641178aea294c2cc87590b72039e42c87bb0ccd02f656580a7055a280a053c06501ce0ef40a080e7022e019405e81190af2056c61c8bf725ba228c05383251965056e0a2837f18a2462c2ca82a30d72532c19e8b768233019405e8c53182a0a8c65a40e7822e066c0328145017a039c6b08ced023232546078255189d046605e8ced08aa325a073c19b028a078c08c8cb501ce30e208cc14502320b4c19b815a85a7166caaf839f06ba05a4ab18579117618dc09285292a6a0ca40c841e3828a066c0f18cb518722fdc656862d1911078e0f18c0f0546313a0f1c119027a056e5f682a3185904f66a5917303c9046662982a31829045e03280bd158e2bf4569811715ce115457b8d6105462bba08bc0bd00ca2b4c56382a315de045c08c8afa817b01940a282d32b921eec42c87ad0f72228c2ba80bd027a16642dd815b1ac205141778a7103c50bbe6b084a309b102f60a295c90f76216440687b9114657c41bf857505de55ac1ca80a71882300405e8cca872b557c1cf81692ac655ac0a281e5078a206c19a859b2a0a34fc38f8529116e065c194c09d08110bbe0a295c90f7621643d6880d2be2)) (q (ReplayFast.packedGroup 6 0x1c0658a7c82b70ecc39f8579033639342dd862710ae216424987ed107104663dc87bb04b659ea065c007149a0974131859d02b6001c004826714ce032c54f811904b60c9454e40cb8b3a1d2454f80cb0231099e2ce800914ce2a7c08c825b0f721a5a08cc579033616ec42c885f0f761e4c8b481192cb5098e0188007144909760038a1082b7001c53e800702b629320b6c0311449056e1588a9a82a7244c40741159886076c65540ad87621ed2003c0ad003e001c08a815317fe00c45a6816d02b609742928cc684bb127c654415b8266067c2bc825b0f72056a12dd17d114614f20f6c73f0a5e247a0cfc49f195505b62bc85bb10b21eec0ad4153815a2bc2099c0a10a8e0fc439185890d3e0ffc4594115806202b45a540bfac560a14b3240ad803e001c05f813302a604541758547051e02b4634816d033e315a0b6c6230b3a04f419e8b8e822b04542fb857903b605b208ac57900621e5c63481ed0c46045462b8c3302de233430840ad8c4602b45ef41ed8e7e16740ce8c4b093e14bcb32962b0b6e245c33c416d854630320a9c133017e2b6c2fb8b10826707b405fc01f000e02dc0b6859d04b615e40a987bb10b216e4294825d01420fc4147820308b21c8c9a9877d05321aec05f8133184509762bc859d02a61eec42c85bb0f72127c1ed8cde84b73ed457a8009053a2b2c24f9693157d05b605b80310b3206942bc837902a61eec3e08859114216e42dd852904b6112405083f10406116439193530efa0a6435d80bf02da2d7212dc49f16a5007e00f8cc304ba096c00f826284cb15e46b142638af20d8212ec01f15e1096e00f81d683c30aac5ef413d86f2078200fc13d003e308205ec0bd19e509560048c8283c31e9427f88ce827b078409e82b10af2358c1598b80840702841f8853908b2102c0e341ed80622cbc01881eb85462cd209ec2b30279078e2a395ca83c307840188b2d055a2c820f0c2b100e300c45974007800e01c465841db875e03a424f862680e3001c0eb868700e200242ce8c6f2b921ee43dd917d114621642dd853d1991075e0188b4a828f45f4451809389c655fa038caf1000f001c0218071014e30946098579074a167449a95c880e3010c049807105ed04561bc81e50f42202a086c37905720452056c3790af20e942ce819d001218dc79c85b9066a053c42b88590f7606b40d78125059a0b3c12c819510024f1c72040718af20e942ce95c90f721eec8be8859055a070c2dd807117a1024e021800918fa0024049852b0a620de42bc859d04fe02b42dd83db0f7206bc05c82ad021a02845ca40ad8e7e0de42bc83a50b3a067442b885903c645f40ed87bb0b7e17bc0e1409384ce0ab45cc40719146540a021c3111595001e0f0814703da00c44a081a516da2d641d3873f033600c42cc83752b9204bc29585310f721ef43dd87c11176228c0ed8859066e0cf46ec87630b761fc435586cb04f60a6410186330e7e123c24584870f5212b425584c1097e1ca44428887111e223442484c50fd61e749958871056a024c003922d03d601c4309826304b602b402184ba828f075c018814683c300c40f08941034a1b048b78b64844f002463742018562320a0f6c03103c3002459d41d7806225040d28b6d0d8234fa0d2c0311559056e829968082a715e4829965a828f002459382ad163104f61ad8ab28257075c5a9405980b251c431a40f787ea13bca3d8058816b49d48ff409f8b1215c423484908113054c4534031813e02240188a952ac603dc29d84af0b5e05a428f858909c201fc07f83f1016903de29d84af0b5e05a428f83bf248a138403f80f70279011e0e782b9066e04aa018c09f008e35e404480311465011e02380891499032e54e869f019504661be873f074e4b8c45240478112056c0d28a9f0232501404f80890b12284454e814714ea059c8c583470abe158424f8047150d051e044809f1a96229c8c094070d02032e06583088233027c044815b034a2a7c1dc858909ea28440a381e11a9629d40b3918b119a157c96e811914b9078604496950b2e027c45388ad230220bca0385b50d02032c0e94147a80a2a7208cc3e102320c5c0a383f90c9e4cb427840478a8e490c0cb8047123506960448a7d0012022454f81a5041e078439f96950b2e16c41d38a1103362a743b9845514ea299c19f83252bde059c2438dd9040240220f0ca7d0b2e5a542dd885f0f2621648c087bb0e7e0e9c4528a1103360b7cb40900d04b21d3c3c582cd14d10696004809f0112056cb4a85890d3e032c0e98a111a4e21643dd9681017224bc8c585610902359c4c740cb8a8e0d8a023c197008e032a0adc089013e056c6bc80311495056e0d283b90b6207840ad41a583da069427a8089013e16c411381672aca1ddc22790090a8e420427e84ff20ce00043269348844f15e453c881914d907b60f681a50112027c2d8822702ce462c466855f0eee113c2a394e5028e0f845848af104a30aac56d4227958a328c1588ae483db0ee40d285b103c22ba20e9c52f150d0696180815b811224ba09ec1c729c9038e297872504a1032e1f08139032502f62978cd88177558c07880ed038e05a429d83ed0195022604f8009050602ec0a280bd01c6022462b8cf919362c0460c819b04a9022604f8009017a038c399808901760514141813d034a) (q (ReplayFast.packedGroup 6 0x2400581d714ce365c44f87910cd507869e1852283af29a43298a1282a703e40058a9c81f3001ca02800b1536002c0188a250aea2592005c0072a26001c0058529001203e40a980a11f6a044c0d2834701524abc63e81af1771054e00580f90012054a0d8c2f50331054e6688c7d0a52054c5dc819f83d2051e24f902481f303e4003800b0a5200c400485310a56051c0508fb5022603940d28335068e02a4957819f035e2afc5d08993179d06be0f48f23045640720d2c0a105ea3a8a0cfcae31676321463f859d04e60be40e18347075631b20a3c14718ed03e60039405000e544c07c819f034a06c407c8cec834b03e457c41478cee2bd207cc00b0a62067c0a380f906fa001c0eb8227034a0cd41a381e1194606bc5e441a590f657243dc917d029e05bc0d2957f12a1089e12c8b0883af15d457a81d719b106962ce92f32b91067e0188b59044e06940a380f90016001c0188531033e08c417c422780622d64003838f034a066c0a380f9001600c42988b6516a608c45b6859b044d08c61be8335068e2d0c3ef88e4844f0df4942887b166a05bc11882b91685051e11380f90016001c01886910eb208dc671852f19a214a4b208955028e0d1c3dc88211d4508de29595c904fa33ca113c00b0062590a0f1caab0a562aa207cc00900622cec34887e081831f7c0f140a980fa255a005c0072a2603e457d8007001600c4054834702de0ed498e887b06aa0dcc196871f018208dc113859d04ba16e4af88857250633b212ec71d16221e1c3a64237806203e400380a9001605bc1a3887b046e03060048b3b033e2dac5b68b590b360302054c0f9000e00c412e825f044e2bec131859d033a02a42dc95f110b2325c62887cb19d9098e1db837d0b3a02a42dc95f110ae325c0bb8cec81530df438e8ae9157e02a48e4874c84bf00c407c825d046f2bec11b425d80122ab459d838316d62c8c0f490a903c70b745ac40f9800e501407c41af857207a416b40f9800e544c07c8009035e09740f18b0884bb03e40d7800903c609661578abe835f03e400481ae84732db45b28b35122a2d4a07cc03116ca0abc591403f96da1ffc5ad400b806e001c018800900162bec07c859d046e0df411388830e7a16740ce8af91602365c01f84a9112e1ea48be88a304720d1c1da931d06aa2c44a3a83b30ec2039438f825587f6184211ccb0115d212240de42378b3a00246428ae3070a220a113c59d15f62c3c67595592b9103e659d8b5916b62ab407c8b6a833f2a9c3548b5481f304bc07c400b800e5014003838f0012067c0d781e3263a002a0f1c59d0d2216e442c87bb0cce57240d8c26519cd002e57c800b160106be6418ae304ca321a0cfc691000e0e3c018800916762d645ad8b65155a163c5b684a9036247dc6a58b352a4e2d0a0b1c61d0e29054e6b381f9278e07eca3884df0e1902a61be81e9015104ce11c82371ef5042e2cd810a800f04cc0038a7c826704cc0038a4c8267001c1568a3a822b380c3d6410b874e0caa06fcd4b0df6525a060c49f0fb102a619c82d880874c841994007800e00de45f83571dca04d4b0280d71a5e164401880370fc6146c089809729de041201bd37510c2042a00fc53b2359001e01b8a7d000e00dc0188b4d0152039400f81e303861f244568802803f002400380370086007c0188b4d0152030408a820f0b1215e407280ef01e6071c09983b32ac2566c3e285290f76037c05c938907f200ac2598839198d04ce2c48579199614940cf82270b76099c42c9253110104562bc80e50d3e04cc0b1870b01e601ec03f811502a636d429d8e7282c715e41338c6f06fe089c1d995611b6a566c3e2871f102a14a43dd8163035e157496a4227833e1d6c64740c1815200dc00f8043000e089c01b80430182331caf88cb0844f0394664858f0d3e15e41d995611b6a566c3e287c90e3e14a4b138b2517fe1eec45696812a5202e4355847f08fa1ba4222926c83c70ecc1d78c4283c315e40ebc27d2b91030601b8226815300dc0eb404395e200de02180371499010e1318031006e010c2bc859d000e03941d281c322fa202cac487c50f7645a4b2d837903360024156900d04b2097c05c9615145e0b343c5827f2c3237b201bc043000e098c2ce80e5074a070c3e287bb22d204942bc94550a5245f44059589066a4e8c3e480370152030405385c92b9207946118c1317e2099c38540c1806e078461040a98af21eecb2d80b9074a0de4ac491690336002412e82b105460964806825f0c460b341a8827f2dc21a7c63340378b3a03941d281c30f8a1eec8b481250af25154294917d1016562419a93a32cb600dc05c83790f9258ac0cd800904f603bc0f182550d96029c2e4833d059e0b3415a87e910f21e8c2e980c101520d4413f869f184509562bc87bb2cb602e48b4812500120954ae481e5050a4e241fc802b04ce2fc2142c4a3182109562518be283c70e941bc859d01ca070c8be880b2b121f143dd91690af2596c05c87c92c56066c004825d04b2403412f81e304aa0b341a8873f04fe1a7c683427f88fa359c72442558012321434f88c683c715e4b2d82b1017245a409282552b92339c24f81e319b1098e131807084d30104133c1611199098e1568031164509762bc88ea84b70284448410d914e1f1442c80930b71032e1d0810c800f) (ReplayFast.packedGroup 6 0x19cc5e880f10802081432d840f21910036053819f006e15e42d8859b015a02f4006876f0ce602fc84582e510ae16e421c85ba817f2d941548b22801b00dc0cf80a7015a02f400680370af2076a006c037033e029c0039697015a02f41d8873f0af2066c5b2823916862e1400682b9114e0dfc3c5824903a902f62bc8c611ac62cd2056c59b000e5a5c01b85791ac202b405e890f0a5e0aa45e040bd8b3602f431440ad98c230cc0718c56814f067c0fa81ed033e00dc2bc80a7015a31042b58cc2815b15e40e580bf015a188a05fc49f017d029e0cf81ed006e15e40d780ad0b36241463084a5014d07d66648c69055634120f6c007033e1a4a0e5cb6516960aac59a41af8b3600dc2bc8c411986243c48980bb2c4d02fe2cd8579017e16ec3328c66834b0e2ca56419f8122001a0bcc1db16d90036297800d1675049e1c583b907964e640b2815f0302219a011c3b10e7e008a01bc007012200da068c345040d0246351812701ee23f406c8071244a072c087811308d252f2038c6a3024e03dc06c93f2806f001c2d8803700e203445848071006e001c2d8809101a31dbc04fd1f506be23ba048c00701b2146c57a84a501222b6c038869d14022c42048c091013e1674003807110da2c3c251838100e2001c4368037161e16c41c596970d3a531c6ce83b72a42093406c91d706b2146c435826f0d161a041b8867315ea18bc07295d3279e03443a7870d13ea227c29486ab0935027e003886d033d0246003803710da54845714071800e530c5848071000e00dc06c91a90d4e5a7404882ed27990246a61874301b246a42c786a710ee5a740ea83590a36040c9e683c7049e0f549fd80910ce60424009800f24ea120408285611ac24b3404f875920f100de0039171006e2bc206dc8570c1e46246514037961205e401b80db0cae01c412840db835e128c003859d06ea58ac2dd80e50566217c3c99587066a036c15f4071924a001a01bc1a503da15dc01b807083db06940d7c3dd05562b7a0d2c007033f204c556417996122b8c0cf8179125a001c1c881a5056617d20d2c59d09460f74589837b1b5203648de419f800e0e6406c86a7235e24b20bcc00700622ab20b9c34512a505b62cf849c82b715ec110414789ea205208cc529051903de45c95f481a307d431040c581a20312042c38d010902d65d989008153069c0b9400d85960032053c579057501c656e8b0b05562bca01bc693000d00c640981448017151c1f8968f0b66049405c80a91d2a187405a4007800e00c45264007801603e40188c0b0062002c0a38007184601c42ce8589006e309407b8c18800f029c00380310231051e00580f90062302c0538071000e00dc01881190a5e16742bc8c230e7a247c6124119a80a3082053c0370af201c46b18031184901c60188070806f00c4003800b1af22b2a018c0a7001600dc0038031280a04642a3828f153902a62a38e9529ca12c438a403182322a6c0538031023202a2053c00b0232029c0034119801600dc07cc0a11f6a044c05780598142151c1f8820308b2260422f403b8142151c1f887d0806f00ec543803100b200ec00580370b3a15e454f858903da03dc54a403780762a7407c80368153099454f40a79af2284201dc03100b215e42ce803b014e214445387c510b216ec29e8cde814f00ec0038037001231dc5d88cdd03d2029a01dc03100b215e401b859d0016002401d80a910a2240a054c007001202a40188383000e002c0048119066a0d1c0a38bcf194a07a4150902f18ce0f1c683936b02ee33dc3dc87f30a7612bc16f82d902a704941b54147833a562c05381e917a22e845c787cb119504661e98769179e07a4150901f18ce090419c8243250a3c8c652902906ae027413386e50fc65232054cb97190a562c150862280b3001c0058d7900b22bd2053c38f0ed21d5a02cc00700b2002c6bc80a7033e2afa053c0092be90166003800b1af20a7201dd2af28ee359c0fc81fb278e00bc02c800f0bbe571a01bc031001600ec01b8579014e02a45d78d63176902a62bc859d01522f345e581ed0b122efc07bc53b093e056a054c59d121209945e940a7806200dc01d800b097a00242d880a7015207a43b79607205d02a61c185790b3a31e463a8c7b0c720ecc0bc40a7806200dc2bc803b0b3a002c00485b10ce61dbc845865b190634140f481ed205e33cc29d802e806f00ec0038031001635e400480a706fa00dc55e8ac30bea2b0434186ad116900de00380370015029e57082af156900ee0038031001600241c7858b2a2a029c054867300762f241328bd0807715e40f4803b19b2358c66f403ba052196c682803b204e109c811920d24b100ee1d985790b3a14a429d85b91e722884679885702aa14146519023068e483401d40a9814e15e43f040379af200da053cd79044d00de1578b08806305b4003800b0062002405380a10a8e3ed408981a5068e02a401b8b3b035e2c8a053c03116a600c40048b3b0fbe57d40a3403783f24abca3b80f68017002c60980370016293201bc0370016054c053859d0aea08c411581192b9108c60058c248457002c56541d786ae52320a9c03100162cba07cd405000d002e0058a8d000e075c07c80090016299c0a987011b2e22743fa822b03662a7a115c37d071a4a14a9983351476543c53a41d781f2))))) (q (q (q (ReplayFast.packedGroup 6 0x16b4858856d22d5013e52e808d009e1a6454e404f91d2008c046820914f9008e0278a5d00464824515402380462a7c3a481b31519013e512802314fa35e4086804f071a1db4a3484f50e660b2c3a4871702f203745488a55003a29ba06ec1010e021e647eb4077aa9a06dc0a1826701ba05ac0c88077047d043601b800709ea54cc3b2410b800e3172073c0072b29013e011804f143a286c5118d79143e28a42d085531bbd013e52e802314fa35e48b88a9b153e2a34526857b1081008e54e808d0d322974474808d009e2a742c88023273502a60038ce4811b001c54b404f809e00dc34c8cc6809f45c45254037800e3302011c76b0bb100360038cfe8017001c68040098672276a003c023000e002400581f7015207ec003808d00120e4401180e7001a352c8df88a6801b001c0048023049a0034027800b077e00dc53a40e7801a0742054c0a901ce15e40fd83a7001a02340858d4b0e4a22bc4b1879304760cec940410b83f602a400380e70af20024011824d001a013c00583bf006e2062073c1db161e001c00480232a4216c497d40a9800e00240119521001a0934027800b077e00dc08a808c806f0e447378167068a06fcb7f93d68017001c046800900460e440fd800b01ce00dc05491bf114e1ffa054c10b006f001c004802303b6039c005857703f602341c8936b03420432005c1fb011a00dc00580a902b2039e0038009004654842d8868d01a102a6003808d001a0024011952126d60224646837902a90226193836f01a1002e0038009004654842d8800d00164bec513400b800e002401195210b62003400581fb011a4dac97d8a768017008c0038009049a54841c885b100161dd47158e2d091900de0fd800700120034027808d004654840ed803701122abc552800b2cc20e9c4a081e28113001c0048023011a00340ed936b0d46333c0688a08806f001c00480232a42076c2d8803725f62aba01bc1fb000e0024011952103b616c4046936b25f61dd492b8aea80171d0c05481a8800f0034533800d006e074c07381db0046001c046804f071614bc34e81d1036a022400591bf10b206ba005ccdd00161ee44518d4b263a3292044c08d000e0e2c0ed8088836b02342978007009e072cb20403783a206d40e980e7011a14bc0e580370119072e66f85251a0d00de54e8037035d06d6073934b0119045605f84d08217076c55640e7801a039c08a80230b62001c046810b0af2349c42c87bb0b6602e40e5808d0216349c42b88a3036a352c42c81d5232e25bc64641d5811a042c6938857114606d46a58ca4836b042c2bc808d1a4e21643dd85b30172001c01185b1036a072e8eb877b298d06d6085808d1a4e217c3c98ca703ca3322085c08d0b2e076c08581b5011a076c17841b58aee16e442b88a3028b352c5744115836a039c54f81d1011a349c01bca7d074e00dc54e40e7822a05140738023000e02340ea85791a4e21643dd85b30172072a0eac007009e1ccc04681db0d6a00020a2c023000e269c073c0070732039c2c58023028a1a4a0e8c1db1421045608585790046001c0468d2710b21eec2d980b9022a072e35391d6822b008c2bc85b301720744349410b83b62c42073c1db0046074c57d810b01ce166c2dc885710b2217c45187bb0f2604541bf808d0b6657246a580b9128a001c1f791970d0208ec8eb8c888217076c0e98afb01ce166c2dc88590f760454ae4837f036a072c1d3810b006e0cf45dd41cb83b6072a08ac1db15f2074c0ed80e70f122c3a073c1d303b6045404680e71a4d04560ed8afd1626045404641d3800e008c12695f2836b008c4d3800682b311545a14029849a0eec28c91c7042200a40ef8270828b1a843ae824d2b510236003800d0b49008e006802314b9022698e84550e66000435a81b5192d008e01181fb000e0e2c00685a5263a0562011c1db040607d40a281fb001a001c2d296950b360dd41558a9b0d46075450880231a7e14a40e992dd011202320eac1d50b49080e0068a7c8047066c1ba83b110ae216442f87bb0f265a3c01183c483f7003454f41b5836a57220fac00d0bb907b6a1795c883c7078c40b8aa2821b16740864155801216942cb8a7502aa1e9419d8a3a83530e441a281a902e60af496493d51089055e393815709a5076e8b8800683ab2a340da866e83972bc465880072b9216940dac7bb123106be2cb85770b7214940e941a1a37e2ba20cfc645065d05e63158a9e82b3115453a4147a55e51dc0da41278e7e1cf468340e386aa50aa06dd259176102fe0a38cc8815b04ec37540a78d4e4fc2011c2cd004500de1bf88591d1a217a006c00d000e00c606c851a805b079c016400d800e16c40cf8031049a02b40068cdf033e003401b857919520f7466c4031801a337c0538007001a067c6258cd9170a22b43e4803116a6558407281a0806333643579697192616c40188d6107720ae4669870517620cd40ac40a7801a067c6258ca905563362006c19f000e16c4006824d015a029c0cf8cc91a0a02f61598bd0814f001c006824d033e16c405380ad8716075422140a78b3600340cf80370af2029c25285bb10ae228ca7e80370af2001c40983dd1695029e01b80071026166c2bc8cc316ca0de406d8404801b067c01b8579000e029c0068c6902f25a5c6538d0518d235840938cf9042e) (ReplayFast.packedGroup 6 0x89e06c86a308f90886229804b07f9085e6fd8243045208d4120904f2066408444d8f28842b41dc27e905c84130eec3968602800f001c43e4207800e33f2101c0071179077600381dc8403001c4644057800e015a0fdc00704d907de003850283eb001c5b141ed800e32820f5c0071e0107960038bda83c7001c61841df800e33c20edc007168d07560038bfa83a7001c5c541d1800e2dea0e5c0071749070e0038bc48383001c56b41bf800e33ea0dac00718bd06ce0038c1e835b0ecc2d4850d114e1f146aa81c10e3e1c820d4c1490e1e13b20d1c4cf297213320d0c079082505ae2cf84a90a5a10042844139800e1d92098c007160d03a600a8036819703940b540c18b420e9c39f819b037d017e1dd83fb008100560038015004a2c1c003805f056233ea02fc0071a02015c3b9805b16c20a8c0328c5c80b7001c1d3805719fe3204af795290d5603a2012c015004a2c0463f805b16b652041518c5680b7016c67b81a1056233ca02dc19b2be20c940658ce322fa326c13380410581009600a802500be016ca4082a30181037e1518c2680bf0094a4094a9002a0ddc09380610586066c02f8c871a0e31a46538ced04960cdc15c94850369017e00a802529020b0c030805f290216b4a5494ff0a52037c15181a318cd037e6528747192d017e2d694a918da31f46a588a9082e1e34a458c76804b0054012805f01be04c40d0821482630684100813108aa1cfc1d2819b0562328c1348ce70afa57243dc917d1146210c73d84932a51037e00a81eb002a00940d080df1a0a0a9463440df8bee03061588c6080bf06841ad4025802a06b40e581c306ee095c0128b6b16da017c591833d0181017e2bf85450b02017c2af804104ce04e45a180df09d900960e881d31a0e06a467581b3004a57220e9d5f105ed07462a2858100be157c0e88269035107462d183a50afe0c9441c917d101a39ec0e0958901ca053c19a885483970a8c49341c38336049c59d8c85190e0e942d181bf8afe0c948be88a31cf655fc6aa95290a02124c3d441ad8622005205ec07f275d005600a80bd002a06b20dac7f305b506b661288b91a0902c605882fd0001024e0508672802b005404981ad036a06fc1598bce837f0e9caf79584836b0acc55f41ad81260acc5cb4093800e024c67d88b9183903a63758681019217f2049c09317ca22e46414093874e00540748c191596308c2bf81ad165e57c4af78c130a8a160402f855f10721f1429e809320d106b6a5485ad29022fc402f81a281d322e407441a996d60a4c65241a383360dd41d3873f066e0ae43928d4b2b8a229c4548c510f161fe4a5940e9874e1dc46818b0919e615fc0748b652be257bc673854528fe1604840855f0bf6024a074d4a910261ccc6518c61020652748b34015834606a400a8c83055624946134015800e015c07481ad000e015c2c28ced19f22c440da8b6d074a168c33396210f72329c8be81c301ca00549208c68836b341467c8019102627dc207810318d2337c98281af8802128488d40e9800e015c0d781ad01d22c0467181b3067a2f02074c1b5000e015c0df892501d206dc2a48e1c836f0aac62540e9874e03a415581b718a103a656d952b0d5e03a4455878f02d906fe1d38b59155a06de0f694d4836b16841d38ce716ca2c24ae484550f72328c8be81c301ca0054a3741b38afa19ea0d7c00700ae16144fb81af23521a9c05386630d8d06be0038057035b151470e41a997ca068c61283750352304c565812f0afa06b43dc88a32b0a30820d4c00700ae16142a287e7251a17342af8561035230645658b2f1842302c14984a1080217dc8bd8bf120b22f7c07283bb026d06a61f88e9d0ea613a20d1c00700ae06863b392ad29ae29042a2806f8d3e01bc3a884f7246d05ae2d38e7682cf002454a805d0119051e003826d0e2e42520a1c22302b104969cf8522823319a408c8125105210c48844125887a598a06ec0070e2e09b487640c9800e1a9203bc00719ad011e2a98d548053001c64f40098012550404640098012299a011c225179100260468023005208246bc9489024a011c06480090286037403b90a91686056c5ac4077805235e4011808d019208240238009291204940a180dd0e2e0c342c383b322e2051c03b8a8d03d213d4399870102f242fa06ec381174203745dc4143994e33b41228bd080132dac5e78ca50012341a064d533005101de6108c131b2e543444b4047a9120edc3b583cf03161732014c08d004600a453e816b14ea2a7c51285ad077e011a014c08d02ce52a453e8a25011a1a6403b8023011a1a6454e8a9f074a168c0ce81270b0e2a3430584a90af6225c45187a90ec611843558029149a581418a8487204a07a451d40778a8a050c2c380768053068c1cb87bf019200a203bd4ff00ee157cafb416b94ea21a454f41679536059c1598a3a82cf330c8b88bff055e2ea206ec7010af603720acc007178d05560038c1c822b001c5b04023811a55040118a6681bb4f2c3a6404f800e3202011c04f011a008ca54884c809f013c08a91710046023406e81431075013e011804f011a037409285ad095209e429494fe822b13d4011804f011a52a410491710e920b2c39980bf022a03740a187170c4a32d46448bf71e1618b208ac023011a08240278d97021b201444b40dd8b0e)) (q (ReplayFast.packedGroup 6 0x4d66b0813881bf15fc42082aa800b001431281fb03562b8c0b580d71dca037c05b8113026a0e4a06fd4d301be2f920b5c1ab02ce2b8a002c25915c6299c0fd8c85000a17e42a7400582d617c464281fb000a321a12cd51314cd001613f8c27000a00ec0b48c6d17ca1db412c8c8284ff321463e857b03f60074636969717ca210447f825a82d707ec0b5948114cd05ae0fd85ad18fa3214613827f1afa3584ad380e50a9e053c1ef8417190605ac63b42838eda290213fc1ab15c609a614181668357299c31281fb0356160ca9b802484b7320c681870119cd094e1a9829a826f0374006403b849a011c1db952129c64cdc04e81070d1500be017824d02d21db41db80470a8a237c95b803b026e0284b3387310453480c4fa4137876e05a43b6802f049a54bc1c59521008e237c95b87330a8a1604013867300020844821837106d23e8437a80ef01e6196201dc6bd026d00be95b83b700760d5c1e5825306ca05a43b695210a8a09ec01780db812e08a2017c02f022203cc145825b104619cc06d826384fe0a34144829d1edd0846682949d194500eea9082110b0205a43b683b72a5e1514020803b04f613b40d3802704c60fdc38a89d5058e47141e482570535098e7a1933b1f4e17042364211876e02dc1089427038d084605b811101e6071a0b6d08d0da205b20b4c3b707a60f441aa8168836b06d45e741698dc601042e6855f030a062c091410980a2044a042c5e32da1011e0428047263a1b2c0b483b7021254bc1ab838b0ba2084439785e30ae619b4948822a808f00140b4810929021c7c134834707a649c4a508d0516ca011c673420791c24cb20e9cb21179a2edc0238bca810b17e40844005a86e0014a898ae2800b0424a409437167605a438f943702120edca9781d3064600146438d55114e46046da80e5052a0d5c0428c8310963212002d437000a09345f2400582120edca1b8005080e2f92002c16903a60c8c1db8295000a039414b864706361c7ca1b8db517d21afc1c591fa83a704241db952f290205a438f9437236a49c464181d317ca321c641871f1aaa491c64241e38a92146c05082570221074e59e8b27167e212c44b88a3236d0426a1b804f176604540b4871f0212002c6aa88a72302365c13480a88383161402b41b597721c045cb404983f24abc0248112836723849624169868e017a07ac3bb29b103c613186610d9e1b4c8ad40dd80ae023202dc77301b9006600c80570d96016c103816880b7016c409815480b70ac401b801980ae003400c81b3055e0a940e9401980320ee402b86cb01e1006602d83d9003103c607a80f111ed06ce365815500ae1f7202dc6cb0e921dbc02d95e903662b2c15281c0836757a43658103040e06d40d981e525ba229c8c094070dba45220dac84b112e228c15281e32b6e06d2155c6af2a564a6ca5283d7114d0a8633687230ce50a7614684231f090a4e81296712c163d1a146c27f051210e42108f70851310f421d863e850b020c1998601294509fe3799625087e10a488b4169820605a213ec44b26f909ee2ab93de84f353ac4ea4273a59e46a2138c4fb09fa4062136c6ad18d1099e5e88bc108aa2e82132c2072a21098e8b1915d0db24522117cc3f169232dc662801d1915080e1a2959083cf005431241d58ab24e120e1c60d2a6d06e62c1937129fd06be1d3882c82cb16ac29f8516822f070c15982af03a9042602b800c81e31dbc382832107a103b602b876e80331b2c00c805701da03c405a81090206204c17988f72a4205940c28775257e519c11781c2821303c43658019272e099408440f181da1b2c00c80f105e602740c18189031a07741dc93990796073c08b840881e3006436580f10212040c5298266821300640d78203077e03d447b956f0212034c0f341af80321b2c02b81698eea4242078c6cb003203b402b811301a6031c0f39399081235841dc876f0a9606e41e840ed8d96097400c8057035e358452981692ac621cc3ba8203020603c407684b722aa0e4c0158f990c6210d488841af8d96006413180570ede58441e9893903ee06ba131c01904c6099e14180e884c7006436580570eea02d4131426585e60772131c1f70e6606be073867322c100660d7801882bf1abc9824019a952057c00c948104ba1b2c2c195370d62040c39984a104c505ae358816a84c7451c05fc815017e32f212ec25d00ee057c654425f8b9a11c42e3425d835e01da12cc289109506be155801882db1b748a3415f9afa03b4ad3815f072635f407888d282d705ac41e816c80330964a4086cb0206097400c94a90b5a160c14184172a6e103c39986ad18ae12a40d78c2b15a21c940cd857d228e1214897425da90201846284259a90231a204ac2bd012a53d212bc1070361094699988dd2605093e0aa81e9009d092e2ef85e8843b483c2de4005834e03cc0f88004810b1db4a47405b810a544c004c0091529001e04680571766045410e87730016016c0038130843b02345d98115066a0af49ea824b043a0c9c005424b82b203561568154800f023406a885d000d051e3b98146839707ec84a41c38396074415881c2848b04ec3bf42418c32187c3774239822a042c0ef8029009e1f1c005423782b20a9c0854231ac5e4b12115c5690b961b5c36f91588453060427c414b829658c210dc0970435) (q (ReplayFast.packedGroup 6 0x9e40e78a95016206ec8d380c3066a04f4146827904ed04f60818229129a30fc6328ad9171a315409e822c804b009414681af031a4df411b428d835e01dc0c0818d03bd08de11b905d20ee0afc827427984f200960d7826103020634012937d00da02c213cc1af04c24df403b8181031a061c01280d5016208dc02594ff0abe1ccc103c0850b9a0d141fe8767040e4cea012c261004a32e211bc23705a60bac8244237a0b60b048264025835e09849be80c3066a009438f8733068a0ac411b8a10804b06ec0c0818d0162009454a426180ee06343034239a97e08562ab860d082235d20d7c0c300ee0cd40508215152a08e4520876714fa2a7c54e873f0b4606741bd831d0f4a06bca65880b101a2844280917d0afe1e542498e768473028410a80c30471093e83b84ff200508e654a8a1114fa2a6c2d1833506f208e451f828d299508e61598a9a846f233c54f421587d201da107c5ab088e09ec28f41fd853228ca0f4c1e918dd078685a90b3057e42b20efc5ab04f6170c0e1410d8fc60982012c077031a53fc2d585650ac6157c04b809d0142160c0618181030e073c155809102ce0e4c0f880b726c206e434084ed021e1bec05981df068a00941078cc7021a1d2a0efc34b07820b841748370839f01dc0c68097013a02840c08187039d06e613c81b8839f53fc2af92ab01c207c40b3d631271a0d2a070c5cd29fe157c2c181b913aa1d4c27694ea81b716ac07094c4818701dc0b381870b0e45ac1aa90b1031a030c13d80da8237061c0c6818100ee039c2d681cf077e516c9c040e78b5a073c1ae9381013a102413d812281ab08548014077801a0232036c085273d00360ac805700ee0d1c06a877300ee0d1c02b956b030e01b404b83450302063419a8037001a0454005811b0262120c07393c7049e1c5c0fd90c08237233cac481470e3e203425782a281cf07f499240d580ee0d141a380370562120c06a4077831a056404680a100ae039c00e8349278e01dc08d871703f6093c0ef80a905b642da08dc077011a039c1a4809d02b206340c3833502364cec25986110812010411c411b82b2039c00e8349278e023402b88e1266602840d9925880ef0234050811b00ee06040c681e0823702340c0818d012e1edc073834902b200749e3925881cf0d2c04682f300ae025c04e80a102b206040c6818707220bd4073811b2752481c118925881cf06340c0808d0142015c11b93a9218650a49be87730e66039c8999157057e444a17ac7b7027108de0468393016e08dc01b42f382b2035401b41d183a200da151c60d05450bc6208893280e310d403842ef8cb601c2176c43700e10bae219807085cb128403842e3886201c216fc42f00e10b7621d807085b714b403842d9885601c216bc42900e10b4e213807085a3109403842cd884601c2163c42100e10b0e20f80708583107403842bf883601c215dc41900e10ade21e8070856b10e4038429587860092138c2710529070e29f81c2812b0d1404a42b1878600520d4c58b03510ab695680568557535c02b42218c320882153c1c12cd904f62d0813c854715fc41c42a1801e0c0a14ed37d0d2a0462100c54304f65392070c5810b5600d425791830c9a13ac90a800f01c10796216807083a308040f282a703a109c613890150a0a4542058c0b11aed0a56808912309fe44aa0a0c14115350a363568a3e8517037ca2486ec828305043588a5e85130cbc13fc94d11f109ce5d18ab7025e2e4a131c015198508ee1718070845308ec114411b82360b42053d4e300ae387413980a684bb55a490a415f896a057c1364259854204620a8c15100e1006e010801b0209046608c845f00e108ee36f86f8845320ac83541c183821614046421997fe1dac61141ad880201c2031c22100c506ae6768701190d05e60bc8a9482e301944a1416b88ba098c038415d84820ff206fc45b0c6a01c203bc675273d01c603b8c0b150e037c65482b100e2336203bca8702e22d4c66f85f7189601dc4928cdc80ef337c06f8ca9150e05c45a9807729a62bd40d5824d237e0d4c1c8815d02d506ae45387c5101a54a46aa95612afe08ec35580e5061e48041dd8c9282e32a1c06f8171195105ae40585c918ed037e66f8077150e06ac12e8b5302d61dac66e80df18960edc01d802f008e302c6688c93070a1a0c2bd817728ad037e03b816b0ed6337454381ab04ba2d4c66f89c101be544c57a41ab80ee33643b6816b835658440b541ab8bf201da038c071120e302c1568bb080e334bc57a8cdf00e233740b88b5300ee17dc625892518160ac466c87670d3e1c1a038c17116a601dc0d68cd326d617dc0d58c4b018233640388c0a82e301dc2c1825d290219fc66c8c4b0ece337c66e92dd0546229c60586a322e2241c06c936115ea143433e817102d5081627e9062836f50a4b4341ab83560ac41598b748357324c01383c322e206ac00a80d1036d06ae36591ab14690696088808c82d71ccc000886519bd038636380e108ce1392076c5f70215027e1c595d70a6a1854114401d811a015c00e876f013e45d41af81a4813f22e4076801d803a027c046401d811a0e2ca47810b071651a4014838b07a20d7c1e98349066a57a402b948f28d204c40058115009e056400687f70d72007410280a903be14ec10c816b117206fa0b5c6cb0bb5) (ReplayFast.packedGroup 6 0x3ac197872b0e5a037411c82bd253e091640f8494847356bc0b186ee846f05bc29d8175032d07d6a3e8237068a07d438b4237846e14fc98542378a7e05bc11c42339eee44840e982b7225a0424b2441f58b0a52fa0f6d0eb21be0b0487241db83da07d40ed422d86aa091a05ac3bd2abe02d4134822c816b02d4046422d845a4c741a38355011a0194437422d81d20232031c11302220644140807f00c502f623a80bc84531ba411581be822f045c0df4225844a08a489382bb227508a616f82c12231089688690f5059a43fa10ac215209506060c0910681b718ec37880da806700cc3e78d18842b3cb41619058841f3ca4168904884130b8c79940bd8dda02f406f42078a92260422c413b9dca035c09d406388b205ac30c8062840b0d5c1a9933705364d7c1fd413b8226146c0c4808e825f04ec0978f2905be3cc2097c2b7025d07ae7f08fe5056e3c62097d04f05c604ba0ecc6250e2e08945d441d383a60aec1688f6a83a73ddc17190f8825704ac88e8f7f0586440a0e7d4f905f658bc338412b825643dc1688f6682570b8c09541c98e6600044e4811b82362f020d7c2d91e5904ee0978f2c80e301c4885913905c63e2a038c071220e0b747b5407183ca01c47c140b784120412056c0ad0a7e05bc1a28215032d02b6046816f068a02b49068175065e144c0cb40ada86e07043b980b702de06bc2aa85570a4e1cb4395813b015a1bbc36485e10ce102de0b790c3068a50dc0d781c1057a17949ea82090ee61cac05680b7048a08cc0ec41ab8aaa155c0d541bb857a1dcc33883890686592a0c3c1870376413c15d905c83770b7c1669048835f07042ad80d1286e1de2068d517037e0774068811683574a3c28e4099813207720cec853033a05841058393022506761a282bd11a20d4c1234187a0b2412c160906a83033e0c161912082e30b3c7f940ff815e03fc0b880fc82cf074c641416582ca059c7e682c71f91059e15a82d31f8905967e58fc7059a3f420a5c10102061e6c4a68fb704da318209ed1c307f904be83582ed209504ae7b982bb1efd039e14880e6824f2e9c3568baa82371cec5d0410d81ba47ba073c895065d036e035831309e5035600783fc818b4adc834907701660b3482d40c3831a060c0a540b3a6fa0c14088409ba0ea415c16f82bb0136422a04cc2bd07220d6412680c527e60eec04c826e816309048e140a39ae64eac40e91ec81371a54833409183d600da03bc53f052900d603b80251482098401280a100060d240c3807703020d1c0c683350ed62a5449c8035190e11546364035ab4e2894a44803513b62a7a01acae9194a57c40588c97088e4f82012c00300ee0094339806900f2024417781650692061c0c68181006a1c5ca4480a30166026c58881ab19da04bc7fb40a38e2e0014843409b831a06040b281270692061c01a87172912569c1a380b30702026c5568af915d21c740ce83b31b2e0ae48af80a3112e0f1c1e495ab08d502ce0598b0e806b16048c184af08e600d2059cceb025e3f9204dc16506920d1c0c0818d030e009c04d87170166325c09787011fed02ce1bf819b02ca049c1a48347075a0ae40518557297e0f1c1e4846b0492201c45795b6814706340c085ab05e2147a04dc5ab0b02036c36284af039213aa048c18d030201dc001806902ca16ac1a4818729120d1c19a8b97157e2e845e782b90122571420892d5177102462d594c52b8a2ee203cc00300ee01a40b285ab004a19cc1a4818729120d1c0c0818d066a320c5848ca31a060ae403c8411298a57146734079a9122c245e48349190605942d5834725aa148c38b825b19ce479c09789fa80d300940018181031a4df449c8069016201e2034c003031a24e49be80250ce606041388003004a33cc5e08069152901e667982ef178101a615482af18ae00ec60c4025800601dc0c6876d0b99000e03b818d0c0e000c034804b004a028c03c809b00ee06040c68187152a02c4a7f855f040e0352012c069009602cc04d802500ee06040c68187012e075413d8167012207c41c9810d162901a600180b30136009403b8181031a061c9f080c30556077c9be8237046201a2061c187031a01dc04d800327c2030c07384db29621584ad18dba81cf000c059802500ee06040c6818701ce0d1408d953701a9046e0c3818d004a02cc0738345000601dc0c0821501ab2a549be87330161000e03b8583030e063401280b3014201dc04d8a410ece035413d93ad01ce0d14001893a81cf1c5c034c06916b103560c68077013609ec5208767014202cc0128181030e111c1078a9501621ccc2c1834508e620fc09e40b380ee063439c409b80ee06040c68187013602cc9c080e70236473a059c09b035e009403b8181031a061c013812b1c2a3f9483b80b301b62d6c06a824f06620002059c12b16b2132426390870a66413a034c0690995026e03b83e9014206bc01280c300ee06040c68187152a026c058844704f6000412f85550b5a13ac7538179068a55a45568b591f662cea04dc077013652a4399409b8e660c7c9b180a1004a01dc0c0818d030e09ec0b3809b252206ec08080b3052d06ee75c8b32835f01dc0c0818d0ce60284226827b1aea2a540588085264104f62f8907d040a4012012c1af04f219cc012804b04f206bc0e79395031a06040d7828d26fa)))) (q (q (ReplayFast.packedGroup 6 0x264050809d012e0244b2486b70cbe025614c80ed04fd02460508097013203b42078037812200da049c093058e02a2049d0d9057e438201bd04d20b60aec834401f813203b405d801f01424b2c04b840f006d007e04b80a1013203b4207819f006a00bc12b80bb012e0264076801f0196029c08191c32522518404983bb04a9024ea3380719112099a00fc09701420264076840f013a01c40c383fd2bda026407680a100e2027404b840f030e0ff401a86c70bc600bc12b8f37015607c41028703003e0254133402f813200bc0708163017501c60508097013203b42078070805f043c01780ef012e028404c80ed081e040c049815f033f067c0d2913705a6446a0d2c2b5059a44920cfd14f22520b1c89e402f8176026401780e102c71b9c91b40e18132025c05080ed081e02740388162805f026404b80c9021e0414050809d02c600bc0e380e10215064e0c990fb21e20b34884419383264454160913483270aec16f9122827708d412181e0800704ec0014191840e000a03bc0770005028e051800283030a0c00141778402000a0bac3e900050386070800282df4eac00141698432000a0b1c1b9000500be017800282b3078c001415782d2000a0aac27b0005054e0ea8002828f290400141438e72000a09cc417000501860308002811f023c001413793aa000a09ac9f7000504c6ad38002825754bc00141259afa000a08bd58f00050456a9b8002821b35b4001410ba556000a084d4a9000503d6938800281e74adc00140f1a3da000a076c5ab000503ae2e0800281d314dc00140dd8a8a000a068c53f0005033e2a4800281971d9c00140c98b5a000a062c76d000502f63b580028177173400140b78b8e000a05ac5c5000502c62c180028153079486b4099a9fe000a048c09120b20afc8254091858e0794824408d832600d40c84071800603140389059056a4172038c2c705a641aa027c6db20d500de837907b058e4182018c4d729d500a6160911a803b000c089811102d653fc08c807f0b5611d49d7822a8033006400e8f8105be3e4200ec2ed05c644fa00cd10f1ed20adc882400d859a0b647c040078bae000e003800322e20bca001c003000f00740aa8007037e0abc0ac4003801a0bcc001808d000e036404c4003811a03a400180310119002e1da8550800f002c00c8115000e003409b803700e204c409c804f003a00a42fb810b076e57c42bf838702ee055405487b9112e14ec25793ff02a65a12038c007001a544c0464037800e00341c48137011a0d2409c9175019e430c1ae81311aa61f14ab080e50c21001e00c8007022a0234023810b0bee002a003c037000e002a032c6ef022202f40894007803204541e1800d00ca001c07640658b520f0c09b837b01ba1dcc1d3808d078a532c40586ab22fa1bacab0868101ca17f44238130801b0244038808d026e00dc1bd8065016200341e2880b022245f406540b181ba411a038c0190229019600c81da80bb02b4b24401980e202d409c8541016a04e4032808d003206fc6b0956311b2017404e80c9015b012c084407180ca02d404688f5027101960328269011a037400e80e90176051a032c08d00ca074405a813480b7167c201850902ae141a00fcb97179e2afcaf88bb8802f06d4177825a8007005ca7080ad002e000c0b7805b01ba02340898111015e01c40df80b1003e071c07981dc8163044c08880af016a02c4086882700fe02dc0e540b188ea0144b2483fd016203c2038c05b002e0234088811300e20324028815c819304343fe828a80e3044c08880af02de14ec00f81c700e201fc120812502d5016e06e8035015a016c35981490192411a02dc08d002e02b402d90c3057a05bc01a80270006025c07580d10312194407a83530082091a07ac2bd012a091202dc0350192016a075c035126e0bec068839128c6554437740adac22005e0b780170a7e03ac056805d076a03d404b8047045a4c7207ac0170a7e0232075c34700b902b600b853f00ba02b400b853b02de03d4075920d01be4b641fe40f5802e14fc05680eb241a037c30f82290bc2177c3648047011903ae29f853b02de0cbc28980df2852050a056c0170a7614fc001816f0ce601741a3876900ae02942ef81bb03f604ac5f3934c814b19c49cf819e80af4bac0c7401782de005c02b8197068e06aca9b805c80af05bc00b852300ae029401a808d012e011c8f9931e814b015c02ec0dd0ee5015e0b781de802f05bc00b803502e9005e0b7920d002e0cbc1a3823f0386000cad08772802f1cb490a801705fe069200bc16f00ba54dc95b8191015a587a001c5f90006023402b80170e2e50dc3b9401780ae05bc29d8773286e011c1a3931f032e238410d400383ea0234052834700060d140fa80570e2e06cc470853b01d61bb411c8495002e05ac8cd85e3058a0eec906828481d707dc8a98f9304ca045c16b824d225a03d490a40a583ea029404680570e2e009c06880a503ea023402b8717057a58bc0b780eb0bda0cbc071821b241a06dc086c1d3030103ae08688f10c3a1bba052c1f501d64834046816f0a7653142b185550a461cb439584af2c22058c0a4871101a2080c27580a506ce005a0b1c057254256bc06481ec81d714ec0fa816f065e1cac11b94c50ac6037407581bf01a256bc38a8163238603c2075c1f502de) (q (ReplayFast.packedGroup 6 0x1a54097405380a60b4415b905c814b09f4097405d80ba0292071d059035e41aa001c003152902960528f1a80bb017480882b7201d0246048903081c33ff480182cd1ffd037eae7922906920382069c1410c12459205ac0b10c92087203ec07d01f9013e02780b521c20adc87140b585b20b4487340a59e3e0b3478e406b80ee061406e806b030650a49588a3a801b003489f8f9105a244aa03bc06b03060374089806580a20ff42f1812100ca0444013807b1dc611bc075805102ba0592032c5152cee177c032406badca061a00cc11b0e66006202fc6952946006202ec2d105b2404a029cf31059a3caa027cf571eaa0b347ac40338ce6061a011c06b041d003e06780d101ba014c011805f001e017407788fb000200cc96590568067046c10b90d70916436a007c05f0046037406880cf001e025c0c4809d006650a4363830b29d6498477282fb0bbe1cd41588039260622245e48ee501ea09cc05f819f1ff100ce067819c801f033c068813b019e034406e80530046017c0078111015a53ac032804f0bbe3ac49ae8bc8801f04443998077285202b4a7586e9001e512410f935d0236003485e851100663e4203bc73301be006444a8f450235017e03b802301ba0344067805f016a019605683fc80bf01dc032802301a2033c02f81130222021409d861f041653ec374405f8bc2177c03b80650046033c06881a1030e187c37486c9010a017a03bc02300ca03d402980dd01a2033c02e80d30312060c052861729f2186c07380e900ee4eec03680e281d318947f790af21ba08d41678b9281cf0704065893e81a7033c06880ef01ba0174029820e80cb033c339802301a64c741da804706aa039c03280970306091a073d31d01ba034406780ad07fa021407181830416044a069c02301ba033c0699429015a1b1ca7580d90226044402780d7018e082c074818f2cd655dc42940d981ba033c05694eb0d8e50a406881891dca0bec15880391985034e01180d1019e02d6032818301ce061a032c0d1019e044c08880df112a01fc209864d04160cba011c18d0226044406e80cf01b2034c0328349068e07e405a84752c9213dc1fe810d0072177c75880db04b6008a06dc0c502b9019606e80cf00ca50a405a406580ca033c0c6811308ea014c06880db01de083a06dc18d019e034409d4065831a044c069818b1dca044406e80d1019e02d4b24804f01b60ac407480650dd2032c8ce81d881d3034413140db819e063408980d301ba0ff42ef9649022203441a28eb1039102d60c680cf00a60344059820e80a7034406782bb05c602cc029818d1e55014e1f3805308fa034c06386c327e25ab406780d101660b8c15d8f2b01a206240c181070726048cb18835506ba07e415883cb01562ea40f48bfe80a7033c06880b300a6033c035c2e305763caa029c0cf01a202cc02982df057619cc82e405383123b9406780d1016602740c1818d05be0aec34f869b0d4603d4a91905d01ba034406780a504624e7c0e7801503ce02fc898404f8dba003a01cc0cf0072014c11581112892037c067805304561b2c056813c8073013c01c80cf00a6089493b822a80a71b2c0678672809f088411580cf007249dc0b140398dba033c02786cb0ce5003e0078f3305a241b2007d05f001e0824836400f8072014c828800f022e453416e913a801f414434a87d7001e03ccb24405380723d947c680b10c86186434a87d705fe03b40078f1507fa03a47be80b51ba206aa01cc1a51eca00e47c382b51ef900e60d980e928523cfc30285151e42144c846850f01da13d469e86551c3211bc787920d00723d34029806b0fb648640f982cb01b63e5c972825c83673df41828f1526de06ae2478f94834b0adc83640d5881e0354206411781a2037408b840f01ab177c06a419f9fe20b347fa400d801a3dd415b911e833b034408741658ce6470c0b28233033a3e0c16c9140833b0b34245915c82e3007c0b841938dce04da0b8c0bb016205c40b581930dca06740cf905b05a241a20cfcf791f12122c7b7419d833a02c40b88f2d05ae41620cec0b102e20b741638f2a832702c40b8867302d505c605b80ed0165059606e80ba82c7420c83682cd20bd04ee05980de821f02cc0c34029821e1b540144127a23e44fc1609104821f1b5488040efa6f20a1c0884055ac92088402a819881c34634b1740a98202057c3cd8fa51f863efc1a08fd281270a9452e4091859205c201ec03d0479019e3cd8066811f0b9454d407181620452017c51b015e044200fc0a1011e02ec04b80a1013203b42078035005e007c355809100e202a40af80c50dd22ea423a881d032604ec04940a980e2028401a802f04ae025c04c80ed081e02440b2801f0d5602a407080ef0dd211d40c340ef824e123c37b40e183ae4a12054c01f0d5600d40178257053202a404e81ff278e177c90083bb04a102a60508097013203b420780910abe0324017801f0d5601c40c3803504ae027404b84751e6e1ba411580d9018e07c434788532c62551c22b820b06a60e2414d822e80e3024400f86ab006a00bc12b809701420264076840f0abe027415881871e6e01c406c80c703e21a3c42996312a8e115c10582532a3501c600f86ab006a00bc12b8299013203b415880910ac2025c06c80c7014606740384091803e1aac01a802f04ae) (ReplayFast.packedGroup 6 0xec01380eb034e004c4118009007200c41258673241e00a483540098e2e1ccc108825b2295001e00180072b9e185c0108712800b001400f800315360024005931d0716024c526400b800a01c400f893a8013001400f8035236a2934001801f15360abc51d40058022002c004800500e200549e781c8802b01c4002935302d500461a4802c801700140388347032e05ac20a9353001500260028118800f178ca8f400580e2000c024804f000a0ed41a383fb0036066400494370ce6001c150814c800b012402780bb017a01c41e180030ce6037c028925d240600548ba8139000e032412c93cf0022056428d94e3066a11d402282110236277c79d8005055e304c01b8168802345d4001867304b24f3c03882a10272032433685eb2406497405d80bd01be0024008824b026e0114951811b06da019a008c0710006027c008401580e20edc1e38015032d014600180490ce6186422c404f8c8201c400180850cd90126029844502a602ec3218d2b02dd01160b6825b13be059a01bcbf10992056a016d5090692006c01b802d0006040c092879b1f6d00de001815e804305240bb8020805b4e5c08040218042052406e8037005a00d4022403781ba05540d4402d829203740cc83490047000c085402181ba05240aa91fe803705640b84015819e0564010801b02b200240678125002a066408e817b0106020406280cf08b20664092815907e2587c16581030f36057c78b8fc31faa1fec7e0401b819e054c0ac80c50786006c0418023024a05ec08e8199088e02d4078816f103a02a2011c159019e008200dc159019e05ac0be9613003600860a1808a80370314092814a802b056406780750ade008407d817d2c26031494e8095013100460bc80d28007004400a818100e22a540ac8003021204d400d834a800700540388181152a146c05c8159066a000c5ad802319c62c042be813f1971008e038801501f22a52008c015019e060403880231f6a0aac0ac851b01ca0cd405c803700224ef41a280b1026a02dc2ca80490f72202c44b804f114e22a43c6802d16b212a4556893116862dac0cd857f231e0d3448586ff0dfa1324096812908c6119402d402d80e200540c08159066a00dc00893bd068a3ed407280491016013c45687c90059013e01f804f017e3554664404fab1205145884049a2fa228c01f802d837a558473b8c8e8037146c067801f005e24840e680ad2acd00460588015030205641a58109019e0aac38b851b1f6a007c03880b70ac6159400880d7117203dc15881e7073a2ea46db89de8023033c00f802f00220414016801b25b6018c0a6403781f20052011c015030229f454f8015016204d40248a25004600dc9b58a750bee297406080891499008e0118a9c806f008c54e8015006e033c147804980e200245084037802a060453e802300e200243048a3b1bd218f41d3809c804700540658146802b00dc01180150d9602ec0248079032605aa024c071112a008c0b88305081e10349b78213018500de011807100920a7401b8049809e008c024823a809f008c0b88071112a4c042c9804f044650a49e7814928d60652027c171147500de01180368093008c0a980bb002a01543739224808b05c40cc804b2135008e00a807101ba0114007811300d2062407a938b004650a4967902505f602441588c6e8047008c0c3804501ba01bc00a804501ba003c038811300d208c402486e720e9012607a81130312012417d87812322518a022c071127601c40048a1101ba2a342be8a950952008c29480150212289402280cb153a2a7caf88a67068a013c4f58186809f0af41f39429036e068c1a99283106101160388a95004606b4833402380e21a54028401580c201140c680f5004603740278f53044e01bc00a404580c203740278f5300c9008e03080dd009e3d4c02e802300c2063406e804f044201149ca818300e2026c036807d065e01ca03ec183031a01c4965806d05320a22032c02300bb013c029c0710d29013e027806100a301c408b80a4809f018406e8071030e014436383fd28520214000804f20c6416482e902300a606340c18189207a03847ef803d861e00f2027c061030e01c406e805107fa021400086c700ba2a5428280e1030a060c0bf804f00a607ac835907104d63cb202ec061001e037403880ad07fa50a40ae80db010a241c81280cb002a0194006813300ba14145e04061814608ec03e804500c25924051803680c3018403e804502e202ec96594b502e24e5414c80c280fb05c4051815108ea01440b5964900c202ec96580ab019a02cc080928b00fa1cdc96d941f036102ce051816b01764b2c0b881510c3202cc06386450185031e051815125fe05aa061c94d14b902cea058298815701c4051816b01764b2c062817102a2186400494390ce219140fe40a380e205c400480a302e259d420740a380e24dbc34a9344813b2a743d38a10812f014c071402380460852039c07301fd01b606880cf00d901269c580dd001e034438b81e720e100560c48ee5019e0344059809d012e060c0c6800f01ba041c06381f1002a1a3cb1880c30ace12e41a980a3040a0b549eb82fb039e222439984f70236049a00ac107031a003c06e80d10e2e00540f38049175243a411a80aa80df032c03782ac80bf033c068811700bd039e06780d1022e))) (q (ReplayFast.packedGroup 4 0x260028a3b056629f2000c003019e03449be803301a2033c9be8009152a06340c480dd04424984967804b2852038414f800b010a0002005c5051fbe40f482e803d20c5002603880050006007c050818d0ce603640874005800a033c06e80710006003c06a8009030619cc04b400980e2001406e80cf001e03540048a95001649840428012801701c400280dd019e002c00780d500ae025a007c005019e01c4001800f04fa001400180cf0065004e0098922801f19cc097400d81ce025a005c00b00e224e2005c347001201c40bc8005019e000c339802500be0032004c009000a033c0388003001e002c1a48347004a19cc08894e32bea54b449c82930236006408b800c8017002c002800f019e01c4001867300ee005498f87330002084408d82ef0f6100560c780092c264cf4479400b8012001406780dd00e2000c0c4817f0226044409880af0ce64be49ae931f0236006439980d5001900261db812b00160024009c003000a033c047400b8016004c00280cf01ba01c40358015010e1c5a00ac00b000a033c013801301ba000c00a838902e63a2a00ad06b002e41c2009c0050023033c00186728017001406e800b2a421c5a005c0710e660024a90800b02f2452a005c00501ba1824004c005019e03740388003001e011c0ab95210082) (q (ReplayFast.packedGroup 3 0x1fc22c8475289a042a005c00102e2146c008800b003e0444007800c802300040a1400d8002001c046801f02e2018c28d804d029a047cb0f801b000a0444017815302de041430c834b00060eec9018042801700040ba8170800f00040b88175000205c428d801f022208340a780bb01ca006c19a80030016001c3a99323264e218c0e090b9014e0d1409a80b70b2a00340f79645078a07bc405917d1146071401f400d800a000c66180bf02d9002e000801f022205c428d800b001a0a9c007c4750321003600080050045002e000801f022201ec00d8171005e00141a58161005602b40c840018022033c00681830001) (ReplayFast.packedGroup 2 0x10006002454d400180020014001810b0002001c00f816b0232006c0e080a7022a35cc9a9800b068a0722005c001003e05c428d800701ae070408a8003000a007413140078002007c0b8802f02220164000801f02e200bc088801b0a3600140018007011a002c13a885305ce)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35923 : (runProg 6 (evenMask 217) (s35923,get4 s35923 0) p35923).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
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
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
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
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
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
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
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
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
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
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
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
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2548 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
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
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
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
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3332 := (m.bitC 1 2 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3342 := (m.bitC 2 1 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3963 := (m.poolC true [59] [16, 32] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4241 := (m.poolC true [14, 59] [16] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4261 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4409 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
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
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6293 := (m.poolC false [15, 17] [12] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6295 := (m.poolC false [15, 17] [60] 0 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6315 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6323 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6375 := (m.poolC false [17, 43] [60] 0 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6383 := (m.poolC false [17, 53] [60] 0 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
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
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6615 := (m.poolC false [39, 54] [60] 0 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6621 := (m.poolC false [39, 58] [12] 0 0 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6693 := (m.poolC false [54, 58] [12] 0 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6701 := (m.poolC false [57, 58] [12] 0 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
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
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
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
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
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
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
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
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  intro h8 h16 h24 h39 h60 h64 h76 h80 h84 h88 h102 h103 h104 h124 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u29 := Z1466
  have u93 := Z1467
  have u38 := (R u102 Z1924 102)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s35923 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3589,(R (R Z7300 u16 16) u80 80),(R u1 Z3 1)⟩,⟨Z934,(R Z4732 u127 127),Z934,Z934⟩,⟨(R u39 Z1770 39),Z5462,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u49 Z2524 49),(R (R Z6313 u16 16) u80 80),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u65 Z128 65),Z3830,(R (R (R Z7473 u16 16) u64 64) u80 80),(R u65 Z128 65)⟩,⟨(R u24 Z1154 24),(R Z4861 u8 8),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R u102 Z1975 102),(R (R Z5644 u60 60) u124 124),(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨Z2734,Z6500,Z2734,Z2734⟩⟩,⟨⟨(R Z350 u103 103),Z4167,(R Z7744 u104 104),(R Z350 u103 103)⟩,⟨Z1360,(R (R Z5180 u60 60) u124 124),Z1360,Z1360⟩,⟨Z2205,(R (R (R Z5867 u60 60) u124 124) u127 127),Z2205,Z2205⟩,⟨Z2965,Z6690,Z2965,Z2965⟩⟩,⟨⟨(R u76 Z599 76),(R (R Z4412 u60 60) u124 124),(R u76 Z599 76),(R u76 Z599 76)⟩,⟨(R u29 Z1507 29),(R (R Z5326 u84 84) u127 127),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2356 109),(R (R Z6110 u16 16) u80 80),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3323,(R Z6861 u104 104),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3642,(R (R Z7401 u16 16) u80 80),(R u65 Z28 65)⟩,⟨(R u24 Z990 24),(R Z4779 u8 8),(R u24 Z990 24),(R u24 Z990 24)⟩,⟨Z1823,(R (R Z5503 u60 60) u124 124),Z1823,Z1823⟩,⟨(R u113 Z2555 113),(R (R Z6341 u16 16) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u76 Z185 76),Z3879,Z7496,(R u76 Z185 76)⟩,⟨(R u24 Z1202 24),(R (R Z4903 u8 8) u127 127),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R u39 Z2036 39),(R Z5701 u127 127),(R u39 Z2036 39),(R u39 Z2036 39)⟩,⟨Z2775,Z6546,Z2775,Z2775⟩⟩,⟨⟨(R u65 Z447 65),Z4215,(R (R Z7775 u64 64) u104 104),(R u65 Z447 65)⟩,⟨Z1394,(R Z5204 u84 84),Z1394,Z1394⟩,⟨Z2238,Z5976,Z2238,Z2238⟩,⟨Z3011,Z6774,Z3011,Z3011⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R (R Z4503 u60 60) u124 124),(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u29 Z1554 29),(R (R (R Z5360 u60 60) u84 84) u124 124),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2394 45),Z6148,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3372,(R Z6951 u104 104),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3725,(R (R Z7437 u16 16) u80 80),(R u1 Z45 1)⟩,⟨(R u24 Z1006 24),(R Z4799 u8 8),(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨Z1840,(R (R Z5539 u60 60) u124 124),Z1840,Z1840⟩,⟨(R u113 Z2603 113),Z6375,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),(R Z3992 u8 8),(R Z7565 u64 64),(R (R Z270 u8 8) u38 38)⟩,⟨(R u93 Z1287 93),(R Z5086 u84 84),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2139,(R (R Z5744 u60 60) u124 124),Z2139,Z2139⟩,⟨(R Z2835 u127 127),Z6588,(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨(R u76 Z497 76),(R Z4251 u127 127),(R (R Z7807 u64 64) u104 104),(R u76 Z497 76)⟩,⟨(R (R Z1439 u12 12) u60 60),Z5248,(R (R Z1439 u12 12) u60 60),(R (R Z1439 u12 12) u60 60)⟩,⟨(R u76 Z2277 76),Z6016,(R u76 Z2277 76),(R u76 Z2277 76)⟩,⟨(R u45 (R u29 Z3125 29) 45),Z6803,(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨(R Z747 u16 16),(R (R Z4577 u60 60) u124 124),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R Z1604 u127 127),(R (R (R Z5405 u60 60) u84 84) u124 124),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2467,(R Z6204 u104 104),Z2467,Z2467⟩,⟨Z3458,Z7103,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3767,(R (R Z7457 u16 16) u80 80),(R u1 Z91 1)⟩,⟨(R u24 Z1108 24),(R Z4826 u8 8),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z1871,(R (R Z5581 u60 60) u124 124),Z1871,Z1871⟩,⟨Z2651,Z6416,Z2651,Z2651⟩⟩,⟨⟨(R u102 Z293 102),(R (R (R Z4040 u8 8) u60 60) u124 124),(R Z7697 u104 104),(R u102 Z293 102)⟩,⟨Z1337,Z5123,Z1337,Z1337⟩,⟨Z2177,Z5839,Z2177,Z2177⟩,⟨Z2867,(R Z6624 u104 104),Z2867,Z2867⟩⟩,⟨⟨(R u76 Z541 76),(R (R Z4310 u84 84) u127 127),(R Z7842 u64 64),(R u76 Z541 76)⟩,⟨(R u93 Z1491 93),(R (R Z5304 u60 60) u124 124),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2319 109),Z6062,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R Z3234 u64 64),Z6841,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4687,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5432,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2507 113),(R Z6264 u104 104),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3505,(R (R (R Z7194 u16 16) u80 80) u104 104),Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3613,(R (R (R Z7306 u16 16) u64 64) u80 80),(R u1 Z11 1)⟩,⟨Z959,(R Z4756 u8 8),Z959,Z959⟩,⟨Z1799,Z5469,Z1799,Z1799⟩,⟨(R u49 Z2528 49),(R (R (R Z6318 u16 16) u80 80) u104 104),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z141,Z3854,(R (R Z7477 u16 16) u80 80),Z141⟩,⟨Z1174,(R Z4866 u8 8),Z1174,Z1174⟩,⟨(R u39 Z1981 39),Z5656,(R u39 Z1981 39),(R u39 Z1981 39)⟩,⟨(R Z2757 u38 38),Z6512,(R Z2757 u38 38),(R Z2757 u38 38)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),(R (R Z4179 u60 60) u124 124),Z7748,(R (R Z400 u80 80) u88 88)⟩,⟨Z1365,(R (R Z5187 u60 60) u124 124),Z1365,Z1365⟩,⟨Z2211,Z5874,Z2211,Z2211⟩,⟨Z2979,Z6696,Z2979,Z2979⟩⟩,⟨⟨(R u76 Z606 76),Z4454,(R u76 Z606 76),(R u76 Z606 76)⟩,⟨(R u93 Z1527 93),(R Z5334 u84 84),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 (R u102 Z2360 102) 109),Z6118,(R u109 (R u102 Z2360 102) 109),(R u109 (R u102 Z2360 102) 109)⟩,⟨Z3331,Z6865,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3680,(R (R Z7405 u16 16) u80 80),(R u65 Z32 65)⟩,⟨(R u24 Z994 24),(R (R Z4783 u8 8) u127 127),(R u24 Z994 24),(R u24 Z994 24)⟩,⟨Z1827,Z5521,Z1827,Z1827⟩,⟨Z2575,(R (R (R Z6345 u16 16) u64 64) u80 80),Z2575,Z2575⟩⟩,⟨⟨(R u1 Z200 1),Z3883,Z7513,(R u1 Z200 1)⟩,⟨(R u24 Z1208 24),Z5066,(R u24 Z1208 24),(R u24 Z1208 24)⟩,⟨(R u45 Z2084 45),(R (R Z5714 u60 60) u124 124),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2782,Z6556,Z2782,Z2782⟩⟩,⟨⟨Z466,Z4234,Z7783,Z466⟩,⟨Z1407,Z5211,Z1407,Z1407⟩,⟨Z2242,Z5988,Z2242,Z2242⟩,⟨(R Z3023 u60 60),(R (R Z6783 u16 16) u80 80),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4510 u127 127),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1564 29),(R (R (R Z5370 u60 60) u84 84) u124 124),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 Z2398 45),Z6162,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3408,(R (R Z7068 u16 16) u80 80),Z3408,Z3408⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3733,(R (R Z7444 u16 16) u80 80),(R u65 Z64 65)⟩,⟨Z1042,(R Z4806 u8 8),Z1042,Z1042⟩,⟨Z1852,Z5547,Z1852,Z1852⟩,⟨(R u113 Z2613 113),Z6383,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z281,(R Z4003 u8 8),Z7599,Z281⟩,⟨Z1304,Z5096,Z1304,Z1304⟩,⟨Z2152,(R (R (R Z5751 u60 60) u124 124) u127 127),Z2152,Z2152⟩,⟨(R (R Z2839 u103 103) u127 127),(R Z6600 u64 64),(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨(R u76 Z501 76),(R Z4260 u84 84),(R (R Z7814 u64 64) u104 104),(R u76 Z501 76)⟩,⟨(R u76 Z1451 76),Z5264,(R u76 Z1451 76),(R u76 Z1451 76)⟩,⟨(R u76 Z2286 76),Z6024,(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨Z3158,Z6811,Z3158,Z3158⟩⟩,⟨⟨Z768,Z4584,Z768,Z768⟩,⟨Z1645,(R (R (R Z5412 u60 60) u84 84) u124 124),Z1645,Z1645⟩,⟨(R Z2484 u80 80),Z6218,(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3465,Z7139,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3783,(R (R (R Z7461 u16 16) u80 80) u104 104),(R u1 Z101 1)⟩,⟨Z1138,(R Z4836 u8 8),Z1138,Z1138⟩,⟨(R u109 (R u102 Z1906 102) 109),(R (R (R Z5585 u60 60) u124 124) u127 127),(R u109 (R u102 Z1906 102) 109),(R u109 (R u102 Z1906 102) 109)⟩,⟨Z2660,Z6426,Z2660,Z2660⟩⟩,⟨⟨(R u39 Z320 39),(R (R Z4046 u8 8) u127 127),(R Z7709 u104 104),(R u39 Z320 39)⟩,⟨Z1346,(R (R Z5135 u60 60) u124 124),Z1346,Z1346⟩,⟨Z2183,(R Z5849 u127 127),Z2183,Z2183⟩,⟨(R (R Z2889 u88 88) u104 104),Z6638,(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨(R u76 Z545 76),(R (R Z4358 u60 60) u124 124),(R u76 Z545 76),(R u76 Z545 76)⟩,⟨(R u93 Z1495 93),(R Z5309 u127 127),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2323 109),(R Z6072 u104 104),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3305,Z6846,Z3305,Z3305⟩⟩,⟨⟨Z894,(R (R Z4711 u60 60) u124 124),Z894,Z894⟩,⟨(R Z1733 u38 38),(R Z5442 u127 127),(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R u113 Z2511 113),(R (R Z6293 u16 16) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3546,(R (R Z7200 u16 16) u80 80),Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3619,Z7364,(R u65 Z20 65)⟩,⟨Z980,(R (R (R Z4765 u8 8) u60 60) u124 124),Z980,Z980⟩,⟨(R Z1814 u103 103),Z5490,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u49 Z2532 49),(R (R Z6323 u16 16) u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R Z165 u12 12),Z3861,(R (R (R Z7485 u16 16) u64 64) u80 80),(R Z165 u12 12)⟩,⟨Z1192,(R (R Z4888 u8 8) u127 127),Z1192,Z1192⟩,⟨(R u39 Z1989 39),Z5668,(R u39 Z1989 39),(R u39 Z1989 39)⟩,⟨(R u102 Z2763 102),Z6524,(R u102 Z2763 102),(R u102 Z2763 102)⟩⟩,⟨⟨(R (R (R Z404 u80 80) u88 88) u104 104),(R Z4186 u127 127),(R Z7765 u64 64),(R (R (R Z404 u80 80) u88 88) u104 104)⟩,⟨Z1376,(R (R (R Z5191 u60 60) u124 124) u127 127),Z1376,Z1376⟩,⟨Z2219,Z5960,Z2219,Z2219⟩,⟨Z2992,Z6734,Z2992,Z2992⟩⟩,⟨⟨(R (R u76 Z613 76) u80 80),Z4462,(R (R u76 Z613 76) u80 80),(R (R u76 Z613 76) u80 80)⟩,⟨(R u93 Z1531 93),(R Z5340 u84 84),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 (R u102 Z2364 102) 109),Z6132,(R u109 (R u102 Z2364 102) 109),(R u109 (R u102 Z2364 102) 109)⟩,⟨Z3337,Z6872,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3707,(R (R Z7412 u16 16) u80 80),(R u1 Z37 1)⟩,⟨Z998,(R (R Z4787 u8 8) u84 84),Z998,Z998⟩,⟨Z1831,Z5527,Z1831,Z1831⟩,⟨(R u49 Z2579 49),Z6352,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z3963 u60 60) u124 124),Z7532,(R u65 Z226 65)⟩,⟨(R u24 Z1216 24),(R Z5072 u127 127),(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨(R u109 Z2115 109),(R (R Z5735 u60 60) u124 124),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u39 Z2797 39),(R Z6570 u104 104),(R u39 Z2797 39),(R u39 Z2797 39)⟩⟩,⟨⟨(R Z481 u12 12),(R (R Z4241 u60 60) u124 124),Z7794,(R Z481 u12 12)⟩,⟨Z1411,(R Z5221 u127 127),Z1411,Z1411⟩,⟨Z2253,Z5996,Z2253,Z2253⟩,⟨(R (R Z3047 u124 124) u127 127),(R (R Z6787 u16 16) u80 80),(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨Z696,Z4529,Z696,Z696⟩,⟨(R u29 Z1568 29),(R (R (R Z5379 u60 60) u84 84) u124 124),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨Z2435,Z6178,Z2435,Z2435⟩,⟨Z3422,(R (R (R Z7074 u16 16) u80 80) u104 104),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3739,(R (R Z7448 u16 16) u80 80),(R u65 Z68 65)⟩,⟨(R u93 Z1077 93),(R Z4815 u8 8),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1859,(R (R Z5569 u60 60) u124 124),Z1859,Z1859⟩,⟨(R u113 Z2617 113),Z6392,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z285,(R Z4012 u8 8),(R Z7622 u64 64),Z285⟩,⟨Z1322,Z5105,Z1322,Z1322⟩,⟨Z2159,(R (R Z5771 u60 60) u124 124),Z2159,Z2159⟩,⟨(R u24 Z2844 24),(R Z6608 u104 104),(R u24 Z2844 24),(R u24 Z2844 24)⟩⟩,⟨⟨Z524,(R Z4276 u84 84),Z7821,Z524⟩,⟨(R u29 Z1483 29),Z5273,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2299 45),Z6036,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3183,(R Z6817 u64 64),Z3183,Z3183⟩⟩,⟨⟨(R Z774 u80 80),(R (R Z4662 u60 60) u124 124),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R (R Z1656 u80 80) u88 88),(R (R (R (R Z5416 u60 60) u84 84) u124 124) u127 127),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u49 Z2490 49),(R (R Z6234 u16 16) u80 80),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3491,Z7152,Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z113,Z3797,(R (R (R Z7465 u16 16) u80 80) u104 104),Z113⟩,⟨(R Z1143 u88 88),(R Z4844 u8 8),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u102 Z1967 102),Z5606,(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R (R Z2678 u84 84) u124 124),Z6436,(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩⟩,⟨⟨Z331,Z4124,Z7734,Z331⟩,⟨Z1351,(R (R Z5145 u60 60) u124 124),Z1351,Z1351⟩,⟨Z2187,(R (R Z5854 u60 60) u124 124),Z2187,Z2187⟩,⟨(R u49 Z2895 49),(R Z6652 u64 64),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z550,Z4374,Z550,Z550⟩,⟨(R u93 Z1499 93),(R Z5314 u84 84),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2328 109),Z6080,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R (R Z3312 u124 124) u127 127),Z6850,(R (R Z3312 u124 124) u127 127),(R (R Z3312 u124 124) u127 127)⟩⟩,⟨⟨Z906,(R (R Z4722 u60 60) u124 124),Z906,Z906⟩,⟨(R u102 Z1749 102),(R (R Z5451 u60 60) u124 124),(R u102 Z1749 102),(R u102 Z1749 102)⟩,⟨(R u113 Z2515 113),(R (R Z6298 u16 16) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3559,Z7263,Z3559,Z3559⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3635,Z7386,(R u65 Z24 65)⟩,⟨(R Z984 u84 84),(R Z4769 u8 8),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1819,(R (R Z5496 u60 60) u124 124),Z1819,Z1819⟩,⟨(R u113 Z2551 113),(R (R Z6330 u16 16) u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z174,Z3874,Z7490,Z174⟩,⟨(R Z1197 u88 88),(R (R Z4897 u8 8) u127 127),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u39 Z1999 39),Z5691,(R u39 Z1999 39),(R u39 Z1999 39)⟩,⟨Z2771,(R Z6538 u104 104),Z2771,Z2771⟩⟩,⟨⟨(R u1 Z420 1),Z4203,(R Z7771 u104 104),(R u1 Z420 1)⟩,⟨Z1388,(R Z5195 u84 84),Z1388,Z1388⟩,⟨Z2233,Z5968,Z2233,Z2233⟩,⟨(R Z2996 u124 124),(R (R Z6749 u16 16) u80 80),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R (R u76 Z617 76) u80 80),Z4475,(R (R u76 Z617 76) u80 80),(R (R u76 Z617 76) u80 80)⟩,⟨(R u93 Z1535 93),(R (R Z5351 u84 84) u127 127),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 (R u39 Z2384 39) 45),(R Z6140 u104 104),(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,⟨Z3352,(R Z6880 u64 64),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3718,(R (R Z7419 u16 16) u80 80),(R u1 Z41 1)⟩,⟨(R u24 Z1002 24),(R (R Z4795 u8 8) u84 84),(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨Z1835,Z5535,Z1835,Z1835⟩,⟨(R u49 Z2589 49),Z6364,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z247,(R Z3983 u8 8),Z7552,Z247⟩,⟨(R u29 Z1255 29),(R Z5078 u84 84),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u109 Z2128 109),(R (R Z5740 u60 60) u124 124),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u39 Z2807 39),Z6578,(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨(R u76 Z489 76),Z4246,(R (R Z7802 u64 64) u104 104),(R u76 Z489 76)⟩,⟨Z1415,Z5237,Z1415,Z1415⟩,⟨Z2270,Z6006,Z2270,Z2270⟩,⟨(R Z3051 u127 127),Z6795,(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨(R Z721 u80 80),(R (R Z4544 u60 60) u124 124),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u93 Z1582 93),(R (R (R Z5400 u60 60) u84 84) u124 124),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6192,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3451,(R (R Z7080 u16 16) u80 80),Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z87,Z3759,(R (R (R Z7453 u16 16) u80 80) u104 104),Z87⟩,⟨(R u24 Z1098 24),(R Z4821 u8 8),(R u24 Z1098 24),(R u24 Z1098 24)⟩,⟨(R Z1866 u104 104),(R Z5576 u127 127),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨Z2644,Z6408,Z2644,Z2644⟩⟩,⟨⟨(R u102 Z289 102),(R Z4035 u8 8),(R Z7689 u104 104),(R u102 Z289 102)⟩,⟨Z1329,Z5111,Z1329,Z1329⟩,⟨Z2165,(R (R Z5783 u60 60) u124 124),Z2165,Z2165⟩,⟨Z2852,(R Z6616 u104 104),Z2852,Z2852⟩⟩,⟨⟨(R Z535 u12 12),(R (R (R Z4302 u60 60) u84 84) u124 124),Z7833,(R Z535 u12 12)⟩,⟨(R u93 Z1487 93),(R (R Z5295 u60 60) u124 124),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2315 109),Z6048,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3207,Z6833,Z3207,Z3207⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4668,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5425,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2497 49),Z6252,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3498,Z7182,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3811,(R (R Z7469 u16 16) u80 80),(R u65 Z118 65)⟩,⟨(R Z1147 u88 88),(R (R Z4848 u8 8) u127 127),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R (R u102 Z1971 102) u104 104),Z5615,(R (R u102 Z1971 102) u104 104),(R (R u102 Z1971 102) u104 104)⟩,⟨Z2705,Z6444,Z2705,Z2705⟩⟩,⟨⟨Z343,Z4151,(R Z7740 u64 64),Z343⟩,⟨Z1356,(R (R Z5175 u60 60) u124 124),Z1356,Z1356⟩,⟨Z2193,(R (R (R Z5861 u60 60) u124 124) u127 127),Z2193,Z2193⟩,⟨(R u113 Z2939 113),Z6666,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z557,Z4406,Z557,Z557⟩,⟨(R u29 Z1503 29),(R Z5321 u84 84),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2333 45),Z6094,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R Z3316 u124 124),(R Z6856 u104 104),(R Z3316 u124 124),(R Z3316 u124 124)⟩⟩,⟨⟨(R Z930 u84 84),(R (R (R Z4727 u60 60) u124 124) u127 127),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u102 Z1756 102),Z5458,(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u113 Z2519 113),(R (R Z6309 u16 16) u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3575,Z7281,Z3575,Z3575⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3591,(R (R Z7301 u16 16) u80 80),(R u1 Z6 1)⟩,⟨Z936,(R (R Z4752 u8 8) u84 84),Z936,Z936⟩,⟨(R u39 Z1782 39),(R Z5463 u127 127),(R u39 Z1782 39),(R u39 Z1782 39)⟩,⟨(R u49 Z2525 49),(R (R Z6314 u16 16) u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u65 Z129 65),Z3843,(R (R Z7474 u16 16) u80 80),(R u65 Z129 65)⟩,⟨(R u24 Z1155 24),(R Z4862 u8 8),(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R (R u102 Z1976 102) u104 104),(R (R Z5647 u60 60) u124 124),(R (R u102 Z1976 102) u104 104),(R (R u102 Z1976 102) u104 104)⟩,⟨Z2749,(R Z6504 u104 104),Z2749,Z2749⟩⟩,⟨⟨(R Z351 u103 103),Z4175,(R Z7745 u104 104),(R Z351 u103 103)⟩,⟨Z1362,Z5181,Z1362,Z1362⟩,⟨Z2206,(R (R Z5869 u60 60) u124 124),Z2206,Z2206⟩,⟨(R Z2968 u60 60),Z6692,(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨(R u76 Z600 76),Z4416,(R u76 Z600 76),(R u76 Z600 76)⟩,⟨(R u29 Z1508 29),(R Z5327 u84 84),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 (R u102 Z2357 102) 109),(R (R Z6112 u16 16) u80 80),(R u109 (R u102 Z2357 102) 109),(R u109 (R u102 Z2357 102) 109)⟩,⟨Z3325,(R (R Z6862 u64 64) u104 104),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3644,(R (R Z7402 u16 16) u80 80),(R u65 Z29 65)⟩,⟨Z991,(R Z4780 u8 8),Z991,Z991⟩,⟨Z1824,(R (R Z5506 u60 60) u124 124),Z1824,Z1824⟩,⟨(R u113 Z2556 113),(R (R Z6342 u16 16) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R Z190 u84 84),Z3880,Z7497,(R Z190 u84 84)⟩,⟨(R u24 Z1203 24),Z5061,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R u39 Z2038 39),(R (R Z5702 u60 60) u124 124),(R u39 Z2038 39),(R u39 Z2038 39)⟩,⟨(R u102 Z2776 102),Z6548,(R u102 Z2776 102),(R u102 Z2776 102)⟩⟩,⟨⟨Z455,Z4216,Z7776,Z455⟩,⟨Z1395,(R (R (R Z5205 u60 60) u84 84) u124 124),Z1395,Z1395⟩,⟨Z2239,Z5978,Z2239,Z2239⟩,⟨Z3016,(R (R Z6779 u16 16) u80 80),Z3016,Z3016⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z4504 u60 60) u124 124),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1555 29),(R Z5366 u84 84),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2395 45),Z6152,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3373,Z6956,Z3373,Z3373⟩⟩⟩,⟨⟨⟨Z61,Z3726,(R (R Z7438 u16 16) u80 80),Z61⟩,⟨(R u24 Z1007 24),(R Z4800 u8 8),(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨Z1846,(R Z5541 u127 127),Z1846,Z1846⟩,⟨(R u113 Z2604 113),Z6376,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z275,(R Z3994 u8 8),Z7578,Z275⟩,⟨(R u93 Z1292 93),(R (R Z5087 u84 84) u127 127),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2146,(R (R Z5747 u60 60) u124 124),Z2146,Z2146⟩,⟨(R Z2836 u103 103),Z6592,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨(R u76 Z498 76),(R Z4254 u84 84),(R Z7808 u104 104),(R u76 Z498 76)⟩,⟨Z1440,(R (R Z5255 u60 60) u124 124),Z1440,Z1440⟩,⟨Z2279,Z6018,Z2279,Z2279⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6807,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R Z748 u16 16),(R (R Z4579 u60 60) u124 124),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1606,(R (R Z5407 u84 84) u127 127),Z1606,Z1606⟩,⟨Z2473,Z6208,Z2473,Z2473⟩,⟨Z3460,Z7124,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3771,(R (R Z7458 u16 16) u80 80),(R u1 Z92 1)⟩,⟨(R u24 Z1111 24),(R Z4827 u8 8),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R u45 (R u39 Z1885 39) 45),Z5582,(R u45 (R u39 Z1885 39) 45),(R u45 (R u39 Z1885 39) 45)⟩,⟨(R Z2652 u60 60),(R Z6418 u104 104),(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨Z294,(R Z4042 u8 8),Z7699,Z294⟩,⟨Z1342,(R (R Z5124 u60 60) u124 124),Z1342,Z1342⟩,⟨Z2178,(R (R Z5840 u60 60) u124 124),Z2178,Z2178⟩,⟨Z2868,Z6630,Z2868,Z2868⟩⟩,⟨⟨(R u76 Z542 76),Z4314,(R Z7845 u64 64),(R u76 Z542 76)⟩,⟨(R u93 Z1492 93),(R Z5306 u127 127),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2320 109),Z6066,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R Z3235 u64 64),Z6842,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4699 u60 60) u124 124),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5439,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2508 113),Z6270,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3506,(R (R Z7195 u16 16) u80 80),Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3614,Z7347,(R u1 Z16 1)⟩,⟨Z960,(R Z4757 u8 8),Z960,Z960⟩,⟨Z1800,(R (R Z5470 u60 60) u124 124),Z1800,Z1800⟩,⟨(R u49 Z2529 49),(R (R (R Z6320 u16 16) u80 80) u104 104),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R (R Z162 u8 8) u12 12),Z3855,(R (R (R Z7478 u16 16) u64 64) u80 80),(R (R Z162 u8 8) u12 12)⟩,⟨Z1186,(R Z4885 u8 8),Z1186,Z1186⟩,⟨(R u39 Z1983 39),Z5659,(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨(R Z2758 u38 38),Z6516,(R Z2758 u38 38),(R Z2758 u38 38)⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),(R (R Z4180 u60 60) u124 124),(R Z7753 u64 64),(R (R Z401 u80 80) u104 104)⟩,⟨Z1368,Z5188,Z1368,Z1368⟩,⟨Z2212,Z5954,Z2212,Z2212⟩,⟨Z2989,Z6701,Z2989,Z2989⟩⟩,⟨⟨(R u76 Z607 76),(R (R Z4458 u60 60) u124 124),(R u76 Z607 76),(R u76 Z607 76)⟩,⟨(R u93 Z1528 93),(R Z5335 u84 84),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2361 109),Z6120,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3332,(R Z6868 u64 64),Z3332,Z3332⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3682,(R (R Z7406 u16 16) u80 80),(R u65 Z34 65)⟩,⟨(R u24 Z995 24),(R (R Z4784 u8 8) u84 84),(R u24 Z995 24),(R u24 Z995 24)⟩,⟨Z1828,Z5522,Z1828,Z1828⟩,⟨(R u49 Z2576 49),(R (R (R Z6346 u16 16) u64 64) u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u1 Z207 1),Z3884,Z7516,(R u1 Z207 1)⟩,⟨(R u24 Z1210 24),Z5067,(R u24 Z1210 24),(R u24 Z1210 24)⟩,⟨(R u45 Z2089 45),(R Z5716 u127 127),(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨Z2787,Z6558,Z2787,Z2787⟩⟩,⟨⟨Z476,Z4235,Z7785,Z476⟩,⟨Z1408,Z5212,Z1408,Z1408⟩,⟨Z2243,Z5990,Z2243,Z2243⟩,⟨Z3041,(R (R Z6784 u16 16) u80 80),Z3041,Z3041⟩⟩,⟨⟨Z671,(R Z4511 u127 127),Z671,Z671⟩,⟨(R u29 Z1565 29),(R (R Z5372 u84 84) u127 127),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2409 109),Z6164,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3412,(R (R Z7069 u16 16) u80 80),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3735,(R (R (R Z7445 u16 16) u80 80) u104 104),(R u65 Z65 65)⟩,⟨(R u29 Z1044 29),(R Z4809 u8 8),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1853,(R (R Z5548 u60 60) u124 124),Z1853,Z1853⟩,⟨(R u113 Z2614 113),Z6384,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u102 Z282 102),(R Z4007 u8 8),(R Z7606 u104 104),(R u102 Z282 102)⟩,⟨Z1307,(R (R Z5099 u60 60) u124 124),Z1307,Z1307⟩,⟨Z2156,(R Z5752 u127 127),Z2156,Z2156⟩,⟨Z2840,(R Z6602 u104 104),Z2840,Z2840⟩⟩,⟨⟨Z502,(R Z4261 u84 84),(R Z7815 u104 104),Z502⟩,⟨(R (R Z1461 u84 84) u124 124),(R (R Z5265 u60 60) u124 124),(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,⟨(R Z2289 u124 124),(R Z6026 u64 64),(R Z2289 u124 124),(R Z2289 u124 124)⟩,⟨(R Z3180 u64 64),Z6812,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R Z771 u80 80),(R Z4588 u127 127),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R (R Z1653 u80 80) u88 88),(R Z5413 u84 84),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R (R Z2485 u80 80) u104 104),Z6220,(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,⟨Z3467,(R Z7145 u104 104),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3793,(R (R (R Z7462 u16 16) u80 80) u104 104),(R u1 Z102 1)⟩,⟨Z1139,(R (R Z4837 u8 8) u127 127),Z1139,Z1139⟩,⟨(R u109 Z1917 109),(R Z5586 u127 127),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R Z2675 u124 124),Z6428,(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R Z321 u8 8),(R (R Z4047 u8 8) u127 127),(R Z7722 u64 64),(R Z321 u8 8)⟩,⟨Z1347,Z5136,Z1347,Z1347⟩,⟨Z2184,(R (R Z5850 u60 60) u124 124),Z2184,Z2184⟩,⟨(R (R Z2890 u88 88) u104 104),Z6640,(R (R Z2890 u88 88) u104 104),(R (R Z2890 u88 88) u104 104)⟩⟩,⟨⟨(R u76 Z546 76),(R (R Z4359 u60 60) u124 124),(R u76 Z546 76),(R u76 Z546 76)⟩,⟨(R u93 Z1496 93),(R (R Z5310 u60 60) u124 124),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2324 109),Z6074,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3306,(R Z6847 u64 64),Z3306,Z3306⟩⟩,⟨⟨Z901,(R (R Z4712 u60 60) u124 124),Z901,Z901⟩,⟨(R Z1734 u38 38),Z5443,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u113 Z2512 113),(R (R Z6294 u16 16) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3547,Z7224,Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3620,(R Z7371 u104 104),(R u65 Z21 65)⟩,⟨Z981,(R Z4766 u8 8),Z981,Z981⟩,⟨Z1815,(R (R Z5491 u60 60) u124 124),Z1815,Z1815⟩,⟨Z2548,(R (R Z6324 u16 16) u80 80),Z2548,Z2548⟩⟩,⟨⟨(R (R Z166 u8 8) u12 12),Z3866,(R (R Z7486 u16 16) u80 80),(R (R Z166 u8 8) u12 12)⟩,⟨Z1193,(R Z4889 u8 8),Z1193,Z1193⟩,⟨(R u39 Z1993 39),(R (R Z5669 u60 60) u124 124),(R u39 Z1993 39),(R u39 Z1993 39)⟩,⟨Z2764,Z6528,Z2764,Z2764⟩⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),(R Z4187 u127 127),(R Z7768 u64 64),(R (R (R Z405 u80 80) u88 88) u104 104)⟩,⟨Z1380,(R Z5192 u127 127),Z1380,Z1380⟩,⟨Z2223,Z5962,Z2223,Z2223⟩,⟨(R Z2993 u124 124),Z6735,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R (R u76 Z614 76) u80 80),Z4464,(R (R u76 Z614 76) u80 80),(R (R u76 Z614 76) u80 80)⟩,⟨(R u93 Z1532 93),(R Z5341 u84 84),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2365 109),Z6134,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3339,(R Z6873 u64 64),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3708,(R (R Z7413 u16 16) u80 80),(R u1 Z38 1)⟩,⟨Z999,(R (R Z4788 u8 8) u84 84),Z999,Z999⟩,⟨Z1832,(R (R Z5529 u60 60) u124 124),Z1832,Z1832⟩,⟨(R u49 Z2586 49),Z6358,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u65 Z232 65),(R Z3979 u8 8),Z7533,(R u65 Z232 65)⟩,⟨(R u24 Z1219 24),(R Z5073 u84 84),(R u24 Z1219 24),(R u24 Z1219 24)⟩,⟨(R u109 Z2116 109),Z5736,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u39 Z2801 39),(R Z6572 u104 104),(R u39 Z2801 39),(R u39 Z2801 39)⟩⟩,⟨⟨(R Z483 u12 12),(R (R Z4242 u60 60) u124 124),(R Z7796 u64 64),(R Z483 u12 12)⟩,⟨Z1412,Z5224,Z1412,Z1412⟩,⟨(R (R Z2266 u12 12) u60 60),(R Z5998 u104 104),(R (R Z2266 u12 12) u60 60),(R (R Z2266 u12 12) u60 60)⟩,⟨(R (R Z3048 u124 124) u127 127),(R (R Z6788 u16 16) u80 80),(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨(R Z718 u80 80),Z4531,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u29 Z1569 29),(R Z5380 u84 84),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨Z2440,Z6180,Z2440,Z2440⟩,⟨Z3424,(R (R Z7075 u16 16) u80 80),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3741,(R (R Z7450 u16 16) u80 80),(R u65 Z69 65)⟩,⟨(R u93 Z1082 93),(R Z4816 u8 8),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1860,(R Z5571 u127 127),Z1860,Z1860⟩,⟨Z2626,Z6394,Z2626,Z2626⟩⟩,⟨⟨(R u102 Z286 102),(R Z4023 u8 8),Z7628,(R u102 Z286 102)⟩,⟨Z1323,Z5108,Z1323,Z1323⟩,⟨Z2160,(R (R Z5776 u60 60) u124 124),Z2160,Z2160⟩,⟨Z2846,(R Z6612 u104 104),Z2846,Z2846⟩⟩,⟨⟨Z530,(R Z4294 u84 84),(R Z7822 u64 64),Z530⟩,⟨(R u93 Z1484 93),(R (R Z5274 u60 60) u124 124),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2312 45),Z6038,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3195,Z6829,Z3195,Z3195⟩⟩,⟨⟨Z776,(R (R Z4663 u60 60) u124 124),Z776,Z776⟩,⟨(R (R Z1657 u80 80) u88 88),(R (R Z5417 u84 84) u127 127),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u49 Z2491 49),(R (R Z6236 u16 16) u80 80),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3493,Z7159,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3799,(R (R (R Z7466 u16 16) u80 80) u104 104),(R u65 Z115 65)⟩,⟨(R Z1144 u88 88),(R Z4845 u8 8),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u102 Z1968 102),Z5611,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R (R Z2679 u84 84) u124 124),Z6438,(R (R Z2679 u84 84) u124 124),(R (R Z2679 u84 84) u124 124)⟩⟩,⟨⟨Z332,Z4132,Z7735,Z332⟩,⟨Z1353,Z5146,Z1353,Z1353⟩,⟨Z2188,(R (R Z5857 u60 60) u124 124),Z2188,Z2188⟩,⟨(R u113 Z2921 113),Z6656,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z551,Z4375,Z551,Z551⟩,⟨Z1500,(R Z5316 u84 84),Z1500,Z1500⟩,⟨Z2329,Z6086,Z2329,Z2329⟩,⟨(R (R Z3313 u124 124) u127 127),Z6853,(R (R Z3313 u124 124) u127 127),(R (R Z3313 u124 124) u127 127)⟩⟩,⟨⟨Z907,(R (R Z4723 u60 60) u124 124),Z907,Z907⟩,⟨(R u102 Z1751 102),(R Z5453 u127 127),(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R u113 Z2516 113),(R (R Z6300 u16 16) u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3563,(R Z7269 u104 104),Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3637,Z7393,(R u65 Z25 65)⟩,⟨(R Z985 u84 84),(R Z4770 u8 8),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1820,(R Z5498 u127 127),Z1820,Z1820⟩,⟨(R u113 Z2552 113),(R (R Z6332 u16 16) u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u76 Z176 76),Z3875,Z7492,(R u76 Z176 76)⟩,⟨(R Z1198 u88 88),(R (R (R Z4898 u8 8) u60 60) u124 124),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u39 Z2001 39),(R (R Z5695 u60 60) u124 124),(R u39 Z2001 39),(R u39 Z2001 39)⟩,⟨(R u102 Z2772 102),(R Z6540 u104 104),(R u102 Z2772 102),(R u102 Z2772 102)⟩⟩,⟨⟨Z429,Z4206,(R Z7772 u104 104),Z429⟩,⟨Z1390,(R Z5197 u84 84),Z1390,Z1390⟩,⟨Z2235,(R (R Z5970 u16 16) u80 80),Z2235,Z2235⟩,⟨Z2997,Z6770,Z2997,Z2997⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4494,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1536 93),(R Z5353 u84 84),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u45 Z2385 45),Z6142,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3357,(R (R Z6932 u16 16) u80 80),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3719,(R (R Z7421 u16 16) u80 80),(R u1 Z42 1)⟩,⟨Z1003,(R (R (R (R Z4796 u8 8) u60 60) u84 84) u124 124),Z1003,Z1003⟩,⟨Z1836,Z5536,Z1836,Z1836⟩,⟨(R u49 Z2590 49),Z6366,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z255,(R Z3984 u8 8),Z7554,Z255⟩,⟨Z1278,(R Z5082 u84 84),Z1278,Z1278⟩,⟨Z2133,Z5741,Z2133,Z2133⟩,⟨Z2817,Z6580,Z2817,Z2817⟩⟩,⟨⟨Z491,Z4247,(R Z7803 u104 104),Z491⟩,⟨Z1418,(R (R Z5244 u60 60) u124 124),Z1418,Z1418⟩,⟨(R u76 Z2272 76),Z6008,(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨Z3105,Z6799,Z3105,Z3105⟩⟩,⟨⟨Z724,Z4567,Z724,Z724⟩,⟨(R u93 Z1590 93),(R Z5401 u84 84),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6194,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3452,(R (R (R Z7081 u16 16) u64 64) u80 80),Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z88,Z3762,(R (R Z7454 u16 16) u80 80),Z88⟩,⟨(R u24 Z1099 24),(R Z4822 u8 8),(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨(R Z1867 u104 104),Z5577,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨Z2647,Z6410,Z2647,Z2647⟩⟩,⟨⟨Z290,(R Z4036 u8 8),Z7693,Z290⟩,⟨Z1330,(R (R Z5112 u60 60) u124 124),Z1330,Z1330⟩,⟨Z2170,(R Z5785 u127 127),Z2170,Z2170⟩,⟨(R u24 Z2853 24),(R Z6620 u104 104),(R u24 Z2853 24),(R u24 Z2853 24)⟩⟩,⟨⟨(R Z536 u12 12),(R (R (R Z4303 u60 60) u84 84) u124 124),(R Z7836 u64 64),(R Z536 u12 12)⟩,⟨(R u93 Z1488 93),(R (R Z5300 u60 60) u124 124),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2316 109),Z6050,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3208,(R Z6838 u64 64),Z3208,Z3208⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4682 u60 60) u124 124),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5426,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2502 49),Z6258,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3500,(R (R Z7188 u16 16) u80 80),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3813,(R (R Z7470 u16 16) u80 80),(R u65 Z125 65)⟩,⟨Z1148,(R Z4855 u8 8),Z1148,Z1148⟩,⟨(R (R u102 Z1972 102) u104 104),(R Z5616 u127 127),(R (R u102 Z1972 102) u104 104),(R (R u102 Z1972 102) u104 104)⟩,⟨(R u113 Z2708 113),Z6494,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z347,Z4152,(R Z7741 u104 104),Z347⟩,⟨Z1357,Z5176,Z1357,Z1357⟩,⟨Z2197,(R (R Z5863 u60 60) u124 124),Z2197,Z2197⟩,⟨Z2946,Z6668,Z2946,Z2946⟩⟩,⟨⟨Z564,(R (R Z4409 u60 60) u124 124),Z564,Z564⟩,⟨(R u29 Z1504 29),(R Z5322 u84 84),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2335 45),Z6096,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3317,(R Z6857 u104 104),Z3317,Z3317⟩⟩,⟨⟨(R Z931 u84 84),(R (R (R Z4728 u60 60) u124 124) u127 127),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u102 Z1757 102),Z5459,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R u113 Z2521 113),(R (R Z6310 u16 16) u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3581,(R (R Z7293 u16 16) u80 80),Z3581,Z3581⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3595,(R (R Z7304 u16 16) u80 80),(R u1 Z8 1)⟩,⟨Z941,(R Z4753 u8 8),Z941,Z941⟩,⟨(R u39 Z1783 39),Z5466,(R u39 Z1783 39),(R u39 Z1783 39)⟩,⟨(R u49 Z2526 49),(R (R Z6315 u16 16) u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u65 Z130 65),Z3852,(R (R Z7475 u16 16) u80 80),(R u65 Z130 65)⟩,⟨(R u24 Z1158 24),(R Z4864 u8 8),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R u39 Z1978 39),(R (R Z5650 u60 60) u124 124),(R u39 Z1978 39),(R u39 Z1978 39)⟩,⟨Z2752,Z6506,Z2752,Z2752⟩⟩,⟨⟨(R Z352 u103 103),Z4176,(R Z7746 u104 104),(R Z352 u103 103)⟩,⟨Z1363,(R Z5182 u127 127),Z1363,Z1363⟩,⟨Z2209,(R (R (R Z5870 u60 60) u124 124) u127 127),Z2209,Z2209⟩,⟨(R Z2970 u60 60),Z6693,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R u76 Z601 76),Z4431,(R u76 Z601 76),(R u76 Z601 76)⟩,⟨(R u29 Z1509 29),(R Z5328 u84 84),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2358 109),Z6114,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3327,Z6863,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3649,(R (R (R Z7403 u16 16) u80 80) u104 104),(R u65 Z30 65)⟩,⟨Z992,(R (R (R Z4781 u8 8) u60 60) u124 124),Z992,Z992⟩,⟨Z1825,(R (R (R Z5507 u60 60) u124 124) u127 127),Z1825,Z1825⟩,⟨(R u113 Z2557 113),(R (R Z6343 u16 16) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z194,Z3881,Z7498,Z194⟩,⟨(R u24 Z1205 24),Z5062,(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨Z2047,(R (R Z5705 u60 60) u124 124),Z2047,Z2047⟩,⟨(R u102 Z2777 102),Z6552,(R u102 Z2777 102),(R u102 Z2777 102)⟩⟩,⟨⟨Z459,Z4227,Z7778,Z459⟩,⟨Z1396,Z5208,Z1396,Z1396⟩,⟨Z2240,Z5980,Z2240,Z2240⟩,⟨Z3018,(R (R Z6780 u16 16) u80 80),Z3018,Z3018⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4507,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1556 29),(R Z5368 u84 84),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u45 (R u39 Z2396 39) 45),Z6154,(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩,⟨Z3375,Z7049,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3729,(R (R Z7442 u16 16) u80 80),(R u65 Z62 65)⟩,⟨(R u24 Z1008 24),(R Z4802 u8 8),(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨Z1847,Z5544,Z1847,Z1847⟩,⟨(R u113 Z2605 113),Z6378,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z276,(R Z3996 u8 8),Z7582,Z276⟩,⟨(R u93 Z1293 93),Z5090,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2150,(R Z5749 u127 127),Z2150,Z2150⟩,⟨(R (R Z2837 u103 103) u127 127),Z6594,(R (R Z2837 u103 103) u127 127),(R (R Z2837 u103 103) u127 127)⟩⟩,⟨⟨(R u76 Z499 76),(R Z4256 u84 84),(R (R Z7811 u64 64) u104 104),(R u76 Z499 76)⟩,⟨(R u76 Z1442 76),(R Z5257 u127 127),(R u76 Z1442 76),(R u76 Z1442 76)⟩,⟨(R u76 Z2281 76),Z6020,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6808,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z750,(R (R Z4580 u60 60) u124 124),Z750,Z750⟩,⟨(R (R Z1629 u16 16) u64 64),(R Z5408 u84 84),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R Z2482 u104 104),Z6212,(R Z2482 u104 104),(R Z2482 u104 104)⟩,⟨Z3462,(R Z7137 u104 104),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3773,(R (R Z7459 u16 16) u80 80),(R u1 Z99 1)⟩,⟨Z1127,(R Z4828 u8 8),Z1127,Z1127⟩,⟨(R u45 (R u39 Z1886 39) 45),(R Z5583 u127 127),(R u45 (R u39 Z1886 39) 45),(R u45 (R u39 Z1886 39) 45)⟩,⟨(R Z2653 u60 60),(R Z6420 u104 104),(R Z2653 u60 60),(R Z2653 u60 60)⟩⟩,⟨⟨Z300,(R Z4043 u8 8),(R Z7704 u64 64),Z300⟩,⟨Z1344,Z5127,Z1344,Z1344⟩,⟨Z2179,(R (R Z5844 u60 60) u124 124),Z2179,Z2179⟩,⟨Z2871,Z6632,Z2871,Z2871⟩⟩,⟨⟨(R u76 Z543 76),Z4328,Z7849,(R u76 Z543 76)⟩,⟨(R u93 Z1493 93),(R (R Z5307 u60 60) u124 124),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2321 109),Z6068,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3237,Z6843,Z3237,Z3237⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4700 u60 60) u124 124),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5440 u60 60) u124 124),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2509 113),Z6278,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3540,(R (R Z7196 u16 16) u80 80),Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3615,Z7356,(R u1 Z18 1)⟩,⟨Z962,(R Z4758 u8 8),Z962,Z962⟩,⟨(R Z1812 u103 103),(R Z5472 u127 127),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u49 Z2530 49),(R (R Z6321 u16 16) u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R (R Z163 u8 8) u12 12),Z3856,(R (R Z7481 u16 16) u80 80),(R (R Z163 u8 8) u12 12)⟩,⟨Z1187,(R (R (R Z4886 u8 8) u60 60) u124 124),Z1187,Z1187⟩,⟨(R u39 Z1984 39),(R (R Z5660 u60 60) u124 124),(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨(R Z2760 u38 38),Z6518,(R Z2760 u38 38),(R Z2760 u38 38)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z4183,Z7754,(R (R Z402 u88 88) u104 104)⟩,⟨Z1369,(R Z5189 u127 127),Z1369,Z1369⟩,⟨Z2215,Z5956,Z2215,Z2215⟩,⟨Z2990,Z6704,Z2990,Z2990⟩⟩,⟨⟨(R u76 Z611 76),(R (R Z4459 u60 60) u124 124),(R u76 Z611 76),(R u76 Z611 76)⟩,⟨(R u93 Z1529 93),(R Z5336 u84 84),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2362 109),Z6128,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3333,Z6869,Z3333,Z3333⟩⟩⟩,⟨⟨⟨Z35,Z3684,(R (R Z7409 u16 16) u80 80),Z35⟩,⟨(R u24 Z996 24),(R (R Z4785 u8 8) u84 84),(R u24 Z996 24),(R u24 Z996 24)⟩,⟨Z1829,Z5525,Z1829,Z1829⟩,⟨(R u49 Z2577 49),(R (R (R Z6348 u16 16) u64 64) u80 80),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z218,Z3885,Z7525,Z218⟩,⟨(R u24 Z1212 24),(R (R Z5070 u60 60) u124 124),(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨(R u45 Z2090 45),Z5732,(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨(R u39 Z2795 39),Z6562,(R u39 Z2795 39),(R u39 Z2795 39)⟩⟩,⟨⟨Z477,Z4238,(R Z7786 u64 64),Z477⟩,⟨Z1409,Z5218,Z1409,Z1409⟩,⟨Z2244,Z5992,Z2244,Z2244⟩,⟨Z3045,(R (R (R Z6785 u16 16) u80 80) u104 104),Z3045,Z3045⟩⟩,⟨⟨(R Z694 u16 16),Z4515,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u29 Z1566 29),(R Z5376 u84 84),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u109 Z2412 109),(R (R Z6174 u16 16) u80 80),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3413,(R (R Z7071 u16 16) u80 80),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3737,(R (R Z7446 u16 16) u80 80),(R u65 Z66 65)⟩,⟨(R u93 Z1070 93),(R (R (R Z4810 u8 8) u60 60) u124 124),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1854,(R Z5550 u127 127),Z1854,Z1854⟩,⟨(R u113 Z2615 113),Z6386,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u102 Z283 102),(R Z4008 u8 8),Z7618,(R u102 Z283 102)⟩,⟨Z1310,Z5100,Z1310,Z1310⟩,⟨Z2157,Z5768,Z2157,Z2157⟩,⟨Z2841,(R Z6604 u104 104),Z2841,Z2841⟩⟩,⟨⟨Z510,(R Z4262 u84 84),Z7818,Z510⟩,⟨(R u29 Z1468 29),(R Z5267 u127 127),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2297 45),Z6030,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R Z3181 u64 64),Z6813,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R Z772 u80 80),Z4651,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R Z1654 u88 88),(R (R Z5414 u84 84) u127 127),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R (R Z2486 u80 80) u104 104),Z6224,(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩,⟨Z3488,(R Z7146 u104 104),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3794,(R (R (R Z7463 u16 16) u80 80) u104 104),(R u1 Z103 1)⟩,⟨Z1140,(R Z4838 u8 8),Z1140,Z1140⟩,⟨(R u102 Z1956 102),(R (R Z5595 u60 60) u124 124),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R (R Z2676 u84 84) u124 124),Z6432,(R (R Z2676 u84 84) u124 124),(R (R Z2676 u84 84) u124 124)⟩⟩,⟨⟨Z328,(R (R Z4048 u8 8) u127 127),(R Z7731 u64 64),Z328⟩,⟨Z1348,(R Z5137 u127 127),Z1348,Z1348⟩,⟨Z2185,(R (R (R Z5851 u60 60) u124 124) u127 127),Z2185,Z2185⟩,⟨(R (R Z2891 u88 88) u104 104),Z6644,(R (R Z2891 u88 88) u104 104),(R (R Z2891 u88 88) u104 104)⟩⟩,⟨⟨(R u76 Z547 76),(R (R Z4360 u60 60) u124 124),(R u76 Z547 76),(R u76 Z547 76)⟩,⟨(R u93 Z1497 93),(R (R (R Z5311 u60 60) u124 124) u127 127),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2325 109),Z6076,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3310,(R Z6848 u104 104),Z3310,Z3310⟩⟩,⟨⟨Z904,Z4716,Z904,Z904⟩,⟨(R Z1735 u38 38),Z5447,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u113 Z2513 113),(R (R Z6295 u16 16) u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3550,(R Z7240 u104 104),Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3632,Z7377,(R u65 Z22 65)⟩,⟨Z982,(R (R Z4767 u8 8) u127 127),Z982,Z982⟩,⟨(R Z1817 u103 103),(R Z5493 u127 127),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2549 113),(R (R Z6326 u16 16) u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R (R Z167 u8 8) u12 12),Z3868,(R (R (R Z7487 u16 16) u64 64) u80 80),(R (R Z167 u8 8) u12 12)⟩,⟨(R Z1195 u88 88),(R (R (R Z4891 u8 8) u60 60) u124 124),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u39 Z1996 39),Z5687,(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R u102 Z2768 102),Z6534,(R u102 Z2768 102),(R u102 Z2768 102)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4188 u127 127),(R Z7769 u104 104),(R u1 Z408 1)⟩,⟨Z1382,(R Z5193 u84 84),Z1382,Z1382⟩,⟨Z2224,Z5964,Z2224,Z2224⟩,⟨(R Z2994 u124 124),Z6743,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R u76 Z615 76),(R Z4466 u127 127),(R u76 Z615 76),(R u76 Z615 76)⟩,⟨(R u93 Z1533 93),(R Z5342 u84 84),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨Z2382,Z6136,Z2382,Z2382⟩,⟨Z3342,Z6874,Z3342,Z3342⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3710,(R (R Z7416 u16 16) u80 80),(R u1 Z39 1)⟩,⟨(R u24 Z1000 24),(R (R Z4789 u8 8) u84 84),(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨Z1833,Z5530,Z1833,Z1833⟩,⟨(R u49 Z2587 49),Z6360,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u65 Z233 65),(R Z3980 u8 8),Z7546,(R u65 Z233 65)⟩,⟨(R u24 (R Z1224 u8 8) 24),(R Z5075 u84 84),(R u24 (R Z1224 u8 8) 24),(R u24 (R Z1224 u8 8) 24)⟩,⟨(R u109 Z2121 109),(R Z5737 u127 127),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2802,Z6574,Z2802,Z2802⟩⟩,⟨⟨(R u76 Z486 76),(R (R Z4243 u60 60) u124 124),(R Z7797 u104 104),(R u76 Z486 76)⟩,⟨Z1413,(R (R Z5232 u60 60) u124 124),Z1413,Z1413⟩,⟨(R (R Z2268 u12 12) u60 60),(R Z6000 u104 104),(R (R Z2268 u12 12) u60 60),(R (R Z2268 u12 12) u60 60)⟩,⟨(R Z3049 u124 124),(R (R Z6791 u16 16) u80 80),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R Z719 u80 80),(R (R Z4542 u60 60) u124 124),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u93 Z1580 93),(R (R Z5381 u84 84) u127 127),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R Z2456 u64 64),Z6182,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3427,(R (R Z7076 u16 16) u80 80),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3756,(R (R Z7451 u16 16) u80 80),(R u65 Z70 65)⟩,⟨(R u93 Z1083 93),(R Z4819 u8 8),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1864,Z5573,Z1864,Z1864⟩,⟨Z2628,Z6396,Z2628,Z2628⟩⟩,⟨⟨Z287,(R Z4027 u8 8),(R Z7629 u64 64),Z287⟩,⟨Z1327,Z5109,Z1327,Z1327⟩,⟨Z2162,(R Z5778 u127 127),Z2162,Z2162⟩,⟨(R u24 Z2847 24),(R Z6614 u104 104),(R u24 Z2847 24),(R u24 Z2847 24)⟩⟩,⟨⟨Z531,(R Z4298 u84 84),(R Z7829 u64 64),Z531⟩,⟨(R u93 Z1485 93),Z5275,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2313 109),(R (R Z6042 u16 16) u80 80),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3205,Z6830,Z3205,Z3205⟩⟩,⟨⟨Z830,(R (R Z4664 u60 60) u124 124),Z830,Z830⟩,⟨(R (R Z1658 u80 80) u88 88),Z5420,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u49 Z2495 49),Z6238,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3495,Z7168,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3800,(R (R (R (R Z7467 u16 16) u64 64) u80 80) u104 104),(R u65 Z116 65)⟩,⟨(R Z1145 u88 88),(R (R (R Z4846 u8 8) u60 60) u124 124),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u102 Z1969 102),Z5613,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R (R Z2680 u84 84) u124 124),Z6440,(R (R Z2680 u84 84) u124 124),(R (R Z2680 u84 84) u124 124)⟩⟩,⟨⟨Z334,Z4136,Z7736,Z334⟩,⟨Z1354,(R (R Z5154 u60 60) u124 124),Z1354,Z1354⟩,⟨Z2189,(R Z5859 u127 127),Z2189,Z2189⟩,⟨(R u113 Z2928 113),Z6658,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z554,Z4379,Z554,Z554⟩,⟨(R u29 Z1501 29),(R Z5317 u84 84),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2330 45),Z6088,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R Z3314 u127 127),Z6854,(R Z3314 u127 127),(R Z3314 u127 127)⟩⟩,⟨⟨Z926,(R (R Z4724 u60 60) u124 124),Z926,Z926⟩,⟨Z1753,Z5454,Z1753,Z1753⟩,⟨(R u113 Z2517 113),(R (R Z6306 u16 16) u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3566,(R Z7270 u104 104),Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3639,(R (R Z7398 u16 16) u80 80),(R u65 Z26 65)⟩,⟨(R Z986 u84 84),(R Z4773 u8 8),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1821,(R (R Z5500 u60 60) u124 124),Z1821,Z1821⟩,⟨(R u113 Z2553 113),(R (R Z6334 u16 16) u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u76 Z178 76),Z3876,Z7494,(R u76 Z178 76)⟩,⟨(R Z1199 u88 88),(R (R (R Z4901 u8 8) u60 60) u124 124),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u39 Z2002 39),(R Z5697 u127 127),(R u39 Z2002 39),(R u39 Z2002 39)⟩,⟨Z2773,Z6542,Z2773,Z2773⟩⟩,⟨⟨(R u65 Z434 65),Z4207,(R Z7773 u104 104),(R u65 Z434 65)⟩,⟨Z1391,(R Z5198 u84 84),Z1391,Z1391⟩,⟨Z2236,(R (R Z5972 u16 16) u80 80),Z2236,Z2236⟩,⟨(R Z2998 u124 124),(R Z6771 u104 104),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4498,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1552,(R Z5357 u84 84),Z1552,Z1552⟩,⟨(R u45 Z2386 45),Z6144,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3359,(R (R Z6941 u16 16) u80 80),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3721,(R (R Z7435 u16 16) u80 80),(R u1 Z43 1)⟩,⟨Z1004,(R (R Z4797 u8 8) u84 84),Z1004,Z1004⟩,⟨Z1837,Z5537,Z1837,Z1837⟩,⟨(R u49 Z2591 49),Z6368,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z264,(R (R Z3987 u8 8) u84 84),Z7555,Z264⟩,⟨(R u93 Z1281 93),(R Z5084 u84 84),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2136,(R Z5742 u127 127),Z2136,Z2136⟩,⟨Z2820,Z6584,Z2820,Z2820⟩⟩,⟨⟨Z495,Z4248,(R Z7804 u104 104),Z495⟩,⟨Z1424,Z5245,Z1424,Z1424⟩,⟨Z2273,Z6012,Z2273,Z2273⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6800,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R Z745 u16 16),Z4574,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u93 Z1591 93),(R Z5403 u84 84),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R (R Z2460 u16 16) u64 64),Z6200,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3454,Z7082,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3763,(R (R Z7455 u16 16) u80 80),(R u1 Z89 1)⟩,⟨Z1105,(R (R (R Z4823 u8 8) u60 60) u124 124),Z1105,Z1105⟩,⟨(R Z1869 u104 104),(R (R Z5578 u60 60) u124 124),(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R Z2649 u60 60),Z6412,(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨(R u102 Z291 102),(R (R (R Z4038 u8 8) u60 60) u124 124),Z7694,(R u102 Z291 102)⟩,⟨Z1333,Z5113,Z1333,Z1333⟩,⟨Z2174,(R (R Z5786 u60 60) u124 124),Z2174,Z2174⟩,⟨(R u24 Z2856 24),(R Z6621 u104 104),(R u24 Z2856 24),(R u24 Z2856 24)⟩⟩,⟨⟨(R Z537 u12 12),(R (R (R Z4304 u60 60) u84 84) u124 124),(R Z7839 u64 64),(R Z537 u12 12)⟩,⟨(R u93 Z1489 93),Z5301,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2317 109),Z6052,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3209,Z6839,Z3209,Z3209⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4683 u60 60) u124 124),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5427,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2505 49),Z6260,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3501,(R (R Z7192 u16 16) u80 80),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3816,(R (R Z7471 u16 16) u80 80),(R u65 Z126 65)⟩,⟨(R u24 Z1149 24),(R (R (R Z4856 u8 8) u60 60) u124 124),(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨(R (R u102 Z1973 102) u104 104),(R (R Z5635 u60 60) u124 124),(R (R u102 Z1973 102) u104 104),(R (R u102 Z1973 102) u104 104)⟩,⟨(R u113 Z2713 113),Z6496,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R Z348 u103 103),Z4163,(R Z7742 u104 104),(R Z348 u103 103)⟩,⟨Z1358,(R Z5177 u127 127),Z1358,Z1358⟩,⟨Z2198,(R Z5865 u127 127),Z2198,Z2198⟩,⟨Z2952,Z6676,Z2952,Z2952⟩⟩,⟨⟨(R u76 Z593 76),(R (R Z4410 u60 60) u124 124),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u29 Z1505 29),(R Z5323 u84 84),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2336 45),Z6106,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3319,(R Z6858 u104 104),Z3319,Z3319⟩⟩,⟨⟨(R Z932 u84 84),(R Z4730 u127 127),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1762,Z5460,Z1762,Z1762⟩,⟨Z2522,(R (R Z6311 u16 16) u80 80),Z2522,Z2522⟩,⟨Z3582,(R (R Z7298 u16 16) u80 80),Z3582,Z3582⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3596,(R (R Z7305 u16 16) u80 80),(R u1 Z9 1)⟩,⟨Z957,(R Z4754 u8 8),Z957,Z957⟩,⟨Z1789,Z5467,Z1789,Z1789⟩,⟨(R u49 Z2527 49),(R (R Z6316 u16 16) u80 80),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z139,Z3853,(R (R Z7476 u16 16) u80 80),Z139⟩,⟨Z1167,(R (R (R Z4865 u8 8) u60 60) u124 124),Z1167,Z1167⟩,⟨(R u39 Z1980 39),(R (R (R Z5651 u60 60) u124 124) u127 127),(R u39 Z1980 39),(R u39 Z1980 39)⟩,⟨(R Z2755 u38 38),Z6508,(R Z2755 u38 38),(R Z2755 u38 38)⟩⟩,⟨⟨Z380,(R (R Z4178 u60 60) u124 124),(R (R Z7747 u64 64) u104 104),Z380⟩,⟨Z1364,(R (R Z5184 u60 60) u124 124),Z1364,Z1364⟩,⟨Z2210,(R (R (R Z5872 u60 60) u124 124) u127 127),Z2210,Z2210⟩,⟨Z2978,Z6694,Z2978,Z2978⟩⟩,⟨⟨(R u76 Z605 76),Z4451,(R u76 Z605 76),(R u76 Z605 76)⟩,⟨(R u29 Z1510 29),(R Z5330 u84 84),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 Z2359 109),Z6116,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3328,Z6864,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3652,(R (R Z7404 u16 16) u80 80),(R u65 Z31 65)⟩,⟨Z993,(R Z4782 u8 8),Z993,Z993⟩,⟨Z1826,(R (R Z5518 u60 60) u124 124),Z1826,Z1826⟩,⟨(R u113 Z2558 113),(R (R Z6344 u16 16) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3882,(R Z7500 u64 64),(R u1 Z195 1)⟩,⟨(R u24 Z1206 24),Z5063,(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨Z2083,(R (R (R Z5706 u60 60) u124 124) u127 127),Z2083,Z2083⟩,⟨(R u102 Z2780 102),Z6554,(R u102 Z2780 102),(R u102 Z2780 102)⟩⟩,⟨⟨Z465,Z4231,Z7782,Z465⟩,⟨Z1406,Z5209,Z1406,Z1406⟩,⟨Z2241,Z5986,Z2241,Z2241⟩,⟨Z3019,(R (R Z6782 u16 16) u80 80),Z3019,Z3019⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4508,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1557 29),(R Z5369 u84 84),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u45 (R u39 Z2397 39) 45),Z6156,(R u45 (R u39 Z2397 39) 45),(R u45 (R u39 Z2397 39) 45)⟩,⟨Z3382,(R (R Z7053 u16 16) u80 80),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3732,(R (R (R Z7443 u16 16) u64 64) u80 80),(R u65 Z63 65)⟩,⟨Z1009,(R Z4803 u8 8),Z1009,Z1009⟩,⟨Z1848,Z5545,Z1848,Z1848⟩,⟨(R u113 Z2612 113),Z6380,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u102 Z277 102),(R Z3999 u8 8),(R Z7587 u64 64),(R u102 Z277 102)⟩,⟨(R u93 Z1299 93),Z5095,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2151,(R (R Z5750 u60 60) u124 124),Z2151,Z2151⟩,⟨(R (R Z2838 u103 103) u127 127),Z6596,(R (R Z2838 u103 103) u127 127),(R (R Z2838 u103 103) u127 127)⟩⟩,⟨⟨(R u76 Z500 76),(R Z4258 u84 84),(R Z7813 u104 104),(R u76 Z500 76)⟩,⟨(R u76 Z1445 76),Z5263,(R u76 Z1445 76),(R u76 Z1445 76)⟩,⟨(R u76 Z2283 76),Z6022,(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z6810 u104 104),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z767,Z4583,Z767,Z767⟩,⟨Z1639,(R (R (R Z5409 u60 60) u84 84) u124 124),Z1639,Z1639⟩,⟨(R (R Z2483 u80 80) u104 104),Z6216,(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩,⟨Z3463,Z7138,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3774,(R (R (R Z7460 u16 16) u64 64) u80 80),(R u1 Z100 1)⟩,⟨Z1128,(R (R (R Z4835 u8 8) u60 60) u124 124),Z1128,Z1128⟩,⟨(R u109 (R u102 Z1905 102) 109),(R (R Z5584 u60 60) u124 124),(R u109 (R u102 Z1905 102) 109),(R u109 (R u102 Z1905 102) 109)⟩,⟨(R Z2654 u60 60),Z6424,(R Z2654 u60 60),(R Z2654 u60 60)⟩⟩,⟨⟨Z314,(R Z4044 u8 8),(R Z7706 u104 104),Z314⟩,⟨Z1345,Z5131,Z1345,Z1345⟩,⟨Z2182,(R (R Z5847 u60 60) u124 124),Z2182,Z2182⟩,⟨Z2877,Z6636,Z2877,Z2877⟩⟩,⟨⟨(R u76 Z544 76),(R (R Z4357 u60 60) u124 124),(R Z7851 u64 64),(R u76 Z544 76)⟩,⟨(R u93 Z1494 93),Z5308,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2322 109),(R Z6070 u104 104),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3304,Z6845,Z3304,Z3304⟩⟩,⟨⟨Z883,Z4703,Z883,Z883⟩,⟨Z1712,Z5441,Z1712,Z1712⟩,⟨(R u113 Z2510 113),Z6284,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3545,(R (R Z7199 u16 16) u80 80),Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3618,(R Z7362 u104 104),(R u65 Z19 65)⟩,⟨Z979,(R Z4764 u8 8),Z979,Z979⟩,⟨(R Z1813 u103 103),Z5488,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u49 Z2531 49),(R (R Z6322 u16 16) u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R Z164 u8 8),Z3857,(R (R Z7484 u16 16) u80 80),(R Z164 u8 8)⟩,⟨Z1191,(R Z4887 u8 8),Z1191,Z1191⟩,⟨(R u39 Z1987 39),(R Z5662 u127 127),(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨Z2762,Z6520,Z2762,Z2762⟩⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),Z4184,Z7757,(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨Z1370,(R (R Z5190 u60 60) u124 124),Z1370,Z1370⟩,⟨Z2217,Z5958,Z2217,Z2217⟩,⟨Z2991,Z6726,Z2991,Z2991⟩⟩,⟨⟨(R (R u76 Z612 76) u80 80),(R (R Z4460 u60 60) u124 124),(R (R u76 Z612 76) u80 80),(R (R u76 Z612 76) u80 80)⟩,⟨(R u93 Z1530 93),(R (R (R Z5337 u60 60) u84 84) u124 124),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 (R u102 Z2363 102) 109),Z6130,(R u109 (R u102 Z2363 102) 109),(R u109 (R u102 Z2363 102) 109)⟩,⟨Z3335,Z6871,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3686,(R (R (R Z7410 u16 16) u64 64) u80 80),(R u1 Z36 1)⟩,⟨Z997,(R (R Z4786 u8 8) u84 84),Z997,Z997⟩,⟨Z1830,Z5526,Z1830,Z1830⟩,⟨(R u49 Z2578 49),Z6350,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3886,Z7528,(R u65 Z221 65)⟩,⟨(R u24 Z1214 24),Z5071,(R u24 Z1214 24),(R u24 Z1214 24)⟩,⟨(R u109 Z2110 109),Z5734,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2796,(R Z6566 u64 64),Z2796,Z2796⟩⟩,⟨⟨Z478,Z4239,Z7792,Z478⟩,⟨Z1410,(R (R Z5219 u60 60) u124 124),Z1410,Z1410⟩,⟨Z2247,Z5994,Z2247,Z2247⟩,⟨(R (R Z3046 u124 124) u127 127),(R (R Z6786 u16 16) u80 80),(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨(R Z695 u16 16),Z4527,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u29 Z1567 29),(R Z5378 u84 84),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2421 109),(R (R Z6176 u16 16) u80 80),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3417,(R (R Z7073 u16 16) u80 80),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3738,(R (R Z7447 u16 16) u80 80),(R u65 Z67 65)⟩,⟨(R u93 Z1076 93),(R (R Z4812 u8 8) u127 127),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1858,Z5566,Z1858,Z1858⟩,⟨(R u113 Z2616 113),Z6388,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z284,(R Z4011 u8 8),Z7620,Z284⟩,⟨Z1321,Z5103,Z1321,Z1321⟩,⟨Z2158,Z5770,Z2158,Z2158⟩,⟨Z2843,(R Z6606 u104 104),Z2843,Z2843⟩⟩,⟨⟨Z512,(R Z4263 u84 84),Z7819,Z512⟩,⟨(R u29 Z1475 29),Z5270,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u45 Z2298 45),Z6034,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R Z3182 u64 64),Z6815,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R Z773 u80 80),Z4655,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R Z1655 u80 80),(R (R (R Z5415 u60 60) u84 84) u124 124),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R (R Z2487 u80 80) u104 104),Z6228,(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩,⟨Z3489,(R (R Z7151 u64 64) u104 104),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3795,(R (R (R Z7464 u16 16) u80 80) u104 104),(R u1 Z104 1)⟩,⟨(R Z1142 u88 88),(R Z4842 u8 8),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u102 Z1957 102),(R (R Z5605 u60 60) u124 124),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R Z2677 u84 84),Z6434,(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨Z329,Z4122,(R Z7733 u104 104),Z329⟩,⟨Z1349,Z5141,Z1349,Z1349⟩,⟨Z2186,(R Z5852 u127 127),Z2186,Z2186⟩,⟨(R (R Z2892 u88 88) u104 104),Z6648,(R (R Z2892 u88 88) u104 104),(R (R Z2892 u88 88) u104 104)⟩⟩,⟨⟨(R u76 Z548 76),Z4364,(R u76 Z548 76),(R u76 Z548 76)⟩,⟨(R u93 Z1498 93),(R Z5313 u84 84),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2326 109),Z6078,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R (R Z3311 u124 124) u127 127),Z6849,(R (R Z3311 u124 124) u127 127),(R (R Z3311 u124 124) u127 127)⟩⟩,⟨⟨Z905,(R Z4718 u127 127),Z905,Z905⟩,⟨Z1736,Z5448,Z1736,Z1736⟩,⟨(R u113 Z2514 113),(R (R Z6296 u16 16) u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3555,Z7254,Z3555,Z3555⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3633,Z7383,(R u65 Z23 65)⟩,⟨(R Z983 u84 84),(R (R Z4768 u8 8) u84 84),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1818,Z5495,Z1818,Z1818⟩,⟨(R u113 Z2550 113),(R (R Z6328 u16 16) u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u76 Z172 76),Z3873,(R (R (R Z7488 u16 16) u64 64) u80 80),(R u76 Z172 76)⟩,⟨(R Z1196 u88 88),(R (R (R Z4895 u8 8) u60 60) u124 124),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u39 Z1998 39),(R (R Z5690 u60 60) u124 124),(R u39 Z1998 39),(R u39 Z1998 39)⟩,⟨(R u102 Z2770 102),Z6536,(R u102 Z2770 102),(R u102 Z2770 102)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4190 u84 84),(R Z7770 u104 104),(R u1 Z414 1)⟩,⟨Z1383,(R Z5194 u84 84),Z1383,Z1383⟩,⟨Z2230,Z5966,Z2230,Z2230⟩,⟨(R Z2995 u124 124),Z6744,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R (R u76 Z616 76) u80 80),Z4469,(R (R u76 Z616 76) u80 80),(R (R u76 Z616 76) u80 80)⟩,⟨(R u93 Z1534 93),(R (R (R Z5349 u60 60) u84 84) u124 124),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u45 Z2383 45),(R Z6138 u104 104),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3351,Z6875,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3716,(R (R Z7417 u16 16) u80 80),(R u1 Z40 1)⟩,⟨(R u24 Z1001 24),(R (R Z4794 u8 8) u84 84),(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨Z1834,(R Z5531 u127 127),Z1834,Z1834⟩,⟨(R u49 Z2588 49),Z6362,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z244,(R Z3982 u8 8),Z7549,Z244⟩,⟨Z1254,(R Z5077 u84 84),Z1254,Z1254⟩,⟨(R u109 Z2122 109),Z5739,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u39 Z2804 39),Z6576,(R u39 Z2804 39),(R u39 Z2804 39)⟩⟩,⟨⟨(R u76 Z488 76),(R (R Z4244 u60 60) u124 124),(R Z7799 u104 104),(R u76 Z488 76)⟩,⟨Z1414,(R Z5234 u127 127),Z1414,Z1414⟩,⟨Z2269,Z6004,Z2269,Z2269⟩,⟨(R (R Z3050 u124 124) u127 127),Z6793,(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨(R Z720 u80 80),(R (R Z4543 u60 60) u124 124),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u93 Z1581 93),(R Z5399 u84 84),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R Z2457 u16 16),Z6184,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3430,(R (R Z7078 u16 16) u80 80),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3758,(R (R (R Z7452 u16 16) u64 64) u80 80),(R u65 Z71 65)⟩,⟨Z1095,(R Z4820 u8 8),Z1095,Z1095⟩,⟨(R Z1865 u104 104),(R (R Z5574 u60 60) u124 124),(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨Z2640,(R Z6398 u64 64),Z2640,Z2640⟩⟩,⟨⟨(R u102 Z288 102),(R Z4034 u8 8),Z7688,(R u102 Z288 102)⟩,⟨Z1328,Z5110,Z1328,Z1328⟩,⟨Z2164,(R (R Z5780 u60 60) u124 124),Z2164,Z2164⟩,⟨(R u24 Z2850 24),(R Z6615 u104 104),(R u24 Z2850 24),(R u24 Z2850 24)⟩⟩,⟨⟨Z532,(R Z4300 u84 84),(R Z7832 u64 64),Z532⟩,⟨(R u93 Z1486 93),(R Z5276 u127 127),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2314 109),Z6046,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3206,(R Z6831 u104 104),Z3206,Z3206⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4667,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5421,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2496 49),Z6240,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3496,Z7170,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3806,(R (R Z7468 u16 16) u80 80),(R u65 Z117 65)⟩,⟨Z1146,(R Z4847 u8 8),Z1146,Z1146⟩,⟨(R u102 Z1970 102),(R (R Z5614 u60 60) u124 124),(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R u49 Z2682 49),Z6442,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z340,Z4148,Z7738,Z340⟩,⟨Z1355,Z5172,Z1355,Z1355⟩,⟨Z2191,(R (R Z5860 u60 60) u124 124),Z2191,Z2191⟩,⟨(R u113 Z2933 113),Z6660,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z555,Z4399,Z555,Z555⟩,⟨(R u29 Z1502 29),(R Z5320 u84 84),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2332 45),Z6090,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R (R Z3315 u124 124) u127 127),(R Z6855 u64 64),(R (R Z3315 u124 124) u127 127),(R (R Z3315 u124 124) u127 127)⟩⟩,⟨⟨Z927,(R (R (R Z4726 u60 60) u124 124) u127 127),Z927,Z927⟩,⟨(R u102 Z1755 102),Z5457,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u113 Z2518 113),(R (R Z6308 u16 16) u80 80),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3569,Z7280,Z3569,Z3569⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3641,(R (R Z7400 u16 16) u80 80),(R u65 Z27 65)⟩,⟨Z988,(R Z4777 u8 8),Z988,Z988⟩,⟨Z1822,(R Z5502 u127 127),Z1822,Z1822⟩,⟨(R u113 Z2554 113),(R (R Z6336 u16 16) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u76 Z182 76),Z3878,Z7495,(R u76 Z182 76)⟩,⟨Z1200,(R (R (R (R Z4902 u8 8) u60 60) u124 124) u127 127),Z1200,Z1200⟩,⟨(R u39 Z2035 39),(R (R Z5699 u60 60) u124 124),(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨(R u102 Z2774 102),Z6544,(R u102 Z2774 102),(R u102 Z2774 102)⟩⟩,⟨⟨(R u65 Z440 65),Z4211,(R Z7774 u104 104),(R u65 Z440 65)⟩,⟨Z1393,(R Z5203 u84 84),Z1393,Z1393⟩,⟨Z2237,Z5974,Z2237,Z2237⟩,⟨Z2999,Z6773,Z2999,Z2999⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R (R Z4502 u60 60) u124 124),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨Z1553,(R Z5358 u84 84),Z1553,Z1553⟩,⟨(R u45 (R u39 Z2393 39) 45),Z6146,(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,⟨Z3361,(R (R Z6944 u16 16) u80 80),Z3361,Z3361⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3722,(R (R (R Z7436 u16 16) u80 80) u104 104),(R u1 Z44 1)⟩,⟨Z1005,(R (R (R Z4798 u8 8) u84 84) u127 127),Z1005,Z1005⟩,⟨Z1838,Z5538,Z1838,Z1838⟩,⟨(R u113 Z2602 113),Z6374,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),(R (R Z3988 u8 8) u84 84),Z7564,(R (R Z269 u8 8) u38 38)⟩,⟨(R u93 Z1286 93),(R (R (R Z5085 u60 60) u84 84) u124 124),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2138,Z5743,Z2138,Z2138⟩,⟨(R (R Z2834 u103 103) u127 127),Z6586,(R (R Z2834 u103 103) u127 127),(R (R Z2834 u103 103) u127 127)⟩⟩,⟨⟨(R u76 Z496 76),(R Z4250 u127 127),(R Z7806 u104 104),(R u76 Z496 76)⟩,⟨(R (R Z1437 u12 12) u60 60),(R Z5246 u127 127),(R (R Z1437 u12 12) u60 60),(R (R Z1437 u12 12) u60 60)⟩,⟨(R u76 Z2275 76),Z6014,(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6801,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R Z746 u16 16),Z4576,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u93 Z1593 93),(R Z5404 u84 84),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R (R Z2461 u16 16) u64 64),(R Z6202 u104 104),(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,⟨Z3456,Z7091,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3764,(R (R Z7456 u16 16) u80 80),(R u1 Z90 1)⟩,⟨(R u24 Z1107 24),(R (R Z4825 u8 8) u127 127),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R Z1870 u104 104),(R Z5580 u127 127),(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨(R Z2650 u60 60),Z6414,(R Z2650 u60 60),(R Z2650 u60 60)⟩⟩,⟨⟨(R u102 Z292 102),(R (R (R Z4039 u8 8) u60 60) u124 124),(R Z7696 u64 64),(R u102 Z292 102)⟩,⟨Z1335,(R Z5114 u127 127),Z1335,Z1335⟩,⟨Z2176,(R (R (R Z5787 u60 60) u124 124) u127 127),Z2176,Z2176⟩,⟨(R u24 Z2859 24),(R Z6622 u104 104),(R u24 Z2859 24),(R u24 Z2859 24)⟩⟩,⟨⟨(R u76 Z539 76),(R Z4306 u84 84),(R Z7841 u64 64),(R u76 Z539 76)⟩,⟨(R u93 Z1490 93),(R Z5302 u127 127),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2318 109),Z6060,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R Z3232 u64 64),(R Z6840 u104 104),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4684 u60 60) u124 124),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5428 u60 60) u124 124),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2506 113),(R Z6262 u104 104),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3503,(R (R Z7193 u16 16) u80 80),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3823,(R (R Z7472 u16 16) u80 80),(R u65 Z127 65)⟩,⟨(R u24 Z1152 24),(R (R Z4858 u8 8) u127 127),(R u24 Z1152 24),(R u24 Z1152 24)⟩,⟨(R (R u102 Z1974 102) u104 104),(R (R Z5640 u60 60) u124 124),(R (R u102 Z1974 102) u104 104),(R (R u102 Z1974 102) u104 104)⟩,⟨Z2731,Z6498,Z2731,Z2731⟩⟩,⟨⟨(R Z349 u103 103),Z4164,(R Z7743 u104 104),(R Z349 u103 103)⟩,⟨Z1359,Z5179,Z1359,Z1359⟩,⟨Z2199,(R (R Z5866 u60 60) u124 124),Z2199,Z2199⟩,⟨Z2963,Z6680,Z2963,Z2963⟩⟩,⟨⟨(R u76 Z595 76),(R (R Z4411 u60 60) u124 124),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R u29 Z1506 29),(R (R (R Z5324 u60 60) u84 84) u124 124),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2339 45),Z6108,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3320,(R Z6860 u104 104),Z3320,Z3320⟩⟩,⟨⟨(R Z933 u84 84),(R Z4731 u127 127),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1765,(R (R Z5461 u60 60) u124 124),Z1765,Z1765⟩,⟨(R u49 Z2523 49),(R (R Z6312 u16 16) u80 80),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3585,(R (R (R Z7299 u16 16) u80 80) u104 104),Z3585,Z3585⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35923 ok35923)
