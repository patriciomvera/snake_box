import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1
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
private def s22696 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1008900885470511148) (lf 57349) (lf 57349)) (node (lf 131403384938639) (lf 8265060189303468556360) (lf 131403384938639) (lf 131403384938639)) (node (lf 14295916691) (lf 1062950674377408544) (lf 14295916691) (lf 14295916691)) (lf 17248985273)) (node (node (lf 13624500363) (lf 7822320290746845429784) (lf 13624500363) (lf 13624500363)) (node (lf 1515577) (lf 96768030367780) (lf 1515577) (lf 1515577)) (node (lf 1728715) (lf 9003074047650059616292) (lf 1728715) (lf 1728715)) (lf 3375389)) (node (node (lf 7822230220957683957892) (lf 109962706092076) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12953575607) (lf 7674584201973245181964) (lf 12953575607) (lf 12953575607)) (node (lf 7047258149) (lf 1153051259327840312) (lf 7047258149) (lf 7047258149)) (lf 3539277)) (node (node (lf 88255274378863047984037892) (lf 963880277192015912) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 13490512069) (lf 9002758786880050085908) (lf 13490512069) (lf 13490512069)) (lf 140203773485231) (lf 810731500307120152))) (node (node (node (lf 1597587) (lf 954875284275494988) (lf 1597587) (lf 1597587)) (node (lf 12148170899) (lf 891797947766325260) (lf 12148170899) (lf 12148170899)) (node (lf 1098999269653364932) (lf 1108013059601661984) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 140753864720572)) (node (node (lf 7527046286980775231620) (lf 116558702215196) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 12416639129) (lf 891803996086911014) (lf 12416639129) (lf 12416639129)) (node (lf 1810645) (lf 8781541983078813581350) (lf 1810645) (lf 1810645)) (lf 3326247)) (node (node (lf 7896026202252887867526) (lf 105565196386356) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 869299194305118384) (lf 6051207674188580175886) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 7047274567) (lf 8560226107782356140102) (lf 7047274567) (lf 7047274567)) (lf 3539291)) (node (node (lf 127005875364007) (lf 7896161321232462676012) (lf 127005875364007) (lf 127005875364007)) (node (lf 59928551710733) (lf 8560181044298291658772) (lf 59928551710733) (lf 59928551710733)) (lf 16577896691) (lf 864776894858919964))) (node (node (node (lf 13221666949) (lf 94568200896536) (lf 13221666949) (lf 13221666949)) (node (lf 134702591025317) (lf 85222083526676) (lf 134702591025317) (lf 134702591025317)) (node (lf 999917328870719638) (lf 1044931881579905060) (lf 999917328870719638) (lf 999917328870719638)) (lf 17249067201)) (node (node (lf 1204243) (lf 7896017197248293535772) (lf 1204243) (lf 1204243)) (node (lf 1548467) (lf 17181311131) (lf 1548467) (lf 1548467)) (node (lf 1843297) (lf 936857585956028486) (lf 1843297) (lf 1843297)) (lf 3359031)) (node (node (lf 12416393365) (lf 116561118134336) (lf 12416393365) (lf 12416393365)) (node (lf 97926090784102505085681668) (lf 6789149494732342476814) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 16577781927) (lf 3285391)) (node (node (lf 11745452171) (lf 9371954891426951331886) (lf 11745452171) (lf 11745452171)) (node (lf 8707800064226900869260) (lf 9076536757075279380502) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 16443547861) (lf 12885426211))) (node (node (node (lf 11208417415) (lf 6420241640352802766872) (lf 11208417415) (lf 11208417415)) (node (lf 93696104730989123407855654) (lf 1071941933532561430) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1549285556453179416) (lf 8781532974780047196196) (lf 1549285556453179416) (lf 1549285556453179416)) (lf 3350935)) (node (node (lf 86321931657363) (lf 9371909845535072895004) (lf 86321931657363) (lf 86321931657363)) (node (lf 12953559221) (lf 1044949473161969744) (lf 12953559221) (lf 12953559221)) (node (lf 1925349) (lf 7674728341350577111096) (lf 1925349) (lf 1925349)) (lf 3195205)) (node (node (lf 8117414155484147122316) (lf 123159664394326) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 963880284776317062) (lf 1071938082556870676) (lf 963880284776317062) (lf 963880284776317062)) (lf 7315693645) (lf 3416479)) (node (node (lf 130304007577741) (lf 7896107283534492270646) (lf 130304007577741) (lf 130304007577741)) (node (lf 663625) (lf 140748494503968) (lf 663625) (lf 663625)) (lf 17114783959) (lf 15033720928)))) (node (node (node (node (lf 155659) (lf 864790095440904244) (lf 155659) (lf 155659)) (node (lf 8781505959783715651726) (lf 8265105225299742343240) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 5704933445) (lf 936856480001851424) (lf 5704933445) (lf 5704933445)) (lf 1153056760913526968)) (node (node (lf 42334217805837) (lf 7896161310237346398232) (lf 42334217805837) (lf 42334217805837)) (node (lf 35737953558569) (lf 936838887815544859) (lf 35737953558569) (lf 35737953558569)) (node (lf 1810525) (lf 9076870031144286797860) (lf 1810525) (lf 1810525)) (lf 3490077)) (node (node (lf 10256777027746147745798) (lf 123156845821996) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 17114325175) (lf 828759097855115276) (lf 17114325175) (lf 17114325175)) (node (lf 15906709733) (lf 1153055657374416952) (lf 15906709733) (lf 15906709733)) (lf 3391829)) (node (node (lf 125905692565637) (lf 1144037459110920232) (lf 125905692565637) (lf 125905692565637)) (node (lf 128107132035269) (lf 1044931880506163220) (lf 128107132035269) (lf 128107132035269)) (lf 131407344877742) (lf 864774695835664408))) (node (node (node (lf 4630618117) (lf 1144031961552699459) (lf 4630618117) (lf 4630618117)) (node (lf 8929043885775664726162) (lf 698140415144149006) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 9003002017000365523092) (lf 1108016358136594464) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 14093884496544902529118)) (node (node (lf 1215997189164187654) (lf 900805692213231644) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 12953526425) (lf 1071947981182058534) (lf 12953526425) (lf 12953526425)) (node (lf 1810589) (lf 891813893100847160) (lf 1810589) (lf 1810589)) (lf 3440941)) (node (node (lf 18143619768341) (lf 117659824472116) (lf 18143619768341) (lf 18143619768341)) (node (lf 1153027620231119024) (lf 936826793187606542) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 7449927719) (lf 9076861042636729712710) (lf 7449927719) (lf 7449927719)) (lf 3473761)) (node (node (lf 1035927981061849222) (lf 7896026214343152943150) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 59928551661581) (lf 9076870022348193775636) (lf 59928551661581) (lf 59928551661581)) (lf 2007157) (lf 1008895937198424092))) (node (node (node (lf 2617368583) (lf 105563317338136) (lf 2617368583) (lf 2617368583)) (node (lf 9002857885867424759972) (lf 882790749048438804) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 9076798001593970114710) (lf 1107982276363206692) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 2105569)) (node (node (lf 12013707411) (lf 7822284264148849655836) (lf 12013707411) (lf 12013707411)) (node (lf 1564843) (lf 1044936279022436408) (lf 1564843) (lf 1564843)) (node (lf 141302345490641) (lf 1098987172541661254) (lf 141302345490641) (lf 141302345490641)) (lf 3359035)) (node (node (lf 1269907) (lf 112163608428616) (lf 1269907) (lf 1269907)) (node (lf 117111747289221) (lf 140749300678670) (lf 117111747289221) (lf 117111747289221)) (lf 13282128667113555558440) (lf 3482023)) (node (node (lf 59926403964941) (lf 7822284277342989189172) (lf 59926403964941) (lf 59926403964941)) (node (lf 7449747527) (lf 1107982275423682582) (lf 7449747527) (lf 7449747527)) (lf 16443416757) (lf 13423108168))) (node (node (node (lf 1646727) (lf 7527055291976643887128) (lf 1646727) (lf 1646727)) (node (lf 101717107859607) (lf 11812429856) (lf 101717107859607) (lf 101717107859607)) (node (lf 761931) (lf 8707755005684329529380) (lf 761931) (lf 761931)) (lf 3195149)) (node (node (lf 86321931657349) (lf 12080021544) (lf 86321931657349) (lf 86321931657349)) (node (lf 12685058221) (lf 1071984265065775208) (lf 12685058221) (lf 12685058221)) (node (lf 1990887) (lf 1153029269094957112) (lf 1990887) (lf 1990887)) (lf 3342661)) (node (node (lf 53330676293657) (lf 810742494416699432) (lf 53330676293657) (lf 53330676293657)) (node (lf 1646665) (lf 792723704303091732) (lf 1646665) (lf 1646665)) (lf 15906726093) (lf 3473791)) (node (node (lf 8707655931444491223180) (lf 7527172407557188288576) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 6510223437) (lf 1107976775717404704) (lf 6510223437) (lf 6510223437)) (lf 16577650871) (lf 17046683715)))) (node (node (node (node (lf 1335429) (lf 1144014371850010678) (lf 1335429) (lf 1335429)) (node (lf 11879702701) (lf 9371909871923351961676) (lf 11879702701) (lf 11879702701)) (node (lf 7852433429) (lf 140750642249760) (lf 7852433429) (lf 7852433429)) (lf 140753864818872)) (node (node (lf 11610988683) (lf 10469310492) (lf 11610988683) (lf 11610988683)) (node (lf 35737953542169) (lf 1062939682415673380) (lf 35737953542169) (lf 35737953542169)) (node (lf 6241820749) (lf 1044931881714122790) (lf 6241820749) (lf 6241820749)) (lf 3277089)) (node (node (lf 118207768879251) (lf 105564793733166) (lf 118207768879251) (lf 118207768879251)) (node (lf 1441187619047702584) (lf 8707745985290935238668) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 16443613413) (lf 8560226106682844512324) (lf 16443613413) (lf 16443613413)) (lf 3227993)) (node (node (lf 1026919682161262724) (lf 7896017206044386557996) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1044949476249747652) (lf 7305739396888977145876) (lf 1044949476249747652) (lf 1044949476249747652)) (lf 7449976913) (lf 954870333587488792))) (node (node (node (lf 1155205) (lf 6420169582758764707864) (lf 1155205) (lf 1155205)) (node (lf 64325255864341) (lf 828747553117241358) (lf 64325255864341) (lf 64325255864341)) (node (lf 7986667591) (lf 792724804888477732) (lf 7986667591) (lf 7986667591)) (lf 115457101795695841518534718)) (node (node (lf 1171597) (lf 7895981168451274506268) (lf 1171597) (lf 1171597)) (node (lf 516147) (lf 107763951951940) (lf 516147) (lf 516147)) (node (lf 8523620447) (lf 1107986675215024184) (lf 8523620447) (lf 8523620447)) (lf 3359023)) (node (node (lf 2214797335) (lf 109963377180726) (lf 2214797335) (lf 2214797335)) (node (lf 614467) (lf 6789140487533087719438) (lf 614467) (lf 614467)) (node (lf 16040927463) (lf 9076861048134287851600) (lf 16040927463) (lf 16040927463)) (lf 3195235)) (node (node (lf 57728185999399) (lf 9371810776238875213870) (lf 57728185999399) (lf 57728185999399)) (node (lf 100344827939109294114947084) (lf 891795194289324054) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 1675403389523623988) (lf 1597480))) (node (node (node (lf 4765048839) (lf 117657945423896) (lf 4765048839) (lf 4765048839)) (node (lf 9002857885867424645268) (lf 85222217744406) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 6510272585) (lf 7674674287159932289060) (lf 6510272585) (lf 6510272585)) (lf 3162371)) (node (node (lf 1220629) (lf 8265042150715703230492) (lf 1220629) (lf 1220629)) (node (lf 1400987) (lf 1044942876092203076) (lf 1400987) (lf 1400987)) (node (lf 1153045214564942032) (lf 1099005864239333480) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3350935)) (node (node (lf 85837127663781805736280084) (lf 139651399532616) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 8412670170696942895236) (lf 9076626824669780443150) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 16040960235) (lf 3162487)) (node (node (lf 11068532865973856059404) (lf 7896107282434980642868) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 7449665551) (lf 8707908120375079010326) (lf 7449665551) (lf 7449665551)) (lf 69826975031351) (lf 13690830915))) (node (node (node (lf 13490135173) (lf 7379508360984463310872) (lf 13490135173) (lf 13490135173)) (node (lf 135802505322647) (lf 114359611818016) (lf 135802505322647) (lf 135802505322647)) (node (lf 104576584825608356753915930) (lf 1153030367264423972) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3244303)) (node (node (lf 117108257235077) (lf 14227767336) (lf 117108257235077) (lf 117108257235077)) (node (lf 1548461) (lf 6051171644292049518604) (lf 1548461) (lf 1548461)) (node (lf 1925315) (lf 9076689898154307928120) (lf 1925315) (lf 1925315)) (lf 3260743)) (node (node (lf 319523) (lf 900818886352863272) (lf 319523) (lf 319523)) (node (lf 5436416071) (lf 8560027921910960783380) (lf 5436416071) (lf 5436416071)) (lf 15906480301) (lf 878287699444989976)) (node (node (lf 1433647) (lf 7822338327135587500096) (lf 1433647) (lf 1433647)) (node (lf 15101206733) (lf 108863462883360) (lf 15101206733) (lf 15101206733)) (lf 9372058511608756486326) (lf 109962102112296)))) (node (node (node (node (lf 1597575) (lf 1144019866924638272) (lf 1597575) (lf 1597575)) (node (lf 1466419) (lf 738675560435449868) (lf 1466419) (lf 1466419)) (node (lf 117112149942421) (lf 1044949469739221024) (lf 117112149942421) (lf 117112149942421)) (lf 17248919741)) (node (node (lf 11611119757) (lf 100066027552796) (lf 11611119757) (lf 11611119757)) (node (lf 101717107974297) (lf 96768164585510) (lf 101717107974297) (lf 101717107974297)) (node (lf 15101305037) (lf 7674674288259443916838) (lf 15101305037) (lf 15101305037)) (lf 3162407)) (node (node (lf 118209782145171) (lf 117659421818926) (lf 118209782145171) (lf 118209782145171)) (node (lf 1441187618913452064) (lf 6051198666989325418510) (lf 1441187618913452064) (lf 1441187618913452064)) (node (lf 16443547813) (lf 9076861041537218084932) (lf 16443547813) (lf 16443547813)) (lf 3359067)) (node (node (lf 88859811084653856798556166) (lf 7822284272944942678060) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1053954476615417994) (lf 9076626827968315326484) (lf 1053954476615417994) (lf 1053954476615417994)) (lf 202317522370640) (lf 10469531676))) (node (node (node (lf 10000375941) (lf 7895909108658213191704) (lf 10000375941) (lf 10000375941)) (node (lf 93091568025198314593337364) (lf 1062934733740933134) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 65426780905495) (lf 828759099465728036) (lf 65426780905495) (lf 65426780905495)) (lf 1153061708313116862)) (node (node (lf 1712269) (lf 7822203199355556839452) (lf 1712269) (lf 1712269)) (node (lf 417835) (lf 129754184507500) (lf 417835) (lf 417835)) (node (lf 15101321431) (lf 1044942877501489220) (lf 15101321431) (lf 15101321431)) (lf 3391797)) (node (node (lf 3825475609) (lf 123157516910646) (lf 3825475609) (lf 3825475609)) (node (lf 1663171) (lf 8560027918612425900046) (lf 1663171) (lf 1663171)) (node (lf 16577847527) (lf 9076870070726705397868) (lf 16577847527) (lf 16577847527)) (lf 3260777)) (node (node (lf 3154485291) (lf 9371864819434403758126) (lf 3154485291) (lf 3154485291)) (node (lf 130306960629957) (lf 792723704437309462) (lf 130306960629957) (lf 130306960629957)) (lf 16443662517) (lf 13087653934))) (node (node (node (lf 1630343) (lf 819738698689347608) (lf 1630343) (lf 1630343)) (node (lf 65424767508503) (lf 882790749182656534) (lf 65424767508503) (lf 65424767508503)) (node (lf 6510256153) (lf 7305793448880598712356) (lf 6510256153) (lf 6510256153)) (lf 3260675)) (node (node (lf 46732801155093) (lf 8265060165114212745244) (lf 46732801155093) (lf 46732801155093)) (node (lf 4362575901) (lf 1062958374113345606) (lf 4362575901) (lf 4362575901)) (node (lf 942183) (lf 1099009162774216814) (lf 942183) (lf 942183)) (lf 3506497)) (node (node (lf 846763051944411276) (lf 139651667968076) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 98531217821732469624815622) (lf 6051207677487115059220) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 1071986469458493610) (lf 3342711)) (node (node (lf 130303739125901) (lf 8265096207105371308084) (lf 130303739125901) (lf 130303739125901)) (node (lf 1712209) (lf 891802890870751264) (lf 1712209) (lf 1712209)) (lf 17114783987) (lf 14228676692))) (node (node (node (lf 1006739467) (lf 8264961083723387158552) (lf 1006739467) (lf 1006739467)) (node (lf 9076653869361651925142) (lf 135250333057056) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1810587) (lf 9002947946860493013028) (lf 1810587) (lf 1810587)) (lf 3326229)) (node (node (lf 6641530511650192507012) (lf 95669054717996) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 8523358271) (lf 1107962482066194444) (lf 8523358271) (lf 8523358271)) (node (lf 1876069) (lf 8707908139066776682552) (lf 1876069) (lf 1876069)) (lf 3391821)) (node (node (lf 1466531) (lf 900825483422728232) (lf 1466531) (lf 1466531)) (node (lf 57729796874309) (lf 9076536755975767752724) (lf 57729796874309) (lf 57729796874309)) (lf 1040495) (lf 89620398538776)) (node (node (lf 97318524510375) (lf 8265105220901695832128) (lf 97318524510375) (lf 97318524510375)) (node (lf 5839167571) (lf 135251742343200) (lf 5839167571) (lf 5839167571)) (lf 17249001705) (lf 918828892922937388))))) (node (node (node (node (node (lf 155653) (lf 1008913530458210348) (lf 155653) (lf 155653)) (node (lf 7010555477762724118670) (lf 9371864833728054919240) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 16309215443) (lf 1071957873766367264) (lf 16309215443) (lf 16309215443)) (lf 16443580601)) (node (node (lf 7453250302387237781643) (lf 7896107267041817853976) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 35737953558581) (lf 828752501791981604) (lf 35737953558581) (lf 35737953558581)) (node (lf 1728667) (lf 9076861023945032040484) (lf 1728667) (lf 1728667)) (lf 3391773)) (node (node (lf 7822230220957885309060) (lf 112161729380396) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 12953575599) (lf 8560027917512914272268) (lf 12953575599) (lf 12953575599)) (node (lf 7852564549) (lf 9003083065844430651448) (lf 7852564549) (lf 7852564549)) (lf 3359055)) (node (node (lf 88255274414891845003001860) (lf 1008916274136809512) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 128107132035271) (lf 9076545763175022510100) (lf 128107132035271) (lf 128107132035271)) (lf 140203773452463) (lf 819744752580083736))) (node (node (node (lf 7158066364012550996100) (lf 1008918477656555596) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 16308936883) (lf 936833944040112140) (lf 16308936883) (lf 16308936883)) (node (lf 990909030104334484) (lf 140753058463776) (lf 990909030104334484) (lf 990909030104334484)) (lf 140753327849660)) (node (node (lf 1171471) (lf 117658213859356) (lf 1171471) (lf 1171471)) (node (lf 106115288703129) (lf 936839992360697894) (lf 106115288703129) (lf 106115288703129)) (node (lf 14832803997) (lf 9076861025044543668262) (lf 14832803997) (lf 14832803997)) (lf 3457321)) (node (node (lf 963870386017198214) (lf 109963242962996) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 9445602264933595545776) (lf 6789077437138304417806) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 7047274535) (lf 8781587036667273412678) (lf 7047274535) (lf 7047274535)) (lf 3318163)) (node (node (lf 819750800901554310) (lf 8265096202707324796972) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 59928820162629) (lf 8707908119275567382548) (lf 59928820162629) (lf 59928820162629)) (lf 16443662515) (lf 918841536836894748))) (node (node (node (lf 13221798021) (lf 95667712540696) (lf 13221798021) (lf 13221798021)) (node (lf 134702591025301) (lf 738675560972320788) (lf 134702591025301) (lf 134702591025301)) (node (lf 1108007568553951382) (lf 1062946280089419812) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 17249067233)) (node (node (lf 1543675923) (lf 8264952078723155656732) (lf 1543675923) (lf 1543675923)) (node (lf 1548459) (lf 882806692436803640) (lf 1548459) (lf 1548459)) (node (lf 6510338081) (lf 1044943977013116998) (lf 6510338081) (lf 6510338081)) (lf 3178809)) (node (node (lf 101165338640532) (lf 117660629778496) (lf 101165338640532) (lf 101165338640532)) (node (lf 97926681079912863791333380) (lf 7305658328797149446158) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 15503777959) (lf 3375473)) (node (node (lf 15772016811) (lf 8264961099116549947444) (lf 15772016811) (lf 15772016811)) (node (lf 8707854109071898132620) (lf 792724803948953622) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 16443547829) (lf 12886237248))) (node (node (node (lf 13355901063) (lf 6641602569237720039448) (lf 13355901063) (lf 13355901063)) (node (lf 135802102669491) (lf 140747891458070) (lf 135802102669491) (lf 135802102669491)) (node (lf 1549291054145536024) (lf 1153029267752779812) (lf 1549291054145536024) (lf 1549291054145536024)) (lf 3482023)) (node (node (lf 99516071190675) (lf 9371954881531346681884) (lf 99516071190675) (lf 99516071190675)) (node (lf 12953559213) (lf 1062963871671484496) (lf 12953559213) (lf 12953559213)) (node (lf 1876163) (lf 8560172056890246201400) (lf 1876163) (lf 1876163)) (lf 3227973)) (node (node (lf 35736342732825) (lf 139652339056726) (lf 35736342732825) (lf 35736342732825)) (node (lf 1035937878814244998) (lf 1107966880112705556) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 7315693613) (lf 3359103)) (node (node (lf 130303739076749) (lf 8265060179407863906358) (lf 130303739076749) (lf 130303739076749)) (node (lf 794705) (lf 96768163627040) (lf 794705) (lf 794705)) (lf 17114783927) (lf 15033172035)))) (node (node (node (node (lf 77978150488493595035746308) (lf 954862082686738484) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8781505959783715618958) (lf 9371954905720602493000) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 7852433491) (lf 1044942872669356064) (lf 7852433491) (lf 7852433491)) (lf 140753999134904)) (node (node (lf 9887797112474035109892) (lf 8265096191712208519192) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 35737953558553) (lf 936838892849070116) (lf 35737953558553) (lf 35737953558553)) (node (lf 6510321749) (lf 1153052357497307172) (lf 6510321749) (lf 6510321749)) (lf 3522845)) (node (node (lf 84023517546404981246148614) (lf 139649520484396) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 17114325167) (lf 891809492638416908) (lf 17114325167) (lf 17114325167)) (node (lf 16443580645) (lf 7674737355146901635140) (lf 16443580645) (lf 16443580645)) (lf 3424597)) (node (node (lf 810742502000967812) (lf 8264925065921484406828) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 14027399365) (lf 1071953478270435348) (lf 14027399365) (lf 14027399365)) (lf 139654017663150) (lf 900827138058944536))) (node (node (node (lf 2483200005) (lf 85772107743256) (lf 2483200005) (lf 2483200005)) (node (lf 1482805) (lf 738675560569667598) (lf 1482805) (lf 1482805)) (node (lf 1098999269653250196) (lf 140753461166112) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 14093884496544902529086)) (node (node (lf 11745222795) (lf 954848888546983964) (lf 11745222795) (lf 11745222795)) (node (lf 864792845495992472) (lf 1098969578946330662) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 1826911) (lf 1044936280431722552) (lf 1826911) (lf 1826911)) (lf 3457325)) (node (node (lf 31337759301653) (lf 123157382692916) (lf 31337759301653) (lf 31337759301653)) (node (lf 1153027620096901296) (lf 1107963581577822222) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 7986798663) (lf 1153052359779008582) (lf 7986798663) (lf 7986798663)) (lf 3490145)) (node (node (lf 8486322024707295297670) (lf 8264961095818015064110) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 100344827939109294114947140) (lf 9076897043945958047764) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 1675403390463279188) (lf 1144021518205829148))) (node (node (node (lf 4764852231) (lf 109961363914776) (lf 4764852231) (lf 4764852231)) (node (lf 9002857885867424759956) (lf 891797948303196180) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 6510272597) (lf 140749300858916) (lf 6510272597) (lf 6510272597)) (lf 2105537)) (node (node (lf 12013723795) (lf 7896071240443822080028) (lf 12013723795) (lf 12013723795)) (node (lf 1564827) (lf 1071957876786708536) (lf 1564827) (lf 1564827)) (node (lf 141302345474257) (lf 1107994371796418630) (lf 141302345474257) (lf 141302345474257)) (lf 3391803)) (node (node (lf 1269899) (lf 116561655005256) (lf 1269899) (lf 1269899)) (node (lf 8412670172896167502018) (lf 7231952417295469838350) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 15638257865) (lf 3539313)) (node (node (lf 59926403915789) (lf 8265006135112823734324) (lf 59926403915789) (lf 59926403915789)) (node (lf 5436399631) (lf 8560117995003019984918) (lf 5436399631) (lf 5436399631)) (lf 134705544077493) (lf 13422362691))) (node (node (node (lf 13490135175) (lf 7895990173451506008088) (lf 13490135175) (lf 13490135175)) (node (lf 135802102669479) (lf 101165472088096) (lf 135802102669479) (lf 135802102669479)) (node (lf 778315) (lf 8781541981979301953572) (lf 778315) (lf 778315)) (lf 3244301)) (node (node (lf 99516339658901) (lf 12214255656) (lf 99516339658901) (lf 99516339658901)) (node (lf 12685058205) (lf 1071986464089030764) (lf 12685058205) (lf 12685058205)) (node (lf 1892547) (lf 7674737348549831868472) (lf 1892547) (lf 1892547)) (lf 3162439)) (node (node (lf 1297089471455658008) (lf 900814488306286632) (lf 1297089471455658008) (lf 1297089471455658008)) (node (lf 44535120453701) (lf 6789140490831622602772) (lf 44535120453701) (lf 44535120453701)) (lf 15906726061) (lf 3506559)) (node (node (lf 8707709976289488486540) (lf 7822320312737077985344) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 6510223433) (lf 140748628738080) (lf 6510223433) (lf 6510223433)) (lf 140204310421719) (lf 17047249022)))) (node (node (node (node (lf 1597573) (lf 918839882200670272) (lf 1597573) (lf 1597573)) (node (lf 12953460911) (lf 9371954907919625748556) (lf 12953460911) (lf 12953460911)) (node (lf 64327135043605) (lf 936857579513495584) (lf 64327135043605) (lf 64327135043605)) (lf 1040507)) (node (node (lf 13758472331) (lf 94568469331996) (lf 13758472331) (lf 13758472331)) (node (lf 35737953443865) (lf 1071946878649925659) (lf 35737953443865) (lf 35737953443865)) (node (lf 6241820701) (lf 1098975077242667046) (lf 6241820701) (lf 6241820701)) (lf 3195173)) (node (node (lf 100615582834823) (lf 109962840309806) (lf 100615582834823) (lf 100615582834823)) (node (lf 11806208975238779568160) (lf 1153035863212032012) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 15906676933) (lf 8707800059272789360708) (lf 15906676933) (lf 15906676933)) (lf 3277145)) (node (node (lf 1368103) (lf 8264952087519248678956) (lf 1368103) (lf 1368103)) (node (lf 630859) (lf 8560117993903508357140) (lf 630859) (lf 630859)) (lf 7449944145) (lf 1143997876692082712))) (node (node (node (lf 1220741) (lf 7084252369413516525592) (lf 1220741) (lf 1220741)) (node (lf 64324987297813) (lf 891797947900542990) (lf 64324987297813) (lf 64324987297813)) (node (lf 5839052823) (lf 7305658340891777351716) (lf 5839052823) (lf 5839052823)) (lf 1153061708850118878)) (node (node (lf 1450127) (lf 8264916049926136627228) (lf 1450127) (lf 1450127)) (node (lf 516139) (lf 108863463579718) (lf 516139) (lf 516139)) (node (lf 778327) (lf 140749837828152) (lf 778327) (lf 778327)) (lf 3408175)) (node (node (lf 3825410071) (lf 112162400469046) (lf 3825410071) (lf 3825410071)) (node (lf 680003) (lf 7231862345302922264590) (lf 680003) (lf 680003)) (node (lf 16577798375) (lf 1153051260938453072) (lf 16577798375) (lf 16577798375)) (lf 3309923)) (node (node (lf 57728185999397) (lf 8265042160611307880494) (lf 57728185999397) (lf 57728185999397)) (node (lf 100344827939109294114897932) (lf 1071939182068498454) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 2007283) (lf 11544059948))) (node (node (node (lf 1171591) (lf 123155503644696) (lf 1171591) (lf 1171591)) (node (lf 1499191) (lf 738675561106538518) (lf 1499191) (lf 1499191)) (node (lf 6510272537) (lf 8781478931584518651940) (lf 6510272537) (lf 6510272537)) (lf 3187075)) (node (node (lf 15944596496403) (lf 9371846795140289593372) (lf 15944596496403) (lf 15944596496403)) (node (lf 855787295240175770) (lf 140750642700356) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 140752589668560) (lf 140753059053672) (lf 140752589668560) (lf 140752589668560)) (lf 3375425)) (node (node (lf 85837127663781805736280076) (lf 116561923440716) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 8412670172895966150788) (lf 9076861011850404134926) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 15906726059) (lf 3252619)) (node (node (lf 11068532865973856010252) (lf 7822338320538517733428) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 12322920488879407054918) (lf 9076843001849941131286) (lf 12322920488879407054918) (lf 12322920488879407054918)) (lf 13798732086116386258998) (lf 13691805772))) (node (node (node (lf 1646745) (lf 7527082313574408159256) (lf 1646745) (lf 1646745)) (node (lf 135801968320663) (lf 127553751547936) (lf 135801968320663) (lf 135801968320663)) (node (lf 1827037) (lf 8560226089090658467876) (lf 1827037) (lf 1827037)) (lf 3260687)) (node (node (lf 117110136316053) (lf 14362001448) (lf 117110136316053) (lf 117110136316053)) (node (lf 1548445) (lf 96766418747404) (lf 1548445) (lf 1548445)) (node (lf 1925283) (lf 1153030368606601272) (lf 1925283) (lf 1925283)) (lf 3293511)) (node (node (lf 1351843) (lf 1008905279020367912) (lf 1351843) (lf 1351843)) (node (lf 57729796874311) (lf 8707601874500905631764) (lf 57729796874311) (lf 57729796874311)) (lf 1067481769849749676) (lf 10939990040)) (node (node (lf 61026049777679) (lf 8265060184905422045248) (lf 61026049777679) (lf 61026049777679)) (node (lf 15101206729) (lf 127555160834080) (lf 15101206729) (lf 15101206729)) (lf 17249001717) (lf 109955995164712)))) (node (node (node (node (lf 1204363) (lf 954873085252239432) (lf 1204363) (lf 1204363)) (node (lf 3691421747) (lf 747682759690207244) (lf 3691421747) (lf 3691421747)) (node (lf 134705007206597) (lf 1071971067906097184) (lf 134705007206597) (lf 134705007206597)) (lf 16443613405)) (node (node (lf 13758603405) (lf 105563585773596) (lf 13758603405) (lf 13758603405)) (node (lf 12416639157) (lf 96768164323366) (lf 12416639157) (lf 12416639157)) (node (lf 1843421) (lf 8781478932684030279718) (lf 1843421) (lf 1843421)) (lf 3211559)) (node (node (lf 819738705199775878) (lf 123156980039726) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 106115691389105) (lf 6124985643284297842702) (lf 106115691389105) (lf 106115691389105)) (node (lf 15369543845) (lf 1153051260133146692) (lf 15369543845) (lf 15369543845)) (lf 3391835)) (node (node (lf 88859811120682653817520134) (lf 8265006130714777223212) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1679437) (lf 1153022669609173012) (lf 1679437) (lf 1679437)) (lf 202317522337872) (lf 13087506460))) (node (node (node (lf 11074117765) (lf 8264843990133075312664) (lf 11074117765) (lf 11074117765)) (node (lf 101716973740181) (lf 1071941932995690510) (lf 101716973740181) (lf 101716973740181)) (node (lf 122609976533143) (lf 882802294994272292) (lf 122609976533143) (lf 122609976533143)) (lf 1148553160883421374)) (node (node (lf 14027202701) (lf 8264925057125391384604) (lf 14027202701) (lf 14027202701)) (node (lf 1007659) (lf 130853696135278) (lf 1007659) (lf 1007659)) (node (lf 17114603743) (lf 1062957276011003972) (lf 17114603743) (lf 17114603743)) (lf 3424565)) (node (node (lf 10268893333) (lf 139650191573046) (lf 10268893333) (lf 10268893333)) (node (lf 1728707) (lf 8781388847497343172622) (lf 1728707) (lf 1728707)) (node (lf 16040911047) (lf 1153055660864077932) (lf 16040911047) (lf 16040911047)) (lf 3309929)) (node (node (lf 11745468587) (lf 7896161322331974303790) (lf 11745468587) (lf 11745468587)) (node (lf 130305886822541) (lf 7305649325995941199894) (lf 130305886822541) (lf 130305886822541)) (lf 2007269) (lf 12080930868))) (node (node (node (lf 10134610055) (lf 954846689523728408) (lf 10134610055) (lf 10134610055)) (node (lf 65424633258023) (lf 891797948437413910) (lf 65424633258023) (lf 65424633258023)) (node (lf 5704851481) (lf 7674728330355460833316) (lf 5704851481) (lf 5704851481)) (lf 3285391)) (node (node (lf 46732801187861) (lf 7896161312436369653788) (lf 46732801187861) (lf 46732801187861)) (node (lf 4094074925) (lf 1071965573368102982) (lf 4094074925) (lf 4094074925)) (node (lf 942187) (lf 140753461706862) (lf 942187) (lf 942187)) (lf 3522881)) (node (node (lf 990878240020267148) (lf 117661971955796) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 127008023060679) (lf 747678904554356756) (lf 127008023060679) (lf 127008023060679)) (lf 1941613) (lf 3449251)) (node (node (lf 103915728511141) (lf 8265105214304626065460) (lf 103915728511141) (lf 103915728511141)) (node (lf 5436448841) (lf 936838887815544864) (lf 5436448841) (lf 5436448841)) (lf 16577880279) (lf 14362632278))) (node (node (node (lf 9597722763) (lf 7822284261949826400280) (lf 9597722763) (lf 9597722763)) (node (lf 9076626847213796245654) (lf 17181138976) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1827027) (lf 9076734923155465437220) (lf 1827027) (lf 1827027)) (lf 3162391)) (node (node (lf 7822122132367603810436) (lf 98967589650476) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 4228309039) (lf 6125057699778824273932) (lf 4228309039) (lf 4228309039)) (node (lf 7315726437) (lf 8781695115361749106744) (lf 7315726437) (lf 7315726437)) (lf 3440973)) (node (node (lf 1351717) (lf 1008911876090232872) (lf 1351717) (lf 1351717)) (node (lf 7047028805) (lf 792724803814735892) (lf 7047028805) (lf 7047028805)) (lf 8523735087) (lf 83567380332568)) (node (node (lf 105015240155303) (lf 9371954901322555981888) (lf 105015240155303) (lf 105015240155303)) (node (lf 7718215763) (lf 17181311008) (lf 7718215763) (lf 7718215763)) (lf 17249001657) (lf 918841537910636588))))) (node (node (node (node (node (lf 155655) (lf 1144021519279570988) (lf 155655) (lf 155655)) (node (lf 8781505959783715651750) (lf 7896161336625625464904) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14430134419) (lf 1107986671322202144) (lf 14430134419) (lf 14430134419)) (lf 17248886969)) (node (node (lf 1155085) (lf 7822338305145354944536) (lf 1155085) (lf 1155085)) (node (lf 31339772813353) (lf 882795697320525860) (lf 31339772813353) (lf 31339772813353)) (node (lf 1663131) (lf 1153051257985663012) (lf 1663131) (lf 1663131)) (lf 3440925)) (node (node (lf 1237015) (lf 116559775957036) (lf 1237015) (lf 1237015)) (node (lf 17114341567) (lf 8707601870102859120652) (lf 17114341567) (lf 17114341567)) (node (lf 7852564517) (lf 9076870042139403075640) (lf 7852564517) (lf 7852564517)) (lf 3408207)) (node (node (lf 99517413499013) (lf 1144024264971190312) (lf 99517413499013) (lf 99517413499013)) (node (lf 14027399367) (lf 1153012774004375572) (lf 14027399367) (lf 14027399367)) (lf 139654017663206) (lf 819738699561877528))) (node (node (node (lf 1409392645) (lf 1144026463994478659) (lf 1409392645) (lf 1409392645)) (node (lf 12282388627) (lf 1044920335097200652) (lf 12282388627) (lf 12282388627)) (node (lf 1098999269653364884) (lf 1108015258624950304) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 134156258083004)) (node (node (lf 3154239499) (lf 123155772080156) (lf 3154239499) (lf 3154239499)) (node (lf 12953526453) (lf 1044926383417786406) (lf 12953526453) (lf 12953526453)) (node (lf 1810637) (lf 1153052357631524902) (lf 1810637) (lf 1810637)) (lf 3375405)) (node (node (lf 963870385950048390) (lf 112162266251316) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1153027620231151800) (lf 738668406630514702) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7986864231) (lf 1153035867104346182) (lf 7986864231) (lf 7986864231)) (lf 3375457)) (node (node (lf 1035927981531652258) (lf 9371954890327439704108) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 44535388872717) (lf 9076843000750429503508) (lf 44535388872717) (lf 44535388872717)) (lf 16577880243) (lf 954870333855924252))) (node (node (node (lf 1105927) (lf 98966247473176) (lf 1105927) (lf 1105927)) (node (lf 134702322458773) (lf 747682760227078164) (lf 134702322458773) (lf 134702322458773)) (node (lf 1108003719927611542) (lf 1071953479344177188) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 17249067201)) (node (node (lf 5570224147) (lf 8264961085922410414108) (lf 5570224147) (lf 5570224147)) (node (lf 1548443) (lf 891813891691561016) (lf 1548443) (lf 1548443)) (node (lf 6510223393) (lf 1062958375522631750) (lf 6510223393) (lf 6510223393)) (lf 3211577)) (node (node (lf 237595) (lf 123158187999296) (lf 237595) (lf 237595)) (node (lf 97926681115941660810297348) (lf 882802293517877262) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 1908841) (lf 3408241)) (node (node (lf 8633859947400709554314) (lf 7379562419573154644020) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 8707854107422429315212) (lf 828759098526203926) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 16443416757) (lf 12885450816))) (node (node (node (lf 13356032135) (lf 6715389545532692463640) (lf 13356032135) (lf 13356032135)) (node (lf 105015777091735) (lf 90170355646496) (lf 105015777091735) (lf 105015777091735)) (node (lf 1549291054011318296) (lf 7674737337554715590692) (lf 1549291054011318296) (lf 1549291054011318296)) (lf 3514795)) (node (node (lf 117108257235091) (lf 11543085096) (lf 117108257235091) (lf 117108257235091)) (node (lf 12953559197) (lf 140751448268880) (lf 12953559197) (lf 12953559197)) (node (lf 1876131) (lf 8781532985775163473976) (lf 1876131) (lf 1876131)) (lf 3260741)) (node (node (lf 53328528777241) (lf 139653010145376) (lf 53328528777241) (lf 53328528777241)) (node (lf 8486466154191170060422) (lf 140747420729364) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 7315497005) (lf 3383707)) (node (node (lf 6936768500368374268044) (lf 9371909859828724056118) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 53331750395977) (lf 1071947978161569824) (lf 53331750395977) (lf 53331750395977)) (lf 16577781975) (lf 15033983072)))) (node (node (node (node (lf 1106053) (lf 864791194952532022) (lf 1106053) (lf 1106053)) (node (lf 8781505959233624260750) (lf 8265096220299510841420) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 7852433477) (lf 1062957271447273504) (lf 7852433477) (lf 7852433477)) (lf 135256306679992)) (node (node (lf 9887797121270128132100) (lf 9371909843336049639448) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 31339772715033) (lf 936838890701586468) (lf 31339772715033) (lf 31339772715033)) (node (lf 6510321741) (lf 828759099599945766) (lf 6510321741) (lf 6510321741)) (lf 3211553)) (node (node (lf 10256777044238889312262) (lf 98967723868206) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 1581121) (lf 8560117989505461846028) (lf 1581121) (lf 1581121)) (node (lf 15638241477) (lf 8560181070686570725444) (lf 15638241477) (lf 15638241477)) (lf 3178841)) (node (node (lf 1026919682631049378) (lf 7379508371979579588652) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 15638012101) (lf 1107982275289464852) (lf 15638012101) (lf 15638012101)) (lf 139654017630382) (lf 918841536568459288))) (node (node (node (lf 4630683653) (lf 702645107438092312) (lf 4630683653) (lf 4630683653)) (node (lf 31339638464533) (lf 747682759824424974) (lf 31339638464533) (lf 31339638464533)) (node (lf 1761367) (lf 1108019656671526944) (lf 1761367) (lf 1761367)) (lf 14093884496544902398014)) (node (node (lf 11745222791) (lf 1008892084880736284) (lf 11745222791) (lf 11745222791)) (node (lf 516157) (lf 1107976778201088038) (lf 516157) (lf 516157)) (node (lf 6510338135) (lf 1062950678941237304) (lf 6510338135) (lf 6510338135)) (lf 3506477)) (node (node (lf 1677910037) (lf 139650057355316) (lf 1677910037) (lf 1677910037)) (node (lf 565315) (lf 6125057700878335901710) (lf 565315) (lf 565315)) (node (lf 7986798631) (lf 1153055658313941062) (lf 7986798631) (lf 7986798631)) (lf 3514795)) (node (node (lf 31338833174565) (lf 9371765740242601426990) (lf 31338833174565) (lf 31338833174565)) (node (lf 100344237589254090412032012) (lf 747680004065984534) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 1675403390463148084) (lf 1335336))) (node (node (node (lf 2617434119) (lf 112160387203096) (lf 2617434119) (lf 2617434119)) (node (lf 9002839869819446395028) (lf 936833944576983060) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 5839167561) (lf 7231952429390097743908) (lf 5839167561) (lf 5839167561)) (lf 17248821441)) (node (node (lf 14161207443) (lf 7527172387765978988572) (lf 14161207443) (lf 14161207443)) (node (lf 1466539) (lf 891820488761327684) (lf 1466539) (lf 1466539)) (node (lf 123709958095056) (lf 140750777352262) (lf 123709958095056) (lf 123709958095056)) (lf 3473723)) (node (node (lf 1286173) (lf 117661166649416) (lf 1286173) (lf 1286173)) (node (lf 7822338331541218279556) (lf 7305739393590442262542) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 15638241481) (lf 3277173)) (node (node (lf 11068532865973856059428) (lf 7527172400960118521908) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 7449747471) (lf 8781478923887937257494) (lf 7449747471) (lf 7449747471)) (lf 2023543) (lf 13423370312))) (node (node (node (lf 1253509) (lf 8264925054926368129048) (lf 1253509) (lf 1253509)) (node (lf 135802102669463) (lf 107762541953056) (lf 135802102669463) (lf 135802102669463)) (node (lf 1007711) (lf 9002902910864219226148) (lf 1007711) (lf 1007711)) (lf 3260685)) (node (node (lf 117108525703317) (lf 12885426216) (lf 117108525703317) (lf 117108525703317)) (node (lf 1548469) (lf 1108016360619688046) (lf 1548469) (lf 1548469)) (node (lf 1892515) (lf 8781541992974418231352) (lf 1892515) (lf 1892515)) (lf 3211591)) (node (node (lf 1297089473536073752) (lf 1008900880973791272) (lf 1297089473536073752) (lf 1297089473536073752)) (node (lf 4899528773) (lf 7305649324896429572116) (lf 4899528773) (lf 4899528773)) (lf 15906676941) (lf 3539327)) (node (node (lf 8707709974640019669132) (lf 7896107289032050409536) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 123709085556937) (lf 101166881374240) (lf 123709085556937) (lf 123709085556937)) (lf 140204310323415) (lf 94568939094056)))) (node (node (node (node (lf 1204359) (lf 954868679756505152) (lf 1204359) (lf 1204359)) (node (lf 12953460909) (lf 9371954912317672259668) (lf 12953460909) (lf 12953460909)) (node (lf 102762974726246480931749908) (lf 1107994367903711264) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 17248985325)) (node (node (lf 10537246853) (lf 95667980976156) (lf 10537246853) (lf 10537246853)) (node (lf 11511025036863824265240) (lf 1071946881670430756) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 6241755165) (lf 1107982276497424422) (lf 6241755165) (lf 6241755165)) (lf 3260709)) (node (node (lf 118207768879239) (lf 112161863598126) (lf 118207768879239) (lf 118207768879239)) (node (lf 1441187619047702560) (lf 9076861010750892507148) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 15906676901) (lf 8781587035567761784900) (lf 15906676901) (lf 15906676901)) (lf 3293529)) (node (node (lf 30239724216359) (lf 8264961094718503436332) (lf 30239724216359) (lf 30239724216359)) (node (lf 15772262603) (lf 8781478922788425629716) (lf 15772262603) (lf 15772262603)) (lf 7315726417) (lf 1144021517937393688))) (node (node (node (lf 1351813) (lf 7379400274593406222360) (lf 1351813) (lf 1351813)) (node (lf 93089501971846011145191444) (lf 936833944174329870) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 7986667543) (lf 7674593222366639472676) (lf 7986667543) (lf 7986667543)) (lf 1153061708850118846)) (node (node (lf 1712271) (lf 7379481341585722294300) (lf 1712271) (lf 1712271)) (node (lf 516123) (lf 114361021718608) (lf 516123) (lf 516123)) (node (lf 8523604055) (lf 891820490170613828) (lf 8523604055) (lf 8523604055)) (lf 3457327)) (node (node (lf 2214797333) (lf 116560447045686) (lf 2214797333) (lf 2214797333)) (node (lf 1614019) (lf 7305649321597894688782) (lf 1614019) (lf 1614019)) (node (lf 15638257863) (lf 1153055658985029712) (lf 15638257863) (lf 15638257863)) (lf 3178857)) (node (node (lf 1333096278779019300) (lf 9371846805035894243374) (lf 1333096278779019300) (lf 1333096278779019300)) (node (lf 130306155323589) (lf 1107967979624333334) (lf 130306155323589) (lf 130306155323589)) (lf 16443662549) (lf 11678277678))) (node (node (node (lf 1237127) (lf 139648178307096) (lf 1237127) (lf 1237127)) (node (lf 31339772698647) (lf 747682760361295894) (lf 31339772698647) (lf 31339772698647)) (node (lf 5839069209) (lf 9002839860469435924516) (lf 5839069209) (lf 5839069209)) (lf 3195139)) (node (node (lf 29139004497941) (lf 7822338307344378200092) (lf 29139004497941) (lf 29139004497941)) (node (lf 4362575925) (lf 936857584546742342) (lf 4362575925) (lf 4362575925)) (node (lf 140752589652176) (lf 1108015262517346412) (lf 140752589652176) (lf 140752589652176)) (lf 3408193)) (node (node (lf 85837127663780156267462668) (lf 117661435084876) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1630279) (lf 9076897040647423164430) (lf 1630279) (lf 1630279)) (lf 16040943819) (lf 3277175)) (node (node (lf 97318390292645) (lf 8265060178308352278580) (lf 97318390292645) (lf 97318390292645)) (node (lf 12322920488879407054862) (lf 9076861016248450646038) (lf 12322920488879407054862) (lf 12322920488879407054862)) (lf 13798700558169410289718) (lf 14228414548))) (node (node (node (lf 109961364422788) (lf 8264952076524132401176) (lf 109961364422788) (lf 109961364422788)) (node (lf 7010591510958326464662) (lf 130852286480416) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1810643) (lf 8707800041680603316260) (lf 1810643) (lf 1810643)) (lf 3195157)) (node (node (lf 117108525670533) (lf 15033172008) (lf 117108525670533) (lf 117108525670533)) (node (lf 4362592311) (lf 828739301008474124) (lf 4362592311) (lf 4362592311)) (node (lf 1990819) (lf 8781587028970692018232) (lf 1990819) (lf 1990819)) (lf 3342663)) (node (node (lf 1368227) (lf 900819985864507432) (lf 1368227) (lf 1368227)) (node (lf 7047028807) (lf 8781388850795878055956) (lf 7047028807) (lf 7047028807)) (lf 1957999) (lf 10201096216)) (node (node (lf 11142328850567594852390) (lf 7896161332227578953792) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 123159329734856) (lf 129754184122400) (lf 123159329734856) (lf 123159329734856)) (lf 16577896681) (lf 112161125400616)))) (node (node (node (node (lf 1597579) (lf 963880284506996808) (lf 1597579) (lf 1597579)) (node (lf 7717953587) (lf 96767426265100) (lf 7717953587) (lf 7717953587)) (node (lf 121510330671253) (lf 1107999865461932064) (lf 121510330671253) (lf 121510330671253)) (lf 140753864851676)) (node (node (lf 13758734477) (lf 109961632350236) (lf 13758734477) (lf 13758734477)) (node (lf 106115288719513) (lf 828753601303609382) (lf 106115288719513) (lf 106115288719513)) (node (lf 15101304989) (lf 1153022670817132582) (lf 15101304989) (lf 15101304989)) (lf 3260711)) (node (node (lf 963853893275631750) (lf 139649654702126) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 141300197744825) (lf 6789068429939049660430) (lf 141300197744825) (lf 141300197744825)) (node (lf 1892455) (lf 9003083072441500418116) (lf 1892455) (lf 1892455)) (lf 3473755)) (node (node (lf 88859811120685952352403462) (lf 7896107278036934131756) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 44535388921869) (lf 7305793440084505690132) (lf 44535388921869) (lf 44535388921869)) (lf 202317388120144) (lf 89620666974236))) (node (node (node (lf 13221601413) (lf 9371648634557661675544) (lf 13221601413) (lf 13221601413)) (node (lf 103916265447573) (lf 1107970730014720014) (lf 103916265447573) (lf 103916265447573)) (node (lf 135804116066455) (lf 891809494249029668) (lf 135804116066455) (lf 135804116066455)) (lf 2105599)) (node (node (lf 1712305) (lf 7379508363183486566428) (lf 1712305) (lf 1712305)) (node (lf 94905178124558540946620442) (lf 134152231018612) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 17114587351) (lf 1071964475265761348) (lf 17114587351) (lf 17114587351)) (lf 3473717)) (node (node (lf 101715094462613) (lf 109964048269376) (lf 101715094462613) (lf 101715094462613)) (node (lf 1613893) (lf 9002749776382260445198) (lf 1613893) (lf 1613893)) (node (lf 16040911015) (lf 9076897093423981297774) (lf 16040911015) (lf 16040911015)) (lf 3342697)) (node (node (lf 11611234443) (lf 8265096203806836424750) (lf 11611234443) (lf 11611234443)) (node (lf 8707854109071898132676) (lf 7674584207470803320854) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 2007253) (lf 12215148598))) (node (node (node (lf 11208351879) (lf 963853888912687128) (lf 11208351879) (lf 11208351879)) (node (lf 65424633159703) (lf 936833944711200790) (lf 65424633159703) (lf 65424633159703)) (node (lf 6510157849) (lf 8560172045895129923620) (lf 6510157849) (lf 6510157849)) (lf 3293443)) (node (node (lf 83418980732527781374738436) (lf 8265096193911231774748) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 4094074909) (lf 1107994370387132486) (lf 4094074909) (lf 4094074909)) (node (lf 106994141370981130044981282) (lf 1108019660563857524) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3547567)) (node (node (lf 990895282651873428) (lf 123159530176596) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 118210990497927) (lf 828743699054985236) (lf 118210990497927) (lf 118210990497927)) (lf 7315742797) (lf 3187075)) (node (node (lf 97318390243469) (lf 9371954894725486215220) (lf 97318390243469) (lf 97318390243469)) (node (lf 6510223437) (lf 1071946878649925664) (lf 6510223437) (lf 6510223437)) (lf 16577880247) (lf 14362001475))) (node (node (node (lf 11476770955) (lf 7896071238244798824472) (lf 11476770955) (lf 11476770955)) (node (lf 9076653869361651826838) (lf 17180876832) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1827019) (lf 1153035864822644772) (lf 1827019) (lf 1827019)) (lf 3277079)) (node (node (lf 7822230220957885309074) (lf 100067101294636) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 8523341879) (lf 792723703766220812) (lf 8523341879) (lf 8523341879)) (node (lf 7852597349) (lf 8781713129760258621496) (lf 7852597349) (lf 7852597349)) (lf 3457357)) (node (node (lf 29140078370853) (lf 918844280247222312) (lf 29140078370853) (lf 29140078370853)) (node (lf 7047094345) (lf 6789149498030877360148) (lf 7047094345) (lf 7047094345)) (lf 909359) (lf 774702703288090648)) (node (node (lf 97318524477583) (lf 7822338331533634011208) (lf 97318524477583) (lf 97318524477583)) (node (lf 5704933395) (lf 882806686598234144) (lf 5704933395) (lf 5704933395)) (lf 16577798329) (lf 954857684640227372))))) (node (node (node (node (node (lf 548871) (lf 1144009973803499566) (lf 548871) (lf 548871)) (node (lf 8781442908838841073806) (lf 8265096218100487585864) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1744981) (lf 140749836845088) (lf 1744981) (lf 1744981)) (lf 140753999134952)) (node (node (lf 42333143932933) (lf 9371864807339775852568) (lf 42333143932933) (lf 42333143932933)) (node (lf 31339772813337) (lf 891802896575283236) (lf 31339772813337) (lf 31339772813337)) (node (lf 999920077649821850) (lf 9003083054849314373668) (lf 999920077649821850) (lf 999920077649821850)) (lf 3473693)) (node (node (lf 47832447000599) (lf 117659287601196) (lf 47832447000599) (lf 47832447000599)) (node (lf 12819292335) (lf 8781388846397831544844) (lf 12819292335) (lf 12819292335)) (node (lf 6778560549) (lf 1153052358839484472) (lf 6778560549) (lf 6778560549)) (lf 3457359)) (node (node (lf 125906229502117) (lf 963886874261880872) (lf 125906229502117) (lf 125906229502117)) (node (lf 15638012103) (lf 828759098391986196) (lf 15638012103) (lf 15638012103)) (lf 1144045712696983726) (lf 864780748853870616))) (node (node (node (lf 2483134469) (lf 1144030866671910996) (lf 2483134469) (lf 2483134469)) (node (lf 16308953267) (lf 1062934733606715404) (lf 16308953267) (lf 16308953267)) (node (lf 1098995421161226388) (lf 1099009158747635744) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 2089087)) (node (node (lf 3154239495) (lf 139648446742556) (lf 3154239495) (lf 3154239495)) (node (lf 12416622745) (lf 1062940781927301158) (lf 12416622745) (lf 12416622745)) (node (lf 14832738461) (lf 882806693846089784) (lf 14832738461) (lf 14832738461)) (lf 3391789)) (node (node (lf 1253401) (lf 116560312827956) (lf 1253401) (lf 1253401)) (node (lf 1153027620231151792) (lf 96766552965134) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 7449927751) (lf 9076843028238220197958) (lf 7449927751) (lf 7449927751)) (lf 3408225)) (node (node (lf 1035923583015338118) (lf 8264952088618760306734) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 59928820162573) (lf 9076861015148939018260) (lf 59928820162573) (lf 59928820162573)) (lf 1108019665060905138) (lf 963877533110681628))) (node (node (node (lf 1543626759) (lf 100065759117336) (lf 1543626759) (lf 1543626759)) (node (lf 6936804533563976614036) (lf 96767426330644) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1108007568553853078) (lf 1098975077108449316) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 141304358772929)) (node (node (lf 10134659219) (lf 7379562406379015110684) (lf 10134659219) (lf 10134659219)) (node (lf 1564851) (lf 936849887965347896) (lf 1564851) (lf 1564851)) (node (lf 12986944728738600452128) (lf 1071965574777389126) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 3277113)) (node (node (lf 1286299) (lf 139650862661696) (lf 1286299) (lf 1286299)) (node (lf 117111747322053) (lf 891809492772634638) (lf 117111747322053) (lf 117111747322053)) (lf 7047028777) (lf 3457393)) (node (node (lf 1417261) (lf 7527136372163099492404) (lf 1417261) (lf 1417261)) (node (lf 8707854109071898083468) (lf 1044931880640380950) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 16443547829) (lf 13087801408))) (node (node (node (lf 1253511) (lf 7822194189957278826520) (lf 1253511) (lf 1253511)) (node (lf 135802505339063) (lf 91269867290656) (lf 135802505339063) (lf 135802505339063)) (node (lf 778333) (lf 8560181053094384680996) (lf 778333) (lf 778333)) (lf 3547567)) (node (node (lf 117108525670547) (lf 11677319208) (lf 117108525670547) (lf 117108525670547)) (node (lf 1581245) (lf 1062977065811017832) (lf 1581245) (lf 1581245)) (node (lf 1925351) (lf 9076680890955053170744) (lf 1925351) (lf 1925351)) (lf 3293509)) (node (node (lf 53330676293661) (lf 783720896249823272) (lf 53330676293661) (lf 53330676293661)) (node (lf 1035945575395639430) (lf 6125057704176870785044) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 13429720636300764741676) (lf 3408255)) (node (node (lf 8707709976289488486564) (lf 9371954895824997842998) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 5436448841) (lf 1098969576328445984) (lf 5436448841) (lf 5436448841)) (lf 16577781943) (lf 17046986878)))) (node (node (node (node (lf 1204357) (lf 954863182198366262) (lf 1204357) (lf 1204357)) (node (lf 106114751783085) (lf 9371900864724097204300) (lf 106114751783085) (lf 106114751783085)) (node (lf 5704818709) (lf 1107993268392067104) (lf 5704818709) (lf 5704818709)) (lf 140753999036600)) (node (node (lf 10537246859) (lf 9371954879332323426328) (lf 10537246859) (lf 10537246859)) (node (lf 35737953542185) (lf 1044925283906158628) (lf 35737953542185) (lf 35737953542185)) (node (lf 6510321693) (lf 891809494383247398) (lf 6510321693) (lf 6510321693)) (lf 3244321)) (node (node (lf 100615582834835) (lf 100067235512366) (lf 100615582834835) (lf 100615582834835)) (node (lf 11806208975238779568160) (lf 1153022669072302092) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 15638241445) (lf 1153030369411907652) (lf 15638241445) (lf 15638241445)) (lf 3211609)) (node (node (lf 1026915284114751620) (lf 7822230229749414133804) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 15638077641) (lf 140749300727828) (lf 15638077641) (lf 15638077641)) (lf 7449976937) (lf 954852741401444376))) (node (node (node (lf 4630814725) (lf 6346382606463792283672) (lf 4630814725) (lf 4630814725)) (node (lf 64325255864357) (lf 96767426281486) (lf 64325255864357) (lf 64325255864357)) (node (lf 5839151175) (lf 140753998102560) (lf 5839151175) (lf 5839151175)) (lf 14093884496544365527102)) (node (node (lf 95667109314694) (lf 7822194192156302082076) (lf 95667109314694) (lf 95667109314694)) (node (lf 499755) (lf 101166882185272) (lf 499755) (lf 499755)) (node (lf 794719) (lf 1098979475960266808) (lf 794719) (lf 794719)) (lf 3522861)) (node (node (lf 31338296188951) (lf 105565330604086) (lf 31338296188951) (lf 31338296188951)) (node (lf 581699) (lf 792723703900438542) (lf 581699) (lf 581699)) (node (lf 6912794663) (lf 8781695128555888640080) (lf 6912794663) (lf 6912794663)) (lf 3539297)) (node (node (lf 57727112241189) (lf 7379562416274619760686) (lf 57727112241189) (lf 57727112241189)) (node (lf 100344827885064449117683724) (lf 828744798566613014) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 13724904574675183108148) (lf 548904))) (node (node (node (lf 4764917767) (lf 116558433779736) (lf 4764917767) (lf 4764917767)) (node (lf 9002857884217955877012) (lf 1044920335634071572) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 5839167513) (lf 7305739405685070168100) (lf 5839167513) (lf 5839167513)) (lf 17248821441)) (node (node (lf 7748434236364146507923) (lf 7822320292945868685340) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1466523) (lf 936856485035114564) (lf 1466523) (lf 1466523)) (node (lf 140752589668572) (lf 1071984266475061352) (lf 140752589668572) (lf 140752589668572)) (lf 3522875)) (node (node (lf 18143888187405) (lf 123158724870216) (lf 18143888187405) (lf 18143888187405)) (node (lf 8412634141899923931268) (lf 9002839848374808018958) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 128108541542600) (lf 3309941)) (node (node (lf 11068532857727317475340) (lf 7822320306140008218676) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 5033746447) (lf 8560181045397803286550) (lf 5033746447) (lf 5033746447)) (lf 65428660084791) (lf 13691543628))) (node (node (node (lf 1646725) (lf 9371729699350954491928) (lf 1646725) (lf 1646725)) (node (lf 100617327796375) (lf 108862053597216) (lf 100617327796375) (lf 100617327796375)) (node (lf 778267) (lf 9076689887159191650340) (lf 778267) (lf 778267)) (lf 3162383)) (node (node (lf 99516071190661) (lf 13422362664) (lf 99516071190661) (lf 99516071190661)) (node (lf 12684992669) (lf 140753998143606) (lf 12684992669) (lf 12684992669)) (node (lf 1990891) (lf 9002902921859335503928) (lf 1990891) (lf 1990891)) (lf 3227975)) (node (node (lf 303139) (lf 1008901980485435432) (lf 303139) (lf 303139)) (node (lf 57729259987013) (lf 7674584206371291693076) (lf 57729259987013) (lf 57729259987013)) (lf 15906676909) (lf 734172511369134104)) (node (node (lf 8707709976289488437388) (lf 9371846814931498893376) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14027432137) (lf 107763951239200) (lf 14027432137) (lf 14027432137)) (lf 140204310192311) (lf 100066497314856)))) (node (node (node (node (lf 1335431) (lf 963875879145463872) (lf 1335431) (lf 1335431)) (node (lf 105564995961004) (lf 85221546655756) (lf 105564995961004) (lf 105564995961004)) (node (lf 134704470319301) (lf 140750776483872) (lf 134704470319301) (lf 134704470319301)) (lf 17248919773)) (node (node (lf 11610988677) (lf 98966515908636) (lf 11610988677) (lf 11610988677)) (node (lf 106115288719541) (lf 1107975678689460260) (lf 106115288719541) (lf 106115288719541)) (node (lf 15101305045) (lf 140749300875302) (lf 15101305045) (lf 15101305045)) (lf 3326245)) (node (node (lf 118209782161559) (lf 116559910174766) (lf 118209782161559) (lf 118209782161559)) (node (lf 1441187619047669792) (lf 1153051256375050252) (lf 1441187619047669792) (lf 1441187619047669792)) (node (lf 16443547845) (lf 1153035866970128452) (lf 16443547845) (lf 16443547845)) (lf 3342681)) (node (node (lf 88859811120685952419553314) (lf 7379562415175108132908) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 13758980235) (lf 9002839851673342902292) (lf 13758980235) (lf 13758980235)) (lf 1657385143260479568) (lf 10940022812))) (node (node (node (lf 1613957) (lf 7526974227183351070744) (lf 1613957) (lf 1613957)) (node (lf 93091568025198314593337380) (lf 1044920335231418382) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 65426781003847) (lf 8781397866791225835556) (lf 65426781003847) (lf 65426781003847)) (lf 1153061708849987774)) (node (node (lf 1450125) (lf 7527055294175667142684) (lf 1450125) (lf 1450125)) (node (lf 1007679) (lf 127555161251944) (lf 1007679) (lf 1007679)) (node (lf 1040479) (lf 936856486444400708) (lf 1040479) (lf 1040479)) (lf 3375413)) (node (node (lf 3825410069) (lf 117659958689846) (lf 3825410069) (lf 3825410069)) (node (lf 1630403) (lf 7674584203072756809742) (lf 1630403) (lf 1630403)) (node (lf 15638257831) (lf 9076861061328427384936) (lf 15638257831) (lf 15638257831)) (lf 3211625)) (node (node (lf 1400875) (lf 8265060175009817395246) (lf 1400875) (lf 1400875)) (node (lf 130306155323533) (lf 140747554947094) (lf 130306155323533) (lf 130306155323533)) (lf 16443662517) (lf 11677491246))) (node (node (node (lf 1368199) (lf 774702701744554008) (lf 1368199) (lf 1368199)) (node (lf 65424767508519) (lf 96767426347030) (lf 65424767508519) (lf 65424767508519)) (node (lf 6510256201) (lf 1153022670682914852) (lf 6510256201) (lf 6510256201)) (lf 3219847)) (node (node (lf 46731190542357) (lf 7896125283639350624284) (lf 46731190542357) (lf 46731190542357)) (node (lf 4362575917) (lf 1044943975603830854) (lf 4362575917) (lf 4362575917)) (node (lf 942181) (lf 140753327489132) (lf 942181) (lf 942181)) (lf 3473729)) (node (node (lf 103914386137229) (lf 123158993305676) (lf 103914386137229) (lf 103914386137229)) (node (lf 5839069255) (lf 675621310113693716) (lf 5839069255) (lf 5839069255)) (lf 15772246187) (lf 3309943)) (node (node (lf 130303739125925) (lf 7896161325630509187124) (lf 130303739125925) (lf 130303739125925)) (node (lf 12322920488879407022094) (lf 96768029392928) (lf 12322920488879407022094) (lf 12322920488879407022094)) (lf 13798732086115580952630) (lf 14227767363))) (node (node (node (lf 1138699) (lf 7896026202248525037592) (lf 1138699) (lf 1138699)) (node (lf 9076653869361651925158) (lf 134150821412896) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1810635) (lf 8781587017975575740452) (lf 1810635) (lf 1810635)) (lf 3277077)) (node (node (lf 117110136348821) (lf 17046683688) (lf 117110136348821) (lf 117110136348821)) (node (lf 4362592303) (lf 1062926485121400844) (lf 4362592303) (lf 4362592303)) (node (lf 8929278100447367282850) (lf 1153035866164822072) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3375437)) (node (node (lf 1400995) (lf 1008906378532012072) (lf 1400995) (lf 1400995)) (node (lf 5436416069) (lf 9002749779680795328532) (lf 5436416069) (lf 5436416069)) (lf 909419) (lf 13087473688)) (node (node (lf 11142328850567594852366) (lf 8265096213702441074752) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1728595) (lf 130853695766560) (lf 1728595) (lf 1728595)) (lf 16577896633) (lf 116553870237736)))) (node (node (node (node (lf 1335443) (lf 1144024264971190339) (lf 1335443) (lf 1335443)) (node (lf 12282405043) (lf 882790748511567884) (lf 12282405043) (lf 12282405043)) (node (lf 134704470204565) (lf 140751447654432) (lf 134704470204565) (lf 134704470204565)) (lf 140753864851644)) (node (node (lf 112711552966797) (lf 112160655638556) (lf 112711552966797) (lf 112711552966797)) (node (lf 12953526455) (lf 882796796832153638) (lf 12953526455) (lf 12953526455)) (node (lf 14832804045) (lf 7674737338654227218470) (lf 14832804045) (lf 14832804045)) (lf 3309863)) (node (node (lf 963870386017198226) (lf 100067638165556) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 141300197695665) (lf 9076464695083194810382) (lf 141300197695665) (lf 141300197695665)) (node (lf 7986815079) (lf 1153052359644790852) (lf 7986815079) (lf 7986815079)) (lf 3490139)) (node (node (lf 100617059360903) (lf 8265060173910305767468) (lf 100617059360903) (lf 100617059360903)) (node (lf 42336231399437) (lf 8560172037099036901396) (lf 42336231399437) (lf 42336231399437)) (lf 7986913395) (lf 864780749122306076))) (node (node (node (lf 11074183301) (lf 10200875032) (lf 11074183301) (lf 11074183301)) (node (lf 101716973625493) (lf 698140415546802196) (lf 101716973625493) (lf 101716973625493)) (node (lf 1108007568553951430) (lf 936845490522816548) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 17249067233)) (node (node (lf 114361021612172) (lf 7822230220953321111580) (lf 114361021612172) (lf 114361021612172)) (node (lf 1564861) (lf 135251742646390) (lf 1564861) (lf 1564861)) (node (lf 139653010940118) (lf 140750643134532) (lf 139653010940118) (lf 139653010940118)) (lf 3506485)) (node (node (lf 12416393367) (lf 112163071557696) (lf 12416393367) (lf 12416393367)) (node (lf 46734412161093) (lf 9076536752677232869390) (lf 46734412161093) (lf 46734412161093)) (lf 16577781959) (lf 3244397)) (node (node (lf 15772000427) (lf 9371909855430677545006) (lf 15772000427) (lf 15772000427)) (node (lf 8117504253868195217548) (lf 8781388851895389683734) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 2007221) (lf 12214362166))) (node (node (node (lf 13355835527) (lf 1008889885857480728) (lf 13355835527) (lf 13355835527)) (node (lf 93694038668630720082395158) (lf 1044920335768289302) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1549291054145634328) (lf 8707745998485074772004) (lf 1549291054145634328) (lf 1549291054145634328)) (lf 3318163)) (node (node (lf 83418980840614172431630340) (lf 9371900838335818137628) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 4094009373) (lf 140750776918086) (lf 4094009373) (lf 4094009373)) (node (lf 1892581) (lf 7305793459875714990136) (lf 1892581) (lf 1892581)) (lf 3178821)) (node (node (lf 990895282651873420) (lf 139652204838996) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1035945575462789314) (lf 1062930883167911956) (lf 1035945575462789314) (lf 1035945575462789314)) (lf 7315742765) (lf 3219847)) (node (node (lf 130304007577765) (lf 8265006136212335362102) (lf 130304007577765) (lf 130304007577765)) (node (lf 663629) (lf 1107975676205760544) (lf 663629) (lf 663629)) (lf 17114783975) (lf 14362894422))) (node (node (node (lf 13624254603) (lf 8265006119719660945432) (lf 13624254603) (lf 13624254603)) (node (lf 9076653868811560468630) (lf 747687708499165220) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1826971) (lf 8781695104366632828964) (lf 1826971) (lf 1826971)) (lf 3326231)) (node (node (lf 7822230218758660702340) (lf 105564659515436) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 8523341871) (lf 7305649320498383061004) (lf 8523341871) (lf 8523341871)) (node (lf 7047258181) (lf 9076861034940148318264) (lf 7047258181) (lf 7047258181)) (lf 3490125)) (node (node (lf 29139809902597) (lf 954873077803057192) (lf 29139809902597) (lf 29139809902597)) (node (lf 128106595147973) (lf 8781397857995132813332) (lf 128106595147973) (lf 128106595147973)) (lf 8523735087) (lf 878296495538143256)) (node (node (lf 131403519221927) (lf 7896125307828606435400) (lf 131403519221927) (lf 131403519221927)) (node (lf 14430150867) (lf 891813885987192864) (lf 14430150867) (lf 14430150867)) (lf 17248985321) (lf 954870334929666092))))))
set_option maxRecDepth 524288 in
private def p22696 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x19ea729c2550335392e19a803d1ca508f63798e4b0ba908ee11e823b05a5397671d8e2d0a5b05c4296443d84ae095421e8c7a9cb71b84207875f0e1e119272cc6e71c96136272bc1fd0cb5395627584ed004538b671686f29ca70eec1a74e5184a606a2727c5d909ed39361bf854e8e631d7c39884dc9c971c8c3ab4e4982ea06a232fc65f0dcd391e2f483669c8b006c0504ded98f217fc63e452d8a5a37b2721c5510ae509ae13581a89c8315442c44db5827a36d221ec43d177938fe3028c7c8baf070c16945d382ae040226cc5d709b2174a71bce3703fa31dc1e88b369c7b05c4297819a815f07c40574e399c7231ea71dc32f0a5610c41ac4e398bf231f271bc1ff0cb538d661f81ff034d38ce12e85fb18f538c66c886ec9c5f090c07f4e2d8e461a7a715c4fb0a9138a61e88c769c4f09b463d4e2582e2148c26e4ddf865a140c2068344888f0cdc1c08dde888b111423d84469c4701946aa4e2187fe110a70cc40f0689382670c8e090215387e0978bda9ab30cd46ac4e1d84ba384a084c32f06b20424704ce090de1386e21988829c3314ac21c83589c2f015403a427d8a7e01641b2427b84f60b1c13e4e15808e04226eac16f1ba9384e0b88e0a9c23189c0f8858a9c1f003c006811a9c1b003408e4e0b8a4601340cd435f866e0d7a095c171018604ac12a819b02161a74704c7410cf9094602f8362849b0944160824c9c0f12e42664d8f80ca363a702c47302470c2431b411f8246005408f46c38bc61b0a701c1730076062a5abce0316ba04cc5ab4e03826e04b45d74e01892e13326ffc499078d1aae3a486aa8d5f1b743574dfd8a4215226fdcc7d0be631e220cc5f318f907de0dc81f684cf1064243426384ce098c1694df9860e09d26f9c0c702391c1637c87610e09355e0fb86131aad1a9e6f986a69bef031c07f4df58af2336a6f9c7610ecd37c60738df089ab193c26943b386060eca269c4d508e6134a367c76d057a1b743674df189460c620afc14702bd37be0bb81bd004537b612b819a9bd70c0c1904de9865e01441ac46958d2a1d363a0874c9bcf087c1694de582ea14f427b4de380a602fa6f0c58d0e691c2e3ad870a9bbf00dc1a84ddd85ee0c421a1c32d0685376e3ae86ea9bb32f5c5f981af17c5375e23c8485077d0de619684ff06f20d0a445c135081e222a6eac22d0a0200ac0c14dd389fe0dec2a44dd18b9218826e7c0c701f5373624f8347077d372e25e85ef0c6d372626383151b8f1cac39686d89b870c1425d86470c6e14e4173849b0c46154408144698976370a1d9c1bb041e08221d7c3af08d20eca6e2c4a10b7a18926e1c6470b430c1431c432b894a188a081c6210c46168428884f681fb03f400781028007002400183a5011509060b980350a3209040c8432986560afc194465780820d3232ac00b0cae19522aac555073137060318dc09b63176431b847b0b4d001e263862f1a9a1c92000c007000236c26e0c337087a14fc1b34dbf861618ea6dec50f0a9d060628081808e7305d439c475182ea150c0d3473984d206a2363c2a10c1d1b0e18486348837105c20d84868cb705d429b81a68ca71b0c36386530cb61d4439c8dbb8baa135c2a44db9844e0b4a6dbc21f04ed1c4e3ae87348ceb196c3898460800b00140008675052936d606381209b6705d40d146c5866a05cc02180228ceb037c33a86c48773144c1dc83528e9f36cc2a44697800a000434b46758ebe19d232fc65f0e9d28ee51d84869b671a4c39b4d7f8a36010c1a7469781be35fc23046938ebe1a4a1c1c3830a6a36a233cc0c905a51986330869683f71c5c06e86610cf1020e0a5808283f307ec0fc82d29b6311846c083449b5f1d043894dad866e0d826d4c33706c5355619b8da887af12c4309857907ae18bc383cd550e0d36ae2a885849b53150c1b14da78a8206a26d2c0c70235368e2c78cc69b430fb426640f581ea039c01140e581ca03c4011415d894605726cfc49f0845367619b83669b370cdc2a183669b13051c6c441ab82ea150c0d54d9985ca0c9a6cbc6e30cd71d4c3354d9585ce0c9a6c3c1471b0d1c0e3b287029b271b9433bc7410ced1cfe3a9873e9aff35fc33a4d918ebe1b826c7c5430351363634187268cc7198c3834d8b8ec21a9a6bcc1471af136262538d8785ca057a6c2c4a50789360e2308d818dc235fe3af870e813f129c04f4d7d8d761d6c3424d79895235e26bdc6e10ebe1cda6bcc2f302bd35de17c82ff135d1d8e3b185989aeb06ec1024d7389be13842c247638ec61d943a147478cc61d1a314c613096e15e43144d718546352a6b7c17702f20b4a6b6c1bb03d5351e30985791a8d35ae17885710c4935a636a86838ec21a0a35cc7610d71359e19c833b090d359619b853b00c60d8a6b1c21f1ac306ec17482d29abf227442589231abb0bac07583189ab7057c0ad82eb01fd356628b83508b1b1d7434c458b8b16139c2c646db8eda0c44333c6670db5355e6a9862e9aab1d243b44d538ed21ad63a486b48d631d943584d51818e008a6a7c3ff084935363b287629a970b841904d4985d2079a6a3c2f9096e18bc6a2c3150d131d8c3b286d2813f051c04f82ef02bd199633286889a870f8c25784c682bb051c076815c8633051c0ae431786320ab418b4d41828a123c16c816702a134fe14582f5062d) (ReplayFast.packedGroup 6 0x36a2062c51f1b4e3872004c0091ce22a245de842b0012049c5458033018e031427c84fd09f613fc63c8c7518b6107c19a80fb06a60ee41dd8d5a818b2a245de80c700aa30fc2158c6506ea068c00481270a420cbc06281b118a202dc0598e2716022cdc1ac80790de61bbc39187530eae19c40548c7d032a06a42fd84d918f5031629080c50e2637f2544ce6d00111bae2898e4a8d3305c4290832f1bfa1cd43ae86990dd639f40cd46a3860e358a0d1cc3500121a8c5b78a8900ae049c73681a317792a2600489719cd2314242ec22b01fd1a8e7378008879f015c13541b58da21a820d4c1f10c4e15fc085c58b18ed0026085842b18ca148419783750012050409d8c51177a10cc1ac86f30e461a7c0d48c350362394a0d4c05702ea10ac6328521065e0dd4085800902762ef421983590de21d0433e81b50a8206a4129810c836b10ac63283750216002409d8bbd0866148419783590de21d0433e814118a231ec12c810c801300242158c6506ea148419781b5079e2ef421983590de21d0433e810d1c6631f21e7c1b5085631941ba810b006614841978055018e389c1ac86eb0eba1c34230840701fe0a6c6d2427388ea10fa0dac009085631941ba8521065e31440d881b5177a10cc7338e52836b3144632842b06ea00240d8810b0a42015406380c50eba1cd471f8e2b18f23a3463a40c582e20cbc34c86eb03360d64129842d0241002661a8057085631941ba810b151a2a24004828104d631ec2188e3b0dd61bc43ae87410e1a19f423084630916068c5de844510ba30fc0da80b30d462cdc5ed87490986385438e80c5079e11c20d1c2691b49002602b8175085631941ba810b0a420cbc1398bbd08660d6437887410cfa30fc0598b37001207c40868253034509ce02b80330856151454580c7187e01d413983910c1a02dc19a8517083e373c1a984a71ab50d460a7808a821731940858b6f06a231ec20cc5fb18f90d462158375086238ec375875d0e1a11842088e84825712f46df410b98ca042c61a812b085631440d8837516de0d4463c824d046201cc4b8435188560dd40d88e5d083231ea085cc65085631441ba8b6f0a420cbc0ba805706a22ef406184331c120d6463d86f10a82042a1a8c05718ca04ac215837516de09cc63d84311c761bac3ae870d08c2101c208840f18f2316c28b8335006e01cc1a8412b98a22dbc21585211ca230d40d88dfb177a10cc0954dfb88560dd46288e51186a06c472e8c7b1cf21d7439a8e3f1bf539e60b8842b0a420cbc34c86eb033639e41ac4e5188560dd45b78521065e05d402b8e9118f6150474a8bbd08660d64378810b8e8219f4728810a9d2b2dbc7488c7b1d27015c1394d7b805a374c6bd8e189d2310ac1ba84311c761bb4375875f0eba19a43868461080e10442078c7918b6145c19a803706a60e6c5ed8c3f016e02cc5808b37004a053c03c808a800f12c40034de1836214b46d3cde10a9109ce0ba82731b4d38261978e089d1f043433f86d10af21d6426c426b82ea09aa384c7610e11386619684ff1c313a3630a8c7c9d0735a4187441b865e3a0a002ca8b080e0014118841b18f110760328d9a84cf10741334dbb8a3e36ea745c32d06893a260b8819a9ca705c42918e529d0f148c0b8819b0d421b446ddc73d0eb236ea740c1751d013a1663c860118f93a0e21983589d0309a46c74e3f89fa37f2135c54104d5042e061812d021538a60a08e3e98e714d473f442b9c5231cc29a842b06d239fe19b805906c539ee298854e9c533194215836918e60db462d850d187e02cc59b854f0a6238a22d7c503082616ba337c75d0cdd38fe01980748d931d9436482bc885710ac02c8e3e81bf030c096840f005a037a71fcc73085638fc73d4e7d820e0d6273dcc65065e0114628805500ae2ef461a82550a5e04cc73d4e79885a094c08f4e778a12390a277c4ef0b11382621c82591c1138e619681370e2938de1968714885731cc2158e1f866e14d41c383629bdb05d46c748838bd209ea40ec13b00e910ae6398e3f18ca20742a58883186a38e46284427884e11d4215488382ea069c71b8c3e8e2b103c01684610e1e1c543af87230dc21d5c1a284d70ba920766328e1f103a31444418c3500ea00cc5b781371cee17d46f68c7a9cbb014472e488398ca05d429b81a900ea09cc01b803318f6316c5b78431081e04dc440888307fe108c239843e903b314440e8c351c7338e46f6c52f00a210c412b8ded1c75207619781750a6e06a40d3825304e6043c08b8c7b0a5610c46f6835900962cdc039881d00da02ac0114ded8de61c8c3ab85d50b3e37b270fcc5118ca0cbc5de804f026610cc70f8c350a5e095473c4e1f9cfa31945de8e1f08663144099854b02ea06a473988509cfb01cc70f4e758186103c08584610cfe1b4438b4e1f977a314470f8bbd18ca39d461a8c5104aa14bc027832f1cf710cc73cc3590de21d0433e810c9cef2dbc6288c79049a08c44384e758a6e05d40d48c651ce62ef4219894c9ce717a42224e7196de39be09a8bda9cdb04c45ed4e27885a10c4713812081bb00a4061840f029e0372004c04b065e10cc1ac81090dde00243a98671015139ae19a83509cd304e45ed4e679c5a0d62732c4a302b5398e27085889cc3120423e843e9cbf00b420780c3068a042c33dc6df0eba)) (q (ReplayFast.packedGroup 6 0x7f238ec37d06ee31720fec0551b5a07f40008075027e2cc41e58c4e83fb00040fe871c86f30e941bc471d80aa36b4592871b87962f62370c39b074a0e9c62c8c690cef144c14a41fd80aa36b40fe86768d9b14c42a786431ae519de38d800083fb01546d6807502761b3400080b703fa19dc26986ff0bfe190c37086fd0df335cc73d46e1850209345b68aff0dc231b233bc6770dfa0f2c73d8b190a1a142c2628b33084e103c5034677966a2db457f83cd098a053c63588d11cf60e642858a07082231b20fecdad000207f40ff86f883fb000438f81fd07962cb459c8af1163206c40a7871c83fb1c7c33b839902b6129c1a683cb165a2ce458c8b330a5e06c40fe471f9866319c5b68aff036213140a789830e3b1bfc45446cd80021b3436e850d1cf61be238dcc3d07962cba38cc08f00451c5e1f080008e2b14c46d547138c86134a37fc49d02b51be637c86fd87960f2459d46f9966a0f3463546f388f61092377cc41036230c20ffc1ff0dcf14f40d346e1829e08c445e46dd86ee0dc462c4677898a1b344c188d10cee06c45b8814f160519de5b3814f15f5002e33b800a8da317fc19446cd86fa0dc463346cb8a860d12360c53506891aee0968e5e8d4304b473a4109809e042234fc5231bc1037609a80dc87af0f8c1eb418182de0602234cdc308d105460a28150830705bc0c14153828a054a0aac14502a90d061968340833b05c40ce4359865e0d620ccc1710331065e0b881968c57184c31546318c2618c2316c6130c5918be309862e89f70dec27d468b8dba1a2a2aac72d0aa91a46396872a8d1f1cb437f442b8e4610aa33fc7230de519f63a486fc8ce31d6c35d452d8ec214b2230c76108c119a63b086f88b9f1d942e7465d8eca1b0232cc7410ea9195e3a086908ca71d4c34746518ebe19a221ec75d0879137639984dc88e31c8423846198e3a11c22e7c71908e1155638f84708a5b1c6c23842bd8d9a0af2230c6cb0579002e32c800a887b1944005442b8cba002a1ccc1471cc90d9e0288e3c84fb0cdc13e4251866e09421b2c3390aa90d8e0d98dd486c30cd432b435380c21ce2067c149019d07160bb81c4834f05d40d341a582ea06921a7c339073105660a3815882b7051c0ad4161828e05820c8c173032106360b9818c831f05cc0c7434d866a0d321a5c33506a50d1619b8364845305e4114418b82e6062a14ac335069d09be19a834a83f3017472b41ab8612372a0d4c0650355042e19a8d7e809712946b54009809601445964005859a0b2413b400180023194004804b0b9d000600081a9000a3a044b84005987e00140598b36800b06a461a80050702316c1b48001024e01540248e6f16de042c1298da4800b00040d480551cd231447148e70800300040d480551aaa0004002829518a100160d4800100aa10ac61a8523036209bc1a28c3500020cdc0d4805506c210f421581b103f206a409d8b6f00020cdc02a836102220d8c26f84ed087600dc223834f00460e5c0024345986a000419b81a900aa0d8421e842b03620d8c26f842d1b8231ec291852d1d0e1a841bd86d118b61d6422385d50b3e16f463c4295835204fc02a8a8b085601d4714803700622dbc62d8b01081e2f6c1bd814f1102399441a426f80ea00dc0198c5b16de07f61bd8d7a83f3316c1bd81fc8003000461a8543035201540ba8a8b052a363c0d38c3f18ee09bc0fc842b0b1e31f430c8c74852b05d40d480551c690006215852308c20e0462d84ff06d206a40fe8dc118f60d9c01980c7021619c42168001080e103407f8c790456090c62881b10ca60a52085c1a91b8231ec0fe842b0a4605c427f8de118a230fc05980b7166e2c040148671085a0d1437387230d3e1d5c0ce84d903e207cc313810a868b06a40638033085613fc19683448ce306a402a8df286cf10ac291817108c20e0462d836916de13ec37387230d3e0d9c0ce80490b9d0d9e19b81a900aa11841c08c5b06d20cb46e08c7b0856148c5b78715085a0d9c29d8c7703e6173e3388b368337148c0b88da70335118612984611bda30d2230c3690702316c0fe846116de094c0d4857780aa3692230c1a91b8231ec1b4838118b610ac27f832d066e015420784fb0dce1b84391875f0e661c3c230842d0b9e0d9c712853b0aee31da338c0b3187d07f62158523035204ec09f8b6f18a206c46bd41a9977a19fc0d441ef80ae05d40fe81a6835319f433881a883d307a416181ee8cfb2ef433e867f808e2cdc0d4817500ae013c63285430cfe069a33ecbbd1cda2ef40d483cf18f610d40ba80091b1e094c02b8543034e07c43778b37187e02dc5808079021a02a433e87410ce51bbe0d4867f83fa30fa20cc3811b5106a65de8e6d0dde2ef461a804d0856148c0b8841918f610d4086867d0cfe1d04368869d0eb206740d484d88ddf2ef461a825d18f6106620c86ee868b0d146ef84071c5e31e2377cbbd186a0134004842b18a21c4c0d8825506d2384c34e87410cfa04cc08683370ddd1c4e5de8009066e10ac62881330ce230d40b885230362095470586a10da21c5c39e8dd30a92316c27c8381088e101c23086ef885a10d413e8c7a8ce330fc0ba80090a8601640d381ff18ee363c1298bbd18a204cc3388c7b086a3a3a338c1750012150c02c8d8f066e391a27dc02d1c310ee602c81a38a76) (q (ReplayFast.packedGroup 6 0x1d41e3cd3101662d4c1b48381070e34dc1e3843c883b1074329c0bd1a61107620e8d3701662d4c1e58d290aa7016470f441d81662d4c1be841d079634a220ec3d901662d4c20e843d994605b41e68d38883b016420e8381078d10760c981051c5233fc13d871c878f34c468c83c719aa13fc29185490e6e36441bc80b71629106e0178e8b0306101c42e43c7835e06c466a8c8319fe00d46128a8d174e08fc05b80b303162c545a981c7005201e41d283791b2e02321e0c3c108ee0f1a100c2010dcd0d4621986ee83b3013c20d40dd8b6613da004c59f1bbe175432c86e48007002406e8b350006000437e816d165d07160ec8553038907fe2c98c4483e3070c27b400991a200220e2c07d03890026001805700120004001805703fe1d2406ec41d000500266cd8c3c800700240018b2e8013234400440d38a623902054c47b084500260018001187a01641e68d9d0a763112001c0dd01520e1c0018b2d166a002429780dd070e2cd41b48001164a07c4590843301a607ec1ac41f18002037459284c5071a2ccc1c38b3506d201540f880b715e200a41d2867300aa0d44207865286a311946c0834083e3049c09d8b19005a103c232870f0e1a36446ed8ddf1c762cf42fa8b3e80070374054838700062344619400391a2000a069c4c50262118a060c02d00f20e941a84003809205c406e80a9071a0e1c1b4800118b201bc0398069016e2f643a98aff00f200a41d280d31be62eec098800303e2377c346860318d9000e014832d0dbe1b8c372843d0cd636bc23280c10006101c0a680fa8d1b313c5dd8c6f04f6281a0f8cddf0bea31b2069caff00522db43ab840f0116365c1a040a981a602a45968b39166a1d6400480dd06d2000459284c503e22c8409884330dc107ee6d786f083e301540008b25098a03741b481f1166204fc05b8af103f619ce09a86539be62c620fdc1fb167e38ec21886c083f709b46da81210bee2c640608b3d004a053c20881fa83e301540008b25098a03740d8813900e602dc42f8af11be62c6437f814f105902a606980010eb60374069839100021a7c0548732821b126c30e40a9821a012406e836900020f2c3a48bd90ea6194c5dd8131016e2bfc03c868d0ce602a40f886a10ebe2142350c5390b2a3904634468d826236bc231875f0bf6134c4294653806e015405b8df307962bfc03c875317b21d5c5b68135004a05ac34686530ca21c44045846507360e9c203834b0a26145c5b9841119011a7e06980010e66034c08680010e3613141e58c4f036204e442f867b8c92134a086c07301b9034e000805901a6280459640d380b200040698b390b26282459d40d38d3e037402c8369000225c435080b701a627fc02483cd1b3a14fc29d8bbf17ba3224583813104ba10d41bc867b0219034e02c8df301a52a26121842081a7016405b832d009205c41e689ff1b3a14ec5ba8b07005a13ec03c86df0dc610f4335800301a60f8c5444a8d898a04d454446a181ba01641b48001027e050402483cd1b3a14fc29d8b75177e322412e84350d4107ee0fd846492e303741c0805912e20002545c30306492a2672d84fa941314ec6ce469f81ba0e0402c8369000201241e689ff1b3a14fc29d8c8918c21a7c6294a078266096421a887694030f346ce853b186d27fe1e68d9d0a7631fa4f0cd910e6e374a4b8c3cd1b3a14ec630437980520de2468c3cb00011c5e2818e8a83fb2534083893081bb23440fe8b210e2e03745928741166a04c470d8b2091a303743a0871703fa00041e58bbb17b204c4425476582d2253a3b0c0370ebb143414a475b879630ca3acc5230a5e319a3aac2e5063103763a080dd166a07f459084330eaa1c5c0008b25098a282426986cd0df91d563a08717024e07f400080dd16421d6459c46ef88622f02370c3590d831bc46d7846281bb1d0406e8001016e0f2c61e44fd8dde30e206ec4fd03fa000436080dd15e22ccc5908755166a013c21986dd167200043608b3315e20e944ff8b250eba13142848dff14111b76014852106f238c41ac40dd8002037439e84fd0d820f2c5ec87490dba1b34269466f88fa13320b6c05703fd03763a0800109fa049c0fe875b01ba00cc1e5804718b2319c57f8bd90ea61b84014837900f21b7c371866f0cd6194c054808d02da07c40e3830d042e30f206ec00103fa13f43a0875b079631646338aff17b22db401483791b2603723afc433086a31ba3adc3cb17751c7612a81b112e91a7e27f869e8dbb13144a746c18dba0164360871c89fb07f427e871700021d6c59c850d0ebb1cf459a80011cf61bf23adcb21024e1d543accb35009e10cc29083590de236bc23184c516491d56590805904fa1b2c59f8b2d04ba10d44f082a104f513f627e850d00021cf473d874889fb1d0438b800109fa05043aa86ff079622743abcaff17b2053c5b6475580021c5c01b83cb15fe1d4c3aa86e102b6129c500475595fe2f643a98b6d029e234227ec0010e8213f402b80bf03fe1d2227ec03703fa050c20f80010e821c5c1e58bbb18ce313c6198c6d008e09540d884fd03351d4e2628bd88e930f341e58c6a883f107c6ac474180b236b239ec0590d811ce629b854e8e670f2c633472d950e121a395c25504ae2f02391c3a506851c86284854e8e3f015408e41fd83fa003c02a811d00da) (ReplayFast.packedGroup 6 0x2404644818b127a0b9c1828641064a0a0459882a9054a24c4425892311de086c0b280d902fa227411a84a9151a1af431189130d56156c63b4cff89420b8c480818b127a0b9c6518afb19ab244c32089510aca0fa42bd84b1165a1d8a651c2e70c962a3214ec2e3120232240c5893d0cd20a74326894f091a15941f48c789903084c6b84c778372074214ec2e3120215946c5868305c62404644818b127a0b9c63b829d0c42126c25484a1129e22744a5816512ea212c1518922853b0b8c480818b127a0b9c6c58c8918ee1ae42d4829d1096320424d84a9129e059444e4c8185c62404644818b127a0b9c6408b33129d32260428089190735e444e4b338b521ae46c5818b127a0b8c4808c7705020a744258165113a0c6406882431666248a640c5a90d72362c34182e70c9a1594640889d011212540aa8c77053a212c06a80d7124637444a5429d85020a741518931124623bc10d817d046d31de192830318ee0742640c5650c9a35e404286690b7a252c24884d307b231e2635c2f30c45319611c86a98ce21aa2599cd8b0d7231920c5cc6b129e059c59982e3031531fe179815c831724044a788ef113a049c2548d791abe026c04a822b02fa25240c583e918fb0fd40004c7b8bf6111263cc393076131ae24d8c6a98ef06e44894c6b8c920b8c48084d307b20fc44a4856507862544630c4bb099d2cce171830d1666212c0b4894f109612741798c6112020b5c635863f12a231d617c8c5a98d7212c31089ff0b7a31a64a68c67889e252a632c1d1057208e2630c291124631763248afe8ecb144472143c385f215e425b876285c70b8c18683c31666212c5dd876498b70c443698d4d174d2ef60cf8df88c5b0be431643c385c61f343e483c3129e059c5de43c3878625445ecc4bb0c86126c26743c38f9a1f241e18bbd913a03a6177809902b203ac07443c385c60be43098167129e2e9c3b584b709362ef41e18948977b051424a83930aaa19245ec89ff0b7a25341fc894a974f12dc5de42e3927a2e9c44e82e3129e05944258c3f842a1c26154839f8c960ca2171cc3f12a22e9c44e893d05c6193424d8a070c46244c596857b0ae2252424a864d093618842d48613028a16fc59889ff0b7a248c498894d12960b7425a83f90ba2036c31887670d061c242968155073e105261fc93d166f0c141718215166d2e9e49e8c3f093a128c4a7894b174e314622c884a987f0b8c3af4ba78f921f3407482e301d602640ac40e985de02640ac80e101d21d7c23b8067004637bc5d380b3010530de1f884990999024604b8090986b0a3c18840918122008a619c21f04950f0e1f8809d0ae20f0a612c5131cd52f6e2bc876297b30bc4324849b0c412f561c983aa978303cc2124bbf897618fc267453d8a7a06925ddc2ef17752ef62bc862e977712743af4ba7813205640f581e501d214540c84b71860a12ec19285f70c6d281e171820f140d2dbe1ff844096cf02646bc466f893627fa1eac39307a90f0e33783c296a703cc1254b3f80ba008a59ec57b0ec52cee1548328967302740f54b378c8a0c9a3b1c7630c5d0a7e180829f06412cce44e893d02c6212a15ec21b032a0af435a81f495e3184c2e8821b15e12cc6180829f06492cb617f8912964b24f4590c2e715191c1e38383d2963312dc1c9834e962b15fc317455781aa05421a7c62f0e0e0f52040c1eb0102155c1a74b0787fe1082235c46b07612c0e07b831896030a941944aff8b7e1882454c08911512bee2de862095e31b3c3184a8d8426281e18183268eab12743aa4a018ba218b24ffc4b9099d22a619f897511520eba4bac2db092202244b8c0db02a9234624b84ce915319f4343453f8a7e39fa42ec34f090d1d7e04c815e8eb710943acc4210083010433b475786020a5c6a54753893a361a14ec301053a0c921e3c40f08ca36bc01686e5078d1d3e09d8df28e9304dc207802d1b063a2a39ec50f0e6700d40c747238e3a0e1c08b80748e3b0e1c39e422980b63542064c0c904511c6e25d86368e2f104c38b4711885a0492100c05d040113be291854889d313a4277470f8a32063230cc50d1c99146e28d86188a0b00fc282441b8a0e106a2d1c5a30451174e01c85d2848b00fc28c8245032110ee21d8d9c86cb146c021834a80ff01fc1b24619808639aa20fc041083d15661d8867d0c311416287823f0321060e1178505030514a62838722872b0e542ac41998a52066237ec27b04aa25d2377c5350a9d1ba61b4854e8dcf013412a8e888dc3087c18382788d8311cc22146a185d235b234fc0f31a9d19b608880ce8cc3015409f80748caf00d402b80de887b143c0c74025804a335220ec47b099908b60178507078e08b4374866103050f1e2078e8a82d710cc1b8835881bf14dc2878e49034e0644351818e8183146c0c74025817a02cc5a98d31087a10745d380b316a602f405b8d31184a2c5409a814f098a0f2c69483c7004a19b432b816a804b10745d380b7162a00940598b5300f230940a780bd1a62037c060808b1a320e6c01b810b0ec20d346418d37073206bc454468d8866042233ac12d0ce7076421986538cea1bc21b1c3630a021d3a06fc6730ca5002e016832d0186002c06f467386d20df41b88d3718e634a220ec0b316a600cc20e8bd5027619cc69480bd079634c2339c055017a)))) (q (q (ReplayFast.packedGroup 6 0x3792026c6e9156e01345578a1d074e0b441628197018a05cc0ba81e515022a6401385010366148c27d87f10a921fb439b8735011236441b3834315660e0455840c5809a0f1455780c514d10f163748ab7074e0f140cbc37b1b123702062c1390292052c039877700de008a057c40f0f4901363748ab7143a0e9c0a48147029601340578dc1018a2afc09f8a57032e29a41e781411532291c0a784fb00460cdc3d38433156513ee0a381730f3a066e0d78a80832f1ba455b804d074e02bc6e0813f029211fc241814b1afe11040118a6902e60b1416881e509e613941d3818b07020e143fa40c5956e05240a3847f0906052c2e680c5027a291c534814f0542049421f8337004605cc0ba8a81153206bc3ce40c5956e05240a58a57032e008c0b9817515022a6428081af0189065e0938335066e2ac4559804f0ca605042078a46815f01343748ab708fe120c6d38a9904d602bc221819706d20dd43658ab2832f01c41e240af829211fc2418269024a3a0421f404d8dd22adc1d38149009a047408d825304d209b454c8abf015e36ac3fc8d8309f62b02057c48308fe10fc19b8abf0a4610b40a4814b1b82008c0b98a810a0206bc0cd8dbb009206d451780af032d01360a4814b14ae365c3bc8335009a008c0ba8a988ef3052423c848302962ac434c8a470846103c09687910f1e008a34cc149028e11e424180fb151203e2026ca57009a1ba455b83a71b2e37040a4814b066a1b140118a810a0206bc3e4877907021a645594dc186d20dec1be8ab1156a36d628989fc9b2f1ba455b8d971532369e6d38dab86f636226d3c7f90a46360c2a484fb89f61cda3fcc1af0ff1365e6cb8ab30a8611fc241826b088636726cbca57156e14841ba81d90dda13ee6c8803700662ac427d8a469b27139c2b94d8389fe1404558804315012b0628f8548957b06140f249fd876a0a523fac48508f21fd2374ca1d074e12140a48479029627f43748023066a2ac46c18ab5077e0e9419a8ab108f2120c5608615157a108420688209b0727f46c383a70a12360a3fac3bf0ae51ba64fe8d87074e14243748ab3070e153a374c9fd1b0e0e9c28486e9143a05cc540802702ea2a6416282d103ca27f41d3850906ce1b7c3fa81ad155e364c5588ddf0c062af26c9c47909060e343018e6b1c5210923fac485028e11e43f6879d0fe202241c6838f077e1fd21b3c175153201442978173150205242c68ddb03b238ec1ac8a57157e10b4092826d04a62abc0d683669b0f05240a58e548bb317646c385a6940b0f4451749fd806e0e9c5588033148e287423c8483081e108c5028ab51bae0e941bb806f13f92816284847f09060e3c2a785350a662acc55f843f06da10c45024d8f8b7a10921e2c18b14d10e9e1d383c51b1300dc55843c5943a2ae41d383c503961fe601a8a80878b11e4242833d078a287455c82c505a207ac1d48902874f0b1416881eb090a052423c814b157228746c78a8103960e9c6c483c4874f2a040e5814902961fe41d383a9156a2ac419a802309ca0e2c14a4d8f858a0b440f58d8d8292052c0c7817309c6008a3fcc14902961fe43fd80229b130cd43d980229b0f17fc31b4d83871e153a329c4310ca638ea0a9c08902a535fe19d8337088135ee24785569ae335e401c8cfe9ad712c43098145091e14b26b1c1c10411357e2468c788b8f16e42e384f683a7363426341cf83a60abc0e74d5b8962251a6acc4a30c9216f46a8c2f30c4131ae2548c6a99ff12a467f4d4b85ae31da1ccc4a91ab9082e2f084bd0c6d081e10582c9040d03b6076839882b30bac0ac4d3987f2173a1e1c565078534de2b28d3187be0f0a694c30b0c71346604d8d7899ff0bcc18c415b8136056a2d2c49b0b4915062a081a499ab0aa45b8c64b0649191e32382e709362dc43104c898552193c1924c8385ce188a640c64f099d314e0dc856501120742628c1b9032a07d2599c3050c820c92596c30304260c820acc0eb02b12c961f4876295e314540c74a8b82fa0a14629494d860632022d2c64d0c4503262d280c88d7b1b2435281cc8d530a94192463185b6086c142817d046a1aa40e9418d8a2a0632171c5e30c6d08de0be81cd057208da14ec2fd174d062e1718901053a0b7c44e82db124612a40c5893d1abe25344a786310d7a252415282e706520c841818cd4929b0b9c3268afe8d7b0b8c480829d05be227416d89230952062c49e82e71abe18c44a4821319aa2bfa14ec18b127a192c14e46b3831a146428a86248c63062c49e8165113a11a604d8d88853b11a44a7829d031624f417384a50c4216f459885bf129624c4491821b0d66254417e84590c62212c48982a915151ace182832505523142318c2e3120206e4234894f053a062c49e82e70656156c25286210c2612c42bd862f0ece2ccc2308085028a320a234c29d031624f4173832b094a18842ad82e312021f343e4846912a22c944898b2d037215fc59889ff0b7e24c44a68923096a17445788631028a1d9c44e8d8b1b12021463b429d831624f417387cd0f92252414e87670d66253c234864d0936254459889ff1262253425a85d1164a18c64898b2d0afe18c2359c6bd12a233fc4a5829d0d66062c49e82e705c624043258b3112620bf422c884b05520c941818913037223bc0ca857b03e91af667f894b05c6) (q (ReplayFast.packedGroup 6 0x4a454780bd00020aac2a8831f0a760df40c583810b0a2a143138e5906f10c7e23f8483087d0aae54a8a8f0b260002004c0090016014c02b805900aa28a452a8a5b035e297c3c7827d87a22982004c24f001611fc241812904fa0aac18f826d001210fa1b3c36900de287c5168573042a25a43d440098016093c094827d05560c7c134826d016e04b4004836700ea062c05e803710720ddc5274367835e2894242847f08f20e141c083bf099a20e452783a5098a255a004c253085a286c5528aad004e147c1b9836906b60e041b38a9f155200242a88585155618040d54373831602f41be8aa286cf0e142c98aa2863f11fc2418a5f035e28ec52a42ab829211fc241811b14be06bc52a826b1bda112213ec149023a297c0d78a551b3605d43fc8a5902da298452d836f03160aac0f7827c855701bc6c3427d87a228a2094c1490bfa04a408e860514c5093e096800b0292294402a811d023609b41348a6502522872096c035144d04a623f8483008a08fc21f404588fe120c1c3843e8017002c02284e709c204a4006803700de062c2a78da91b2d04a6005800d006201340198035006e02f42428479077e0b141678483142e29945368a4114e20e9453d8615049e10a46f08a76808b002c0968485006e11e40188033001a013402280bd077e00d408282c508fe0b2c167848314420c7c30a824f00de0aac2fd827f08861b2c0cb4045801a00c40268045017a11fc23c84cc808b0034018804d006600dc242847900de062c05e83bf026209f45268129028e0114511427d90a60f94426423f8a121bba0cbc47f090604142208479084629bc53683bd148104b6005800d006201340198035006e02f403780b3042a0844096823f020a0b2c16786030bee16fc0cb82aa847f041416282cb08f20b3c1278621055617ec302819784fe150c6dd8d97031629c45378a1714da013c21986dc825b002c0198035006e003408282c505960b3c0d38721025a144412782ab04fe17a413e8aa7111104b60088013058a11e4167848309ee16cc31085fb0b4d002e0828485058a11e4005812d047e02cc1b98075016e361c50f81970fe20efc516857304220d9c0a581491b0e11e40d38a2b004611fc266879f143a2992515c3371c8228aa516c149029636323f8c47f08f2120c1c687f907021104266817500061e7c50e4197820a11fc2418213042a0c7c0d381971442375c1c084410006390441c8dc10fe1288616284790ae614443104a1f8292052c27884f30045065e1628479032d1de63bc88390fe20f2c5438aa08fe328dc0d78a2c8ef311fc2428479090600043f8872c86e7016402b823f016604b4005848508fe11e424180690ef2287c000872d14ca2a3c1b9818a943f20e450e818b1b9635fc0d783731541287653381af14e520e655181af15c11de623f84790f1e18142668ae5143a04c42628852847f04b400588390ef204b4005883900ea1fe40ba823e9073014c02b805903361e3c55a8dc1145d08fe1c6819b956e066c54c412d80161454513812d031d05c629c8588825b078c6f1804c801727f405c80bd009a01a402b8059025a14540c8823f001504b6162847906ce29a40c58ab71532293c1b78a86801702e405e804d00b2015c03480b513fa0a0423c84830a2a09040c88429001501160a7882a80170134022810508fe120c220888902e208ac0968a33159a292c5108079001504b60968a491b122902096c433028e04b41de8a1f10712a9e2418479084611fc08284411472293c1de8a8795ae06bc5434a4f950a06bc5684a39949e06bc5214a2783be2bc2444c48308f2108c23f810508822a8454f8a45077b10cc207812d11110e9e1d38ae3017a2ae21d3caa7147237541de83a7144e00f41c080591ba12a460a4814b02ea019401143bd95220f6423c8485077a0e9c51382d1058a051c0a58031016e079c0504aa7874e02c45134a91874e289c05883a7144e052c01d8149152205cc0118337154d2a4602c8ad900a62a42553cdd514712a461e58a38874f2a4451c808500a602cc1d347ed8292052c3f64a918292052c6e98aa7079a0f2c5758ad9066e14ec02c8da9070e2b9c037802302e62a446f2c1af0f593786119841313a5374e0428057074e05b46e94dd587962b626e9c3cd15d537466c38da89b9f27f402c8d969b9728dc1b98a32946b370451a47a98292052c0c5806f00e6008c3cfc1470edf372c3cf876f02d21ea26e5c7c3148f058c3b9496992d2291c3e3475180ca1d426e1c6ab0dad37061e683cb15b528ee1358442946b121423f8479090628d451d83c9146536ee51b8d7f15c11e3e00b80190a621e3a6d5c5e1087d369e0c58d979b4e0dec6cb4da7959a0dd45684d9786da2b5a6c6c4e309ca008a4fec513006e0e2c4fe4a1f943e2b0c536814f047e29226c4c36d0315360e32583269aff0f2c56b4ac1806a363255fc5370e412a26039854e945725a43e38a2b148f058c3bb4a2b94e2287653783c914e925a60a3879a8ff305240a58335006e008a3fac63d0c411fc61e58a2a8fdb05cc01a80228f631ec401147c9845e25a23d3c5b30c411e762d985a68f2317f4221478f8a120b3c241855109ee180c2fe85a68c3314d430c46e995522a841e88a2c89f7371c6a143cf881e194a1e2c57309ce153a1b3c605032f180c31040c58aa2) (ReplayFast.packedGroup 6 0xb742ab404f809e05aa013c0270a5110a616f815285970bf416541e385da078a212c2e71665106e016871687cb14ec21d43cf80aa1d3a1dec2ef0ebd0e9e2518b0281830cdc5484043808603021c4c2e70b490dce2548d5086cf0e343b04353891a0d161f484c682a712540a9434389620f8c5ed431f82161bac0f242cf85da03cc2e4824a859712d450041238976048a155c09902b1096e6a6862f0c5611bc12d86c884ff0a2418b415d85d6057213ec2fd126109ae17c8b3c849f0e4c2488470847f17145e041e38b7e187a03dc205041201ec59f41b18bc2182a0d3c4a702bd066e2b8832a832f177c72741578072055c72285d282e33644349841a825f00bc2838e8a82430154063813b024104a60ec8e2d0dcd013609483a70336013402c8197067a365c0978170832f0e9c0cd804d00b2065c4fe8ab0832f2ad41d3837106fa28cc56b812f079a2b6a026c369032e01346c380b90dd636a40d38ad506ee2b320d3c36d06e22b3a0cdc0090336065c0a4814b0f5a1ec20cdc06911dd05c602c8170832f0034018804c82e32acc55d8053140904be00b80190a12154429884f70b0a11fc16582cf0906176208ec3891b6904260b3882a808b13fc1a1400980120e9a005c65f0b5d002600581090316002455f817500ae1fe46aa8d968013002c084818b023a0114096800904d609f411f812f15420dc41b68aa313fa2a7a097c47f008a04b408e800904d609f4084823f0016062c2428479090606b4396837106da00044fe8a8482130474022812d0016002423f8479021209ac13e838f071a13342428479016e01cc03483bf06cd0426022805706d2002c097847f08f202f4084412f801205c208ec0450016002408e816d159604bc0cb818b03362b1405e83c9158d066e19b806f1521065e564805702ea1fe41bd8ac282e3015c1628b2d00de361c0d3412f82da142429b81f90a9e28c41c783871b822b1a08ec009023a28c4094c053049d04760048045025a09ac5648509001611fc23c80bd025239ec08e836900d208540844129958e0f34565411d816e02f42848e7b1cee0e346eb4045823a019c08e805900ae014c0048171008a28bc5578ab307a22aa40d88ae8808b047402c805302e200240228a31158a0f44565404588fe011408e8059090604a41c787210a661124005812f031505c62a8800b0596047402982d100ae080c02c804508fe120c2c481710a6211240cb80690315065e08e812913fa0164004812f15922b141b78ac2825f047402c8057008a002c559827f06ae04bc42841298596047402982d100ae080c02c800d017e04a40cd8ab501a628d2094c51503c6063a08ec00b05960024162832108fe11e40268031023a01d41b480b90213133408487a8823b01340188a2d1b0e04a40a4814b023a008c0ba8a8903350476026800b059600241628321066e02e4039818b15660d5c23c81091c0e1f7a022c00b0292052c02a804d006204a4022819b02ea3a4c3fc8023066e065c19b8055029211fc241843f0239065e0398da6808b015402680310292065c08e811b00ea17a4022419780aa01340188a2d1b0e2a22084c1470f8e1e6c0b387e4801729a4084819700aa052400581751d2614dc0b687f914f239243908a7514da14941298369070e0114537811d0e9e10c40938e371481065e0848a69032e0024155800b8016299a155c12d006605241628147059611e4167848302ea015c29b87f91c9209e42fa8249084204020cbc009021229440058a6702ea015c29b87f90e420e1c0a181968017002453581ad001509fe52a81ad14ae04b4529427d951e06b4552426b84d606cc0d88a7e84d72a0c0d78a9c821300245358a730366002e532812d14d1002623f84830012049c0a0813f001604240ba826b0ff2110c13e80730d96365c0c58a5114de29045368a79009e0f3a13ec53705423922084c009027e11fc241810904fa1e4438e427d8016042419b87ed001209fc0cd82ab04fa01cc05e818b06ee0dec57042ab8016002409f814108fe11e42418513006e0e042238d87084a0d142fb844284fb293c54f410980160424127c0b101660132084c00b00120424039806d1b0e1c82084c00b001204fc0a08127049e0da4038827d13fa0424513812900990426242847f08f2120c1558a53151e1cb45218a7f018610cc29181088557120c23c842308fe11041558aa514aa2a84522852101861a32155ca87147206bc5278a5f081e10cc4ad427d8292052c1c886c50ef1093e004827f027e11fc2418441001605240a5824f0316365c4fe86c500062a1c1b888388017002409f806b00a6015c02c800b04fe09f40c5427f94d228740968a6484fb002409f806b00a6015c02c800b001a050423c84831b9e365c3bc8c2504821092127ca67154a2a841ba818a801711fc241844105a20b2c167878f0bfa083413f800b0dd2093c5198add15b607cc12e84351351093e165847f0c76093c576825d087224da127c3d1147a10cc12e89a90afe2792005ca2904fa296a004c00b0012093c02a8a56849f00240058149009a00c403a8d87017204a4127838d0d320aac08e811b04da0112155c48308f2108c23f84cd14a2297452c8a3f098a222a127c19b06a6295a094c1e3158100260058149025a093c0048a5300aa047408d826d016e10b41298a971432))) (q (ReplayFast.packedGroup 6 0x318a57dc2e70c3d2bc6324837295db19343104aeb892e353a574c2e70c9a0c9a573c21f05322d4a572c64b19052b2e2df8aca95c7156c1a14a9185060c42539c64b14e51d8618586348d9f05f400043958ad20e5221dc61303721b3c238405d80ba196a0f0c2f103c10f961788a9085a30bfc3b042c585ba10ea031c06307c90af6168804d0ab60b140f5420585f60af203dc20500f508de16d823680b7016c6f946bb865a1aea3cdc79b02ca1dda570c8a702ca215256ec83f02ca224256dc5e9087d26b617c82f705ea26b256cc84702ca226256bc1171ce52abe55787c28f230a9c3c8466d81c619b256ac4b1095a258a568c727098d17de4a1844b12810eee1dd85f6959f3a4c21f4987930e25fc2258980930f115c2288986959b0b646e44acb85da1892553caa70ed52b2616382bf04912b1e25882f91b912b166e3831693eb05cc4fa4ac389521892560c2f9000d2aee1708dea81ef0bac07b4ab9823611024fac17703cd19b6202866c86c3042c13783610a2e093246fc50b0a1e092243ec8df08b220f243dc87d10f6114c4fa487d88b2112c43e4ab5891a122c41045c785da171c3124ab391fe10a444d466d844219b2558c8ed02ce2242557c1670f2d2ab63418428955724fc0b3889e821304244248165113504260b481088a27144c13745f78a2617da13ac05b00ba09d2554c1ad17ad2a9e34884c6834f026c0d3426185ea0982473c8e70512243a552c4a307792a8e2148d6914091a9e63b86a708e129262508a4895430be44b24153811215940a94a9f961a053c5c9476586e61d946354a9d8a2215ca53bc2fd05b6184c53b4a998af631420c6c043031a380c1e04a4f88f2293c00449df82fa312a4e5c17d1395044e089819f04f525ee28485110c11041e083893892ef128c0af4107820e214a4b9c9df12ee25cc141897a952f06b40004a9581ae2762548c56f0b76187a387c70f031a18724b8c55b04d5124e16e849312e12a3e0a288a4950f12842104a858ece0fe429647f18fe20c42541c33f1a2d1b6e36d82ca8ea30a140ca87510a7a327246ec0d511b929fe0be8be094f71c3c0c6861e853f0b9c14f4a778af606e415e4a75843628d2539c2e714ad29c60f98c9694df0b5411c4a6d934e0a0c4d54a6b8da635345184a6983720b6c2304287850e08e2533ccff1ae203fa0cdc2f103351e9e17887a694cb0bc41694a3585ba28d2531cbf517ee163c5f94a35946a28e2530c5e11c4117be2f78e208bb30be42ec4a5f8b7a012a52ec2d51a8d237606c88dc94b735a451c4a5985223a0c0b54a5789422bea522c2b90432291252ac5790afa270251ac0db1469294e112827893cf0bd417c89e6949b12945264a518b7a182a527c55b190529362b685bb0c390376252832b0c4215a42b680dc949716f43084a498b7a18720a9cc770d56054a522c2771487064c0fa4a4183ca145451d4a3f833e080a51ec22505a528ee01a81908ea315ec68345c18bd2045c4418751088916d62e085b50bcd28e616e849301b6054251bc2f50625276e16589da93bf28dc4e1828f13bd28de1428289139528d66be82389457087c2df8a2a864b0bb457f403b807600e4123424385da090c19245b1860616b617682a516e1135e2d884d70b5928ce181844894630be45d34a2f85ae07322f3c5810bcd074616b81d0945b003407d4a2b85da28043124a29849600fc1244a279402187a512c2ed0b921284312418f831e00d412347b18f62277c43f828d12f5288e1468bae820f041c4b04a21868e367a2ecc5d90c5d08160bb8175040914666568c3903962c220c7c2470a32063a50fc3ff093e0d1c2104a1d893e353a50dc4a50feb0bb42df87f48487090c1b94a198b7e18f41b94a17880a121a502c2d706290b8e18482e28a33091c28c824a9403092428a86dc93cb00cc07d425b85fe1ac412d49a98cca1daa4b4c1b31921090e1218cfe9113124c444434f896e0d3a0f0c4a91af20784312488b89260b64444c0d702a11b9e0898bbc8b6f0a4c47a403d86960d9401e81e48807100c2ed85b70dcd20e62bc8c2a84eb087c13a480397c62c9c0f98bf6878f141c1e3480180ae3922346c30b0d191fe62068ce881ef128c07b47f18da635343b041a98a8206a46d9806108891fb616c8d468f631ec4149828b12ed1ec643c828910bd1ea616c82d711651e7e25a84708f231714079c0f304991e3e73b86108d1b160c2c0868c8ef318f42f18e050c411d8625b8b148bb317643b6435d822a0d7422246c582f21b122e1c2e9030e170c124425b84b607d23afc149044235823a7cd4b0d571aac343472d8b3e002a38bcd6906291bbe26f8e628dd706541448c8c83e30b3416182d103e11ba627284e3059a0b0c0e0824b049200fc07180228dcf088c2d346998a9a1a62005c00b08351b76124824b0d9700fc0c746c99002200c27b412b8bc204aa362c22100451a662e1860c8d1b0ba46b08d6f044613da0f8cd6f03e20b4a32fc2f5127118ee01d843c8c570bdc17a89aa8bef00f41a540f781ee05822f3c58309ed176633383128ba715d42cc43a785d60e9a2d7c0f3084d16961a384268aaf0a4c18b45298bba179c27b45258762147e34786ac890b0bfc59e40078c26001a241c38f0e7104a6297812888e30bfc58a444985ce3352223c3dd1abd10ee0b28d7a82d7) (q (ReplayFast.packedGroup 6 0x4c3e3401989c61f344cc84eb0fbe1614057801908e60ef43928d4d146200821dec4eb139102be3ef84c1097e27ac1de87ea80431f7c4cc88270f2a1c9c34180af0042222c3d540af8e4e1a0c3928d4d150e122405787aa877b0f8c2bc8770804300841de84a714cd13ae55a84890f49138e00989c712f21f92253c4f109c62bb2244c3ef094d0efe16c896a87670f2460e4013877e0ecc00989c70fca268c3bb8aa50fb10efe1d9897f16190ece5b98489138e1f945878585098e1c943818d4d002613ac54387eb0fa611c43dc83b301460efa244c013138e1f94244848f091a0ef454387a2877f15e41ea433b8c96066a14bc2971b6d0cde2588470845f0bfc1174335969229c466d42ad8606083c6ba415197d230a40f98b2a81f703440a8401d8c821682009c33b077e271c3f2879b14e6271c3f283bf066e004c1f7801c815f222415682df174e2012050c2df111100764bf878a80270cec1df89c70fca263c009801d014213c42718573004203ec19a877f0f1a2d7c0578c0c8f1b13c427185730efe2d7c57b878d01121ffa3bfc77f08b215943ff477f8aca1dfa3fdc64b03c50cee27884e309520cec2548ae5133e0cda3ecc4590fb113f627e881b035a25a221dc14505be0f0617f843a877f0cdc05e870886730c1431a4337938a01cc3fd8337138e1f94234879a866f271c3f283e30ff60ce427583371826306c1e880b116510ce619c8335077e2c441e047fb938a0cd419b839116e61cf400084f109c615cc3258013066a00746358d33014220843fd8b12972715942424b73938e0f8c3f247fb83961fea40dcc8d035e32aa3c5c81b08b21e2a3b8c77115812dc607f816096a70bf40034b178c823652253c339066a129a588c4f109c612942b9415385be054a2c2c4b10fd513ae27884eb161e1612575c64b1661129e2538aea961f271c3ef87e492f31ddc0b487c68fbf27844bc87de961b01cc0c547a5891e122c3d24b058c7a066a3efc77708a61f7a581c67d0e512bfe1ab83d2955b2ab4393477182d2059c3b84afb8b7e192c1b94aed8ae62b2a2d7c5c50b5d2b9e0d38b6715cd2bae04d83be95732d9c2b9499787be31e219dc57315c903de04d80f680330cdc01080190676265c55c4ae78ae631aa0adc4a702b52b6e176824a950f0ce419a8571013a36124f8c4a1084527ae0a384a91acd27a66b481509043345c1d48b128f1b1e3406b80890efd1e3641080d70f19278603989c493a70a3c18b49cd938e1f924e5c6d90d2227261f184c68c5b12c431649c78c92271c26943c797320f1c67349c787e627164bf87cc931b331461e81cb161525fe4e3897f017a27141ba89c7066a263465c49c5938e0cdc19a89c5017a32d24e2c9c712ff0da44bf89c4938f271c1bb837b06da0da419b897f017a34824e3c37b06da0cdc4c68cc2938b0cdc19a89c51a1a0df468549c586ea0dc468849a38f361f924ccc5bd1331267e1db8d7893330cd419d8a8692f312f44bc4997866e0cec56d498f904211643c6498d86d225fe27584e30a9d25f632c852a92f30cdc19d8daa864f0b84193496b85f20c4a127c68b049d22fe26f8d92903b172457347f98ff22ec421a8c148ff310cc2188bb48e9b0f2c595473f956223d22d5c49b0b551b7e4f08dde8d2f1b7c6ed8e3a8ce704dc21886970ca518ee09986728243094c21681208017167c00545fd8af226d22fac10910a617564a28163114916ae1738aec8acf145c575452b886214ac2ea400b8462002a117c57b000d055e0ab822e89f30bb424d8c5c825306b409444db80aa00cc40e44d783ba18ea117c5330a9d060e2978de882ff08bc0bf81570a1a17e426b80bd0305135e1bb83711a1d060e68b836d1a4905fe117817f02ae143428785fd0bea17e457f8cbf06da33cc0c18d2c845f14cc2a68e7e830700bc206822f09ae060a1d1ccaf081a329a0bfc15715f61434284850f0a9a17f42fa85f918d6078c52483e5149a187424d817f0746136c22b84f9051e273227cc8c313aa02241f3833f0aca2c4468980bb1975136e26d88bf13a602241f38565162e34cc05d8cd689b70a3c0be8c5687470e8c45789a3131e059c1478c0687470e8c22b899e87470e8c147845713250e8e19f83e707ea33820bfc17f1332115c4cd417f82fe27244f8817d0aca32120bfc17f0aca271c4f9817d07d631f20bfc17f067e115c4f9417f98be115c4e5415795f61424287854d0bea17e40bf897918d6078c52483e50c3e293446389c513d6265c4f480db02fa02242b28b7302ae2c120bfc50d0a1215342fa85f902fe29241f28a4d12fe25ac581897c82ff17e42fa85fd0a9a1424286898d051e1fe42fc85f50bfa153428785090a1a26341478c570bf217d42a685090a1a2634147817f02fa1434284850f09f217f42fa85f91a1233a46808cb31d161b8c372873f0e9a16ac26d856707520e8c58680bb161d27360be8c55081a31324c6c1e314920f9452689cf131a2734581c56516051c5e6a081670e2d2cfe3418b3d8e4e350a599c49913fd1fe63fc8d08954f2a9c31641d383a6350252dca5b061d2c9e1e88ce492ef0b944bb4b1589722dba581cb031a752c360008d35045e33da584c0bd065128b600a8a2c9607103468d4695892e2c0a26bc69509ad2bee2fa85090bf22bea581c42108f6133a57fcc7106da) (ReplayFast.packedGroup 6 0x19546f6873709de2fa21c2c17118420dd41be8c15183a27f41dc8385004927de05e8c1c93eb2fe4096802502e227ae61089e113d3165460e49e1817a2fe24e6ce23182927261e88c14938f30542a1c3cb183905c630c8c15071a14340b88e7b185105c61e483d1183a02d459541218a5e01440b8869b0dda3a240908182870b163c61441ef8a8a07bc05e839083df0e1460e81ef17d206bc5ef812d0b2a00920f7c16d0a8630a40f783cd1655142e1798ac28a13142c284861c8407052404882bc815f0c1c1608225044e0244057419f860e06ec101819f05e2271c04881491479271e178830703760af46dc80ae933312f42f0863d061618da2f7c4bd022e17ba4bfc2f11331220e1508882911712844bf430182c6222a14bc301052d26fe24b8b06903b0bb440e41f1859207c2287c50f14750ee61c283b885630ac4522425b8c26096a468c2fb1531040e25e82e7060a007632081030039208631e8a568fcb0c14322820a8b5f100421140438f22010c2d7463f8c7e1f92408c2f10ae22ce2403c17702f20bc44fa855b009a0b4c2c3c5870f591dbe46887c28b0f0afc18d8587138a267c26a876f17f5135627684e5151205d426a8c97035e334a2c3c2bf09e613942c3880709522d9c0d385730c021892403c58706361f360ba8173133e18141e38dd88b0f0c6c0ba817309fa17fc4cf8587078e20822c3c4a916ce1f3218dc64b05ce05dc0bc831b137e0b4a18dc7ad164213cc27683050b0e0c040ba831b100e20440ca857d19490c6e27984ed060a161c0ba81730f6a15ec6458ca519b606b418d8d06938b13cc2728ae6933305dc0b989988fd716fc02547638fd61d8a4dfca4f0f591c5e16c871693471a0c3938352933f13e407c49998ae207b24c7cac506a525e62478d428b830a842e048d1948e1e5a40dc57d18051fbe05e84d28d3f206c57b869f15e51f3627984e505e618940d385728f7b1dcc0b487e08f770b64741888a83e707cc62246d1896218ba23fc63f06e5007e3ed83010f760afc0bc8173054a092400f86d102ea01c42f98328803f0a940ba8017003e05cc08d847f167501c63de87cd00e22f123e6c25d0f9a32323deccb10f9a2f22368c7db0f760c043f782bf02ea05e40b982a504921b4427e447f8bfe11fa3ddc7db06061ed43d987bb06021ef43d6817502e606540be8c308fb705dc0bc82e705a611e43f5804c89ab05cc625447f89fa1eb21e3caaf0fc10ede03a835187e61352138c2f914d630d2091c64f023b0aa44bc4101892e2efa07cc649093603e41798c6b09a6057c1db864918d613cc2728ab881f30404324849b13fe03e43b987d5089e1f6a080c0170c92126c4ff84ed099e367423f84d3177e048c3dd84c102ee007c27a817902e61f6c3f3827105a60bc43d9810105421eb43de81250be205f42e8835118dd040632487bb0246134c0088101149216f4525811d0d2904063cb8011003e1f5408088d084e31f6c3cb81270022007c0b982bf14ae188431187d50202036c4c782a102862e445b5827113fa10c41ab83c6931f1f9c3ed84ed02ea13d40b987bd131e17c42e8860316f22e946f28b8282470a043dd8123133e2664324849b060227fc4c7499f93320b9c64449998f860a3c3d641238c92048c32387bd05061f0a4c7c4ed0022005c00f84f5024a17c40a18a510201220e08b88828ed71dac5d340f98c92126c008801f0b7a356407c82288cdf1924337497f8b7a353a4bccb0909a925ae16e816314b125a625e8a6091a3036c5cd487b87da134a413c14705e635ba410c3d517d9206e5fa869f83962f5a1eac17502e62aa45f1439587be0f52104c5c90d3d031610480c504050a6610f82990495070e0e183948fbf190c3ef45ed897217ae32484ce8207040c31b45158bda17ac27b40af837602bc10882031ada14540f248058ab637121dfc2d913d20efa1d5c4c716060eaa3ffc4a918d60dcc29c8a9c8fd7156c57247e58976126c31b81030c711f7e24e8c608fb30fcc26947d38976162a3e6c25904aa3252038cbc904ae2f0a035c07100d6008a3e3c62108e611e431b8d6f032d1ee60148e8a8f570bb42df8a268a730bc43d383e50c4615ac27b41038a72188c2a881028247178c09147a58aa214ec27b46c78bc61b1a268c49907e21342379c2e71b0508a637988d08027004c11445c78026171a362c0130d89037600980dc8bcf004c2f345b5802616d2346c0130d1907c600981f080f7004c03d41978026065a062c013018914a6009852881cb004c07240f5802603d2048c013012103a600980e88f47004c6f741038026040a27bc01309ed008e00980228f3712f42f086328833016420c43b5806e0d320b8c0c7027600cc0b84041876a01023cac6670f1b0a0c51b478b8a7e11023bfc53710011dde25f89088d4729a436a45fd8afa15e44df42758afa17f201dc013060e06ec10f86a30ebe052c15e803b004609d451f4247859a0b0c12344e389c624220e7c17d039d1c6600980950e311dc600980330046023c07c458590f6161228ac0130a2a0312007c00f1c1916164fb89f9089e21fa278caab12ad13ae2b288b289c7224c0b388fe897f224c0b28840894f0a643704489827e183a1dec2d51869004e4f08012815f06ec108820880430b541488312802725fc00989cc803312ec31940138032))))) (q (q (q (ReplayFast.packedGroup 6 0x123c28588d2833328c42bc87690eda1d1c333859b04fe0f8c4c141978a9624c20c0c181032e20d406d8880832f035406c88ce830322f443880d7139d0116119872c8023004402241798022067a0bbc01104050076008801c82070044081406b802201aa0bac0110f4905ce008851482e3004429c416f80221ffa0b6c0110c7d00ee008803a825f004438c412180221dc2009c011002503e600885c681bb004406e40f58022179a074c0110b6903960088196815f0044294409180220392032c01101e9014e008809080470044074401f802213da00bc0230023005c00f86050021005e4cf87ad02e605d4032801102ee02bc0b6401182de02bc00f817502f2005c13b80110c96014a00bc06502ea1eb40b984fd003e17fc0578ac901f2004418d812107a9004603281750f5a05cc27e801f0bfe05bc0578011002e30e46468cb100ea0e341c383a306d2329c0b8812f00a21a5a0b7c06502ea1eb40b984fd0bf2007a057c06502ea1eb40b980af09fa13b42728a88815f0a9c0bb801f0c0a02bc404801f0c020504032817502e605bc09f8181046617ec1508c311772312412e880c83031eb4032817502e6311c64981af19a105de00f8065063a1f6a057c14119fe0194186801f0f9a1eb200fc17700ca02bc00f8bfa82ef1eb403284d482df1eb4032817502e62da45bd81af1711014e3d6805302de20320b8c7ad00ca05d40b98c3d191e06b4654416f851a1e1a0b6c1211bb104a617f8d5682431ef43e140af80ca02ba00fc065100e007c3b740af8b0e209a046c2eb034d019618d80650f8501e61f18dc880cb01e4057812109e613b44cf87e100ca162418588270f5a1dcc14983170db21a444bc879680cb048403c81290ee60484057899f0fc2019425783e302da1ecc04687ad0f9e0a4c4c7416d85ae3724247848b0f2e1f540a8c2f3104104b624782d909f60c5203cc121015e13b4272863d0f5a2a2403c40af933e04841e3863d015d04a6185817502ee02cc10641218f8604843cb82d9133e1f9c1e38d468243267c0908b670fce13cc27684e509ea1b2468c8d37104504863f382f916ce1ecc1a185651a321f3a086c5bd143d037e15387aa818702243a78428815f0bcc4e2408d813a25fa03cc17502e62f8461181af17d5019617b87b480a70a241498782808f37b456740458c960b9c06e402f894a1892015c53d0a8218ca013c649021900960138c210056303c1bd8bf9004e3084012812d17be011c614816d17d2009c61085230056303c017804500a61b7c61640538c2a30ba023c0271842164c4fb404597f200c4015802703de3082018c031008e3052018c0310fe5009601280bd13d100c60188bdf008a00940968bf8808b009c4f54031804e30840d780310e6e014a018c047182a2fe40158c0f005e009c61081af1b221a4c02281810736071c03287350b1a01e401288bf006230741bc80b715f100c60c983b904a22cac024803080f3009c61081af0056303c0178693030236442b2804480cb009c61080538056303c27f84ee808f2fe40b789f6804f2fe40328b63004e02cc59580471c5202f4061404797f202cc595838f070e271a013c06516c6014c5ef8047004e2fa40158c0f180a06b403c8387182a04a40908bb480f3014c5ef802717d230140d6806516c6011c26d86fd176901960138be900a62f7c023802b181e076460281ad0459014e2a98c150e7a05cc023802717d200ac607807916c614141228053185a10b42228503081a060c02a80c70dda02446c8806480f305c403c85311852154c60a80470056303c207802717d214bc33a8bb5011a301402a80d10e7a143c1748c2d0496140c110821f0e221d22046c553182a00d4330838f076501e62a98c151b7a0e3c0b78c1c80cb1ee457c4053980a009c5f48553182a14bc023802b181e0914616840d0c760f3c5da40478056303c1b4836d18e63052018cbe9185205440cc402d80ca037a013c02b181e014c5b1802d14f2195c5ef803115f202bc595807913c230741d28bf902da30a4013808d0396009455f83871391009e33586e30b22009c0128369157d00c605c80b11656015c60e8031008e387c60a4047976a011c0158c0f14f2195c5ef85070a6e2004129805316c60d541b587f90d7500c601885371002015c3918c1517f20f440b68c2880a7014c216871d079e1fe2029c05303b3181461741718bfe30ba029c17500ae00cc32d805309b6031c1c78387004602ac60e874d1829014e02b865b0a6e200418386e104f2014c1c78387183a30541e58b2b015f07e45fc4053806605d402b853710020894011865b14f2195c5ef802b181e02ac05789cd06aa0db4222898113a205f44ce402b805605c4610402b80560e2c60e8053182a05be1e58b2b01662fe2029c61907023084015c05305021514015841f0c19014e602802b1c52014c02c8b2b182a2fe405e8542818701644e3402b93ea2f7c0158c1502e2308429083850a022fe45b180c3180a05bc33f873b0a9206bc5f4816d1852164c2c78c1d13fa00920b7c1711842148401b8bf903b22ed4330838b01661d3460e40c383660d8a015c9f517be2d8c0b88c2117f200dc1c28381005630140d983630a3a1062015c059016e2be40598b2b00f201d4280802b02de19845da80c3008e19540d787f39c462fa232ac7f30542) (q (ReplayFast.packedGroup 6 0x6b613c87e9097a178413c87e904ba057c101848f035a15d42be8dbf0f6d0a360af82590f8a0b6413c87e904ba0cb419782b7062618f41408adf15a60dfc3074259851a080c3f28a7304b1049612e815f0406123c0a284af02490a3613c87e884df0bc40cd826f0a26145c30f427f84ba18f453e42798406057c247825d06660cc46b58b3c84bb09740af820302ca059c19983310f8a1fa43ba84b11ad61d9c2388a330f6d09760af820302ca059c3e28775060a1122113c2270f39096e2f2860a849717942ed801e833f147c63b415f82be067c3f1416185de02640b0423194d601c20cfc19f0f3106b61f18230833f092c0cf80b304b606b440a84590f11096e5b38d79010a33fc06882f309522b9457d864b0ab62cc412d84591016203c3fe86310fed096e3c087850efa18c43bd40b39af233fc03380b2824b0494126c3e315a1092e3f4819f0496096431e879b18d614ec179863d0f3603742a8816e849718f4635832d065e35e41dd8d0e833f067c179882114e616f46e288190ab631fc3c9845d08a605a440f8829143e2094257824c833f101c539824b035a067a126c32d066212341f483aa849729cc126845308ba16f453984a304960ffc210825b068e1f2a12dc1ad10260f742bc848d046308c46a142598fba112c3eb42558cda0564033812e84a306e4094424d82d21f12125c1ad102d08c63928703065e0cc425783d2835b0f8c0d641838536060a101c7e302bf08c40af8203089a1f2a118c2310fb9057e0af8a730fad08f610a875682bf057c3e242338e021a2c214423182be1f14116c4b909363202110c091002e0d24211415f844219ec0af83d907e206b4412422182be12ec32184d10fa106b625b832f066206b20cbc25b0d49057e0cb879902be35643eb415f832e1e64179849d063203440af808504061f2c1f3832d06660cc424883ad0dee1bec6a6870b146210543f485a908fd065e24a814517b21fa417c861306660cc425b819682db0c2c0b6420387e619ea0fcc1630f7507861ef834e83b70fcc38941d58ab6142a0bcc21102f106b651885790e0d067e3c4881518fe1e820ccc4991b41065e2aa876a830b0bb42df87788307087c56d412586620ccc29640cb89361892059c0e1025d01c616b8310808b12c44af403185ae2b1a00ec30505ce129400e400b80e2002c2ff86050a6200c40228d0301660612022c03100e2002c2ff85330a62011469e80b307a22d52022c19f0c0a17fc02280710062032c005854b0a6e14c428e812503162f9a092c431026e01440d682570306194c71c86f10dea101c32c81b509b206742bd8c870a363472065c5330a6e2e5c5c08bab035a095c5bb81970a1e1cf40ed8c32806301c4022800b0c0a14cc29b85310a3a00c4059812501962dfc1e88b1a8197032c5d483d1163d032e02884310b3e095c0654125972a0f4458e4031801600c400581250a3a104433a80710c0a152c299853103aa0144059803703c2194c0cc41e1824e04d403a8055175d0756028841103aa38ec32986ed026a364420d8bfc83ab34141e880b316a10496038800b0c0a0494298853719360f440598b40824b002c018c1250a9614cc0184071808a002c2ff86050a6614dc0388c95192632340928b7a80e3011400585ff0c0a067c2a585330a6e14c428e8071171a32c466e8411035a19d46248bc90a1e1cf401a805505d201d41258299058e065c1908d75032a0a244d74071801601142ff86050a9614cc29b85310a3a0754038418587a22d3a038c051170e32bc2088e3b030a194c3768071024e364402a841b00ea00dc65341d5801617fc298851d04ae061602884311c761bc437a8659036a14ac26c819d0b3e15ec66c4125882208c433940cb847a38ea022c0450c0a152c299853709b609ec0388196808b002c302819f0a9614cc29b853109be011436580cb09b609ec0598197024a06140cccd0507a22d420c2c25d179a0f445914125835a1caa065c00b0bfe1814065854b0a6614dc26d827b0166065c0928031831600c2092c12507a22d02092c25903162eb2065c54b0a6614dc29880ca808b002c2ff86050a9614cc29b8531008a032e0c5802517ca309c60180511c76167c12b897d0de10116068800b0a9614cc29b8531031601140658579024a18142a585330a6e06640cb84db04f5049601289ef025610c44f640cb8bfe152c324863d03c2032c4f789b51416234c17b87168197152c2bd8d7703f226cc38b88b4808b072c1568274801718140cf854b0a6614dc29a82030442002c13d819703162ffc12a8bb0801717fc302854b0a6614d426d80550016093439e84d703aa06141748075049602cc14c80cb0d8a020c73081248017152c26d85ff0c0a14cc298853509be143c0058367016600dc735849f1a9e02f40228003045a06b46764045952e33aa005c045035a31bc6368b6d00163162022ccef19e22e44627804519bd08b611683cd169908b60d683cd166908860cf85350a6214dc1018ca101662d0c05e83cd193d080e2ff86050a9614cc29b85351952323c66581ad04ae30f40cb850f0e7a09ec10f82e909b6092a0fcc54b127907be18582111ae907665b38d19117e31aa0e5c645067106be3218018833f152c47741998a9615142ff86490c7a0664505898507c609fc36b86d90e8e1a442ce8d430ab6) (ReplayFast.packedGroup 6 0x8941578515091a1c9c39786830cce0fa4208889305ae34fc56388990932229a208c3011a8210a4068888b12090abe28f8ab2844b06a411281090a29089603f89990e5e199c0d48109055e089425d84111a7e2262208c72f0cce1c9c34182d90602350418980d10516222c49a422580fe08440dd830705e205e405180ad0a0a05dc2ba8a651b7235d411281a103110abe39386830e4a353403f8211035204242468947055e0f7414e892e87bb0a6c01d417385e20c2c10881bb0ebe05cc23c804d057a156c04b8d490c4a01ec0c385b901e905ce1858211037605cc3508d49012e061c208412f85ca25dc6f8812e8353328c03fc07f0fca06a219ac2fb18a106a60d483dd066a24521eec1a912b10cd619a81a910990cd603f81a907ba059444f83e30af60bfc25484b10ec506a60d4884307ba06a41f48165112a35e45b3808511f2159428584470cd21d142cc41a9866a215419a81a916ce0fa419b857b0ed21d1c1998840866b0cd40d4807f16ce192c57d852a866b06a403f8b6707d20cdc2bd87690e8e0ccc22c8a73120906a61ee807f09820cd442a857b07d20cdc3b4874706661ddc10a84b10cc60b9c2c583950146192c59881a8866b059422c8a73114106a60d483348a6719f4223452b85ce31ac5988cff1af224b449d890b0ab623dc06880850c6114a607e8b6087bb14a41ee807f0fca2562294c3dd122a01fc27a8a73071d001e1f180068a3f12bc4d145058e4a1c0c20a45039086117448941eb874e229a0dfc2c714010626029832d03d607a40df87a30312007a1eec3dd0a0601fc2828a730a3e123411784d68a3f29cc282851d88b2257a28dc5790afa21ba282c5050e4a145625783528a1715e448e45059a9a210c16888548a071f9403f436b87be140a143c2dd050d0bbe31e836a844f177411340c185c20bba016c0c10059119e31e87c68453125c114403b85d200ea1e3c2f712290d1617b82f912390976145850480ff0f8c03f41d585220b542ec4099891e123445b407f84ba075404c807f122a0cbc48e425d9222075604c83c703aa0974246848f08ce0e3c44f85bd12e2142a12ec48d12b107561e3809900fe09744ac84af068a15f413c872905aa0b643a3892d114e16642df81d4878f0f1c246893e878f01fc04c8d5b098e1c946a682d1128d026604c884d0c7a082c15f882108b2254a04cc099108618f410582bf1042135a04cc09900fe1264257848d098e0f1c39786670aae34fc47543c7898e1cbc33387290e8e211c1d6857d04f221142cc82d90ab620ac2548aca8133026448843558c7a1e6a04cc07f013224fc257848d098e1ca43a3850311fd026624c8098855f226c0b58920813324fc03f84af091a131c3928703072615f41e9835505e212f415784a9013217843fa83c6855f12bc24684c70e4a2124497857d05f61ca43a387270d061ac444d816b124216642ad8a251282222415781f5032a23b2287c2f71409141e43084291061141616c8a368a0715f4199c5650b3101fe19981690212210c0b4884d00fe35e45b38855010a210416881b90ece362c2b281d088330b5c6ee433380fe04246ad8b67122224fc4a38b9311fd01fe31e84bd0f3604242548d7919fe35c403f841906650dbe6918d2f06de3452280c5fb1cc113fe2bc8b5289ef17040d441ab897a06ac01544d5891a135227ac3e3045d0c7e085831f03cd0f1e222843f1c1e0ffc1e3427d92a209f45d344f38c2e15ac42e44ef87fe27c2067c2cd019e1e8a276c1bd010500fe30a803e89cb00dc019842289bb015402c8b6e8767187c1d9860a89b70db413a4149829219e226bc459122d0a1e10d80d5050d13561f4822e8413128410444d18cda01aa0b9c4bd0ad615bc34681731b7d12ee17c82f51275129e25280f8894709644534499897a18f417144899282248451c889a88ff0ffc25082f10b7a222c6e2804b0eb1110e247848b119110ae247848b11411086221843f022a068a20fc4b1154d106e24484448833052450b4415895e0e5201fc1eb03d200fc3d140ff81fe2502208c68d00f5103656b8e2311050f5623a86c0879b1e8c04143c788ea10145b843bb8a96153400f43b38bb60cb208bc117094d0eb616a878c8757089453243a388b225021c7c48b091a254a1c5c2a30b5a16fc3fd870903be2b2211fc3ff093e08fa14cc457031503fe22b893c802b0bfc14c400d802a003407f43858af22232057ca4914a215a4057437f85e2295a1b5c3e501c90d8e072876082e318f41f281710f4e03d42ef8760869f18f40b84347900a1662199c2f31432208407f40e78802039a198c63d17f50cbe2468258865b15bc2b5801e86371cbc16a879482af055c308412586360492190c0cf002d049609284dc863b0494398431b824a10aa06bc0d501ae275a18bc58b0bfa30aa177c3050c8a1aa215bc0891a9508c617c823085670c1458b42ad86061bca14cc57f07ba2c62149caa30aca022421482b30d560742146c2f91a8a11c213fc2d71a8d09e617b8dc884bb15fc560425987c615e456040e781ce2882107c64d140d080e5568352835b083c1528aba82bf193c598412584f2057c101848f028a0ccc19887e9035a1f7425681250da609fc2e7412582be09643e282d904ba04943df8a3705121eba092c203035a1f7422887cb04f21fa42f1828d0249))) (q (ReplayFast.packedGroup 6 0x246c315863d06fe0f94178800d127222944ae83df005624ac06d828302de25841aa820b0bc213a416481ab11ea065405d813f02eb11141ea81750c4502ee305860f16fa3264646824501a602ec0f6402b927218f43fa84670b7e0a9c0f184731592077c47a802b0dd505be31e857d07be0e4c452849506fe257454782f101b60a0c10d803d0e7e06540b786b70e8629bc2d4861f0ab615ac2cb82ef0a8a181a0b7c6b107560aec0fa41478c7a0bc42f186c31c0a188c06986c681c300340cf80e1029a051c271824e828f0b6424a814507be0e4c2b2808907621c04345815501a225942b283df07260ec438086af03a20aec37b899912c212cc1d5855912ba0fdc2508d8e81c3067c07088b3134a0c2c1af40e1833e0f7c1c9856501c2238c2548d791aba31fc04289dd142a12441d887010d5e073c4c440e1861618f411388a5028e12a467f8d5d05e607641b9816f01c20d420cfc3df072608944e089a505ae159411c88e3092a02240cf83b0847315946bc8c7f010a285463b84910a490896112890905b212540448565132e1c0448d86af18ed089648482d70aca18f411288a5095235e467f8d5d065a0dcc04280d1125624e42d48d4b0506086c6324225917612a46bc8cff1aba31fc1968373010a03444d389bd135629b42d48491043608e4112899686bf051c2548cff1aba0bcc070863d044e07641b9816f06a3168c2eb40ef8436138c0dc873f042e00ac0be819515361af2071c0e301de005a196c1d918d63904361417182e211cc69486370b020bba131c0391211093e1498908844f0b8c2f186c3054211ec23985830b02089c00f85bb12f61872116c4750ad60cb430d82ef0b4d00f616c828314b62572006c853001a08b4131400d84c6214c1c2800d042a193c50386270b1637d2006c38504c6214c0068351031621341a88627007a0e2453984f90b1622fc390851306be15e41f3836f076e2104309882b10a2213c1278844876f02e43a9438584c6214c323885484c7214c1c2826283c30e4c2bc81e0875712cc69c4385909221345ec849b177619244ff837f1056051424a885510a2213c1c98a31096e184c542424f896a093a187c5651151098e426885304c62124169cd371081098e5ec885484c312cc1c983db15fd093e0a2897507f2093a107c49505be022463b86ad0d1e265a0d4c641035107c63a3836a838b0bdc144830e834b0bdc141821b0d46071201cc4950aca098a012c2111ad900364298025001a083c3268647085100361c485ab0a2215cc2a888bf0c8e13e4539803d001a03f401c8869110e20dc43988850af6036c5b0403989f229cc07e82e715d606940f88861105e218c43382d301b62d6a006ca7309f21d4c3aa8039001a0eda01ec64d1641009601e802483e307c40a9882a83e3159441882610a0d0096324802517b210a20b6c0bb18350096424884d004a05261498840804b20ac3248af118d616ec45f85730aa22bc42dd85b303e20bcc0b68d590c9213e424d8cff1ae227fc5338df7001a05246ce83070be200946158bb7070a305a130c687092a0224130403d909a192401e438588720e121b2c36503d900f65dd803c830306ec18383aa807b2f6421481bb09360bc452b84f90c4618842888211007a1f6407e8b651822060419f884e8853162c28d8c2a867314ec711820685a721940ca885684c710a4044868704c319f44cb420d841a064c13041af8bc206ba121c45300fe01944aa41f78da61ac40fb41c585ae0bdc18741a9860a090c064416b85c22cc2097c3e908d6080a03fc06500fe114c0b484af06a61cbc33381690aae23ca03fc06500fe0ccc032845302d6117422c818b12b601a4097407f872a14ac229807f035201944a141a983520c141f486451b3202f460f40c985ca0c140a3864118d633fc6bc8b21084a076472081c506720b4c13180c888d71594235407f80ca114c03f40d781ae230406c88da80ff12bc03f446785d218f42df81e307ca15ac233452b818206a203fc48d06a61c9c341807e862f070428a4021868a00820d4c1a9062d0cbe485850f12390ae66a6833683530cbc0d4423585aa05f451782b90469060e2df8182886f0b9c57542b5891a0ad20d4c1a9062f019418b41a983520e56032833388a6250a0d4c1a908a601941998ca312310cce1f483370af61da43a38333120e1164552895a856b184c1c985790c522e9c1e98437056a14b20d4c06503520c5e2298962855f29cc4dd41a980ca2b5424681a90212226c1f184c70e4a1c9c6a687030d0610a44a182cb11fe24bc19b857912220abc1ca41a988a601940b58ca30c960c5a0b5c165114501fe451816b12510196032884d00fe2664032895900ca14ac0d4816904fe240a29ec2f912b106a65b381a88a730bd44994537967e0b120d4c07f00ca06a44cc89588353019444f852b098201940d484f1091e0962295c1a900ca24fa28fc64b06490cbe246816904b1019603f899900c90c6e257831b06a5019603281a9109221541f4832f02122d9c1e18840865f01940d48849065e215228ac3071bcd089634786be80cb0194112806500fe2664397866702d212342ab825911ed08960b4851480cb08940d48cff1af2023c22e8459127a250403480648a0b281417c88f6888f02ac056801688230cfc5ea42af814605e2112c1a90212) (q (ReplayFast.packedGroup 6 0x140b882f9034e07640b180af11860b543f841d994ba1fb446141a7834e26da0dfc945000a00f417881bf104225744ab892b1236124417b896b16ce22920dfc005007a284c4ee89c105ee2d9c0cb88e2834f22ec0cb89a681bf07e45064009824e03f406f8b5d152a230a002c03d00121fac04e8571009616ec0df800503b207a2002c1a7001206fc01e82f1013a15c401286270b16012c0cd85ff0c9618043f5800512e615e467e8cfb0b2a02f467a4005807a012c0cd85f30b761804178809d0ae200943f584b703b207b448d857905fe11c46a9800483b301b40c841bf807a0bc4004809d0ae200940d3819b0c961fac43f886d10ea0be4168876d0cce0ef442f4009807a003461f8008834f06fc0d3803d111e30fc4fd41bf807a18f40cd8b370011069e01e81a7033618f44b241a7861a00220b8cb67007905b60d385d4824b0fec09241079aa60cd2081c3391b5103be0558d6281bf03f446e8b5c815f0a440b188c2807b03bc01e8a33007a03bc06f803d01de0aa401e80ef0e1203bc21282e7015e192c5758a7b121229542c58103134e25bc54589aa8207295430981b911ea02dc547810305be24ac1028938816f02dc6bc40af81de10944b2403d807a03bc038c2a505ce05b201ec0ef194603bc01e8469015e1ddc077803d08d224ac5478071094a0b9c3598a7301fa041c3f289650b1629540df817111e906fe42f886d14ee21e2083c11f020e214c47a88dd02fa2d6201ec0ef194600f20b8c8dd02fa2dd201ec03d01de0b9c484892b1236255c4b282db0372159447a817d039a1a9435888d115d624e2081c8bb115a230c4718a77118901c621b80ee807b03bc057803d03521ddc038891b12ae159410740d985be314a057c03d015e03644cd82e702060a8c0b6c5bf0ff606fc2d64103807a03644cd82e7015e264c3258aeb08920aa45908995060a162c4b6898b050a206a06cc0af007a03641cc8945114a253448d815301f2255a06fc64b0b5a0b1c06f40d9815e00f44a2892b05ce192c1548b2114f6109447a858b123605f42be8bdc819316f421340af921203bc65180ef123602bc3258afb064a2294252815312ad02be0578965123615ec42980ef125629cc4ae80d90b16032423485288193255c06483df114a35e40b68bf681f3129428f40af815e286c07783050c8202bc3fa87fb064e11cc45f82131c821682077c03d128902be057803d094a2514173810303b2214a057c0af0193098c4ab40af807a01c64a280c9114900f601e890880c7172450f403d80c600f40f380f9015e01c2062c29b145502be06e895680c700f40f3806300e30c342ea80c480c7079c01e830d0baa085c198403d80c6079c3d48965154200f45d3876d0cce05c4188403d83ce00f40318aa112ca0c340048ba70eda199c3d4831100e224ac14084a5145501c6186828f0e7d018e186800901ba0c3400484a50fea079c3d4891b00c6126449c84bd05ee2a3c01e830d00121294495863d04160afc311855b01dd018e1868009094a1fd4031891b127224ac14182f703ce00f418680710da61ac42be83350e7d018e1868009094a1fd4495891b05ee079c01e830d00c60ef439f406392560c244b0891b03720bdc0f38a8f10a61b4c36a86b10afa07d40c9863d0bc61b0c15082e3056209ec0318a6915be10c4577403d818a0c3400480dd061a002425287f5061a00240f388a5015e18ac069892b007a24e2069c63d149a20842de8a4905820afc6d8856901ca007c31a85310c0d02be42981e7114a0c3400484a50612246c49582f7037218f42f186c3054202bc2ba895d14721a0435881f5032609dc160862301a6183a057c2a1149a02ba0e1ca1f08410376185863d149a07bc06e82c1044603d40e1801e844718f42d98db083df139c2c1836283cf0bcc0d380f912ad07664b0844f104225720e8c56d094d06de0dc850f1b8628ba07cc0f91211065e24a896a81f303e42b2819681f30c341cd800903b20e6c0db81d101f107661cd830d001218f4179876514ae1e6c4b0844f12b9074631e86c30eca22920dbc1630525065e698896481f30c342ea865f01f1031613f896480770b1c16682230189002600489568057019c0294009928a00ac0068009036e08440cb828111ea05c4147803b125506de0048b67032e229447a828f05b212540a28613123605c449585c1030620744b080d112ba1e7c25a83f90ece1a0c2968155073a0e84135419796ce229416c8c74830f0be436d400985f2061c05987a914d60c441408171121223d42b283bd001224ac17685bf043e145436e86e70dd1061e0ec87a9036e061c0cb896f03ce26aa0cbc1d1032e25b40f3c28918e9076617c8d790732021448d890911ea24ac16b8565077a370c63b41978af6065a0dbc7a905f2246c48488a50af615940dc8089036e1a9c35284b50d6225840fa81931105065e0dc8197036d074669b8994836f159415b41ab8b1620e20b7c2f102dd06864458960830f13ac69840f992122a8c452402b8056251203dc2f10376079c6b6830b0ebe061c03d85830b021a3423c80f8833f18f41134005836e290c002417191ea0a2449c40e180ce005a015c0e1005625920b7c25b076500ae0158147861618f40b840bb861608440dd82f102f202b40bb81811b7206240d0858303dd00ae5b3800d028e) (ReplayFast.packedGroup 6 0x87c37380e302960c5a031c0630456028410883dd00c608ac05082110376204407480c5028e05241d3806b818601aa0a4c06b02e2213442a88490342211a074c063045606b405040c582de018a049c84f08962142046c84d1056080c4204063845602842d88063011a2864121884d1092210442a848d07d200c2046c22b014216c40318243109a21240a4882a80c7286c07c80631092210413f885480c703e450d8063074e0e8c046890b030e2412046c27f0a39018e07c8a1b00c60ccc229890704fe258a031c4af094a031407c8a1b011a024c03183e3098e1174247889c812710ac6a1408d8e5e199c04688fd11fe0974449408d8e5e199c39386830126226c046848f01d1024e25d8a0480d701940354083838202ac1cb8093010506161f78dcc8303137c27081d082e3123c246883682d318f40f14153842206ec1748abc818301fc07d80a1030205a40608855054a1e7c3b38d8b02e220ac07c884d01b221043258152830305a40b8810882d307740b484c103b20e52050c07f0142060453980c28303114c03f40a181f601fc0508171109205b44154171874e030a050c0a102df1fac12140a180fe03ec050816f095a114c415885502c621220b7c07f074e114c061c44b109d028617680fb1432286c2df863d0486187c2ad884d10922104061882a811b2504050889a80ff023401580fb01f2255403f816f02e20e2c483417185460fa42b284c3090a10944b1416f81f2255426a80c112c5057644981bf114d054e10a8328811b00ac04682a30c9616fc0b78070820f0bfc08386d0826f115c45040e180da0382046c02b01f2019203fc07f10a100b60b388a2805700ac07d802d1286255403582a707d2123417b83991146059c0a98181120e039456a406b84862142016c02b01f6250c046816d114500ae07d802d026e0f8c03282a70cda0bdc26085bf041206c41c784af02ba06140c08171114e227c0cb8d3103c2138c2ad80a308ae2b2c0c5806b005611dc276417185ee08bc0c088a682bb09540324137826e02340b384c103b208fc45082a707c62ac427b85c111320a240ca815d193104de0f3823f05ee0bb42df87eb143600bc257855b02e2257c48583e3026d079e17685bf143600bc2ad817103ce05b40f541e792be06f622c8854805b03ec01681e682bb115c1f7818a805b057408482a7005a24bc17d84c103da13c42df81b1128e065c47f866d00560cdc3b386690c260fa410489411136123c0a282ed095e15f41c9858b08ae14b40c5840b081213445ea8d1d037a156c1b241b18c7a06c20f6c5bf05da286c0178ae3128d079e0ae889b091e079c032893f054e0fa40a9822f11fe03944a341e782ba226c2478a1b09ea251a0efc8a112be01140b1418582da22820aec399011a019207dc90d01ef03dc04c80fb071601c207dc91102ce22540ae825501f6245a04cc0f7013206141c588f9123a2bec07c84b1112a080c48a41858182026207dc44b1231026607b80fb05560262072c5bf0c7a1fd423381e307ca11cc163856b045a039430485310c6502663f580991222225448a82d907d20614563891c830b0a9c31e818511ce301a07dc0f701f60bb44108209103a244447c891d1232243c4d682cb0d12281207dc1df01f500b62df82ed054e087c56b85e9110628a4124802d0c19002e005860c81f703ec488889511f20a4c48a8a1b04b224720efc39901ed03ee247848b117103de07b890c81d30b7c07d80e881ef03dc42181dd81f2090a07bc84301ee090c2df8a1b0486244444a84d7068a1c5c06885a50a0503de12180f709ad076604685f4838b151c2cd41c3891e13d20dfc2ff032d069e1c98d6b085e0f4a003c57f000d06862e883e9083d066e1f18180832f12c42bd85651649061e24582588303059c566416d85b2059c0b6417185ee0d0a0b6c48f02c312bc087413785ae122c6e4410f87c609e2074c5c51439037e2528324815f12f409585e101d2070a037c49f0441014e0368141064100f60878a52801301bc0348016800b00f4029833b007a014c2b884a5009600140938acb0b7a037c01e80530096066c00280af0c020bc404e8571004a129452a85bd0b162b2c0b68161001204dc5b040df96ce03f2057c03d160a014e01e80af042a014c580864b015f02bc00281270f6202bc0c08171030e001409380de830f051c01e4181815e014c002803d0302049c2df83730bea0dfc49c88a5128a246c47a895d05b20c046b481c48303001409380af0f6218f40b880df8bea2514452895712ca24e406f849505b20efc0c380d1034102be029803d02ee08f4057417784220f72057c03d00a616fc178821f053609242e18a29000a05c405785b71289058e16c828c815f049c2fa8bed024e17d417881df03ba37146008af506962ff41d480af11b1037e4a288a512ba2a840fc40af93e60f1c06f4053807a014c10a82ad007a014c5b38215000a049c53980fd125629cc46e82b30b16259448d857b1715014e4a280af000a00f40b8814700a6279c0bb828b030227544ee88c302c6125412e81f9077e1b4c4ec80d11a9a222c4ed4181800a05c401e80af028e014c4f381a682ef279c0cb4053807a08440dd82f102f202ac05681770302014c00b803503c9065e4e188c5032e278a040c48709e602020d3c957032e2292057c945037e)))) (q (q (ReplayFast.packedGroup 6 0x20c0188183006204ac038862702ce05240b3848f02dd01c60b3848f068a05c2018c167091e002c04888fb04b2350c485872f0cce01c401888fc81230374257800b02ce037c24789cb02ce274c2824083810606040058897012203fa041c0910106002c44b80ff01a610aa048c095003e028c04888a70982138c00580c505ae12644cc8355014222542ba82f5050607dc6ee4095805a114458640918016031417c8a3101d61db2041c8a704fe224a018c0830bc601b401e402f8122222a00fc031003e226c47f848f005e012449f82330225012602489110386034c4a3404981ba020c4a3848f07c6350c2bc8b530e4a24bc6a680950c5100be018889b0016248416e848f11fe007c262802f1222012455585650112036435686650d1e05541d780d1067a0322024c031005e244426284c31136002c49082dd028a23fc3e0801f025e06e4005857b05fe0cdc1e0848502521da410d821d0ac6157c35a874703ea166c0248523063a1a6c74481c5022d00be018889b091e23fc0058921005e026655585650112265c55580890aca1c0435781cf156100be26282dd091e051400f800b01e2062c228802d015e103401780a10c26086c17e829d0ece1a0c230888b01a205540e48342812b173401e85bd012901e60a58098806301e400f8031025a05740c1812d02ba061e149816d12290576005816905aa0604449889f112a0fa40ae827908da11bc25681a5114617bc44c412d825a123c0ac862702dd060e0b688f882df05bc6a14159891e0562096c893112a143c3698d4d066e060a018c079001600c40b48181025a05ee0bd8d4304b21cbc4858667075a067c47e417b852605c40bd853c82e313ec502412d8302002c07f81688063007c03c8030815f0ffc0574031830e05c4096848f1a860f8c0184171891e05c2096c00b025a0be4069892c830f061c17c8182830f002c44b82d5062a1b4c6a68ba70307034c45340798982138c0b381831556061c44a807905ee002c07480c4830f13042718565098a002c062801f030e03a436986d71a9a1d1c2ce818d031e18b40cf802e831f15142e682a10b7a18320c6c4c501d21b5c3a385990aea1b4c32e8d4d0142086c141818d061618f4410876105861734106418d974e00ba0c3c2f905ea00bc0cf80a08307130c0b3800b018a007c0c18895030e1b4c6a68471025d061e17b80e88307130427182d7098a002c062801f01e2062c228802d07fe103405780a1097600bc1418c5a8303123c246889e82f7067c29c416f8e5e199c069832e80631cbc33389d3006205ba0b8c25901a6242a0b7c0d311ed04be069802e822723fc49f8089025d007e00f81130016110c59f84888227044c022800b018a130427184c508ae062c0788aab011215944ba85330d0d044e00f889a81f309fc457401f81f210ac00f800b02d2044c0058169085603fa0b4c8fb124a0a4c44b40f9803e03e20acc345095e066a07cc0f9029310ac07f81138226350a07fc8931a8609fc07f88a681f3002c44b80df02da03e2095c16d01f5007e215804502922aac22584c5005a059c00580c50982138c095889502ce057400580c50982138c1b584990e96007c050412b8aca0f0c0ac802f0e8a174c09541598cd21ae46c583e90aca2f54558828f046e104c11a4149808a002c22b84c5022f062c078c3ef01e1044e393872f0d06199c51c89d311e103fe449872f0cce0eb42878899033e225207cc0dd01f503d644d8493008903c606284c109c606343678ab081d7199c074c3bd1561037e47d827f125903160628920807b0a840898307007a005a062c167112d026624f8487072e01ba04ac0f10692109a049c4ad034d01e60f886d680e3059c1d6401f8cce007a021c6830499007e14184188017007c0218065048601c400584c10bea0e9c04940438016007c260807103b1007e0218159012a023c07582eb054e007a021c22b00f2002c038807f0896010c0224079801601e40c580710086115c022407980f201c400582a70086031404c8044814324bc0b3889880f3002c0388043008a01e4074809880f3002c0388043008a0a6400580710982138c021804500f2020c2688099889600b203cc02f155615941a18d3105fa24ba017c02f128d01164508167128100be0b388a6805b00b44a1400b8016018c153802e801708ac005807f0896018c1cc8071008a0a9c256809900f21e4451282cf02f6156c10c81b7128e10ec44d407983be2502022c22b001601fc031804308962412017c5bf05da18f450d87f502d218442398e770c720b1c5648a290879002e031804300c60e64005401f80ce1b140c7400b803e002c07a890a8017007c482842b00c60a9c01788fd0896115c483800b12060fa427f401f8856018c00f88a10142226c16b844b08ae0a9c07a88a30016229c44f83e9158d007e215806305be03d4017801f0976011406f8ad500c600bc25d82df00f1037e03182a700160a4c13f8958808b115c02283eb1b91007e03182a701be03e400f85f681bf03d40508d5b040624fa050ca3300c5007e07c801f01fd00be15382ed0142060a00fc4030b7e0bb40c0802f0ad2092c1dd860c8017100c2df82ed01be06040178569003e092c00540f58616018c31e82a70b7e1fd406e816908e61e3c31c40e98bd2045a062c4030bc204ac34c80f48143) (q (ReplayFast.packedGroup 6 0x1ec44d401d8096002c051801d124201bc01d84b1002a0a3416b8a5f11f500760378007007612c4011804b002a117400e893c80df001c01d800b014601bc03c807100f70b1415c868080f31164450406f800e00ec00580a300de01c622c892680df012c25884591282008e2bf81d4800f002c01d80a3108a0bfc00580231056123c00340238962002c0258023109100ee008806f12be002c03888a7091e29cc01d4071802201bc4af800b014624b442a804b05e6251c017802107c61b5c3a3834680df002c00881bc803b026c00e403b8146004442a892d128e0d144b540118076049c0158011098217d401d804501ba00ec00880450c7a2c1410b8bfa807700ac005801500de037401d406f802201ae0058848807720ac0b68842803b06141cb80e700110046008821305650046008800b002a028c00e84bd00de2112008c03b008a007425e80110352114c451403b8022002c0d4882a8023123c0358a730fca053432082e70016005419d80110656177c2ad81cb0aea030c01d406f88a624a2035c1650a6d012e2348014807700ec157845910d500ee451843711e6241c0dc82dd02fa073435286ad0d62199419a82c510ed00c610d8285146900b61c983ab0dee1042012c09d0ae20bc4012402b9a320052011c2d5051900560058065008a00540158851095a008c01688550352051c046402d80160114426801500ca214425683530e4e1c943818d4d07d20ad2011c00b008a0054426802b1086008c26a81a910a9008e005804500ca2144256884d002a018c422802b10560d4c39386831472008a015c00b002a018c0328045109a21444248845095a0d4c397866713a620fa011ca73109d007e0058108802b002c022806b14e6002c02284c1109a17d44248015154a0b4a00ac15110a9002e0058c3f0016008c1088015005600b40058023042200ea00ac00b0046084400f804b127e23b4257891107c6002c26082f1002a251c03c88210c7a24844a083e50122036c03d844b125e250c14281950bc213dc1aa8c9d170a13a409e8174802b24442be83930f82123c0a681450c261354238801505fe0d0c01887670ed2029c052855b0ac2157403f86830a5a198c3a38dc5124203d41e9859b1282021c29083fd0249012e0058023042200ae00f804b02b1008e011802b01122502015c023001601cc49e847f0055008e0378023001606ec408402380de01cc00f80710016007c0b3848f07c6051c25784c70e4e1a0c6a087251a9a0b6404180db0046115c13e408384b2257a038c3e302ce002c0dd848f00e212bc06881d280e30bc42de831f084d01be01d804b00e200b6041802d00de00aa038c03b00960f8c00584c105e218f441083e51282024422589430bc20d541ae84e902ea01c408881888123250449f83f5127a09bc541404b895e007c16c8167091e002c087804a80f718f42f186c71c0a152c1a7404b891e03ec1f184c70e4e1a0c1788a391042245a01dc01f091e053426084af00760f8c48889470afa0bfc117862f0ed201cc3a3893d038a1cfa01dc159003d00c63cf87670ed2198c049402b88a2250a011c1771a8e24b200fc00b187e007c011800a803f226c00f848d113e002c02585bd0855007e00f802b00620b540b088948063002c10881bb006220440c04031801606ec1088811113e096445380bb06362262015c01f112e00ac048800b0fd6227c26a8079114d00ae00581bb0422204401d81810945007e00580231136007c03d88a30bc2025444a82f70056002c17883550c7a126427483e5014205d410d828300620414369865d04be06545584095803e01ec4cc88a28057228c005889702e600aa03dc451012900ee108830b012e1d7c03d84470ab615bc01d804d1ac101e615380e4803f226c45382f9003e2aac51885790ed21db4331866701d2225c03c88a30412026203cc261012901be25e83ff12d2044408a807900dd007e1cd800b013e007a038c54b00e102ae56e88f480630b540184097812e054a051c22b018101fe115807e812308ac07b4045824e090a00fc4c1003e13c40b3800b009616f4022808988ae020e039893c803f1304278800b05e215c46e281371619002e00f8a730106007c00588fb05520b9c3258aeb084a2cb447288fd12161d4447c40838106007c05b8708810702640a280910106007c05182e705521f940448b2d12be24d44788a77122d028e0418457003e0b9c005864b14f601cc0c58a7f11dd02664508457012b01cc44e40918106007c154800b05ce192c5758a7b00e6261c0be8be118ae062c1428451126d020e00f800b124e112c49487e5010502264418ad700e6388a041c2e705522bac596892d01f623a448f857b020d01c62f2835b0835012614788f0803f02cc00f403185ea2a42017c57d0a15007e01884af003e01c4247800b11fe0f8c10184c7127e1c9c34180490911007e038800b018a1304271848f0132007c01883e30016045c069802d88ae250200fc0710982138c2478031003e028c4a38579005a2aac0448565082a1c144cb402d803e028c01884c109c612bc4a3857904a2244401883e3003e028c00580ab015a03c40c5802f125e1034228802c805f0bf41eb8357005a115c017894080e3226c018c0310106059c005816900e2060c04180310016059c0b4818700e3059c247817a8063) (ReplayFast.packedGroup 6 0xfcc02580b900c613744df801b007d003e002866f013e00140388bd905e20fc41f9804b0102002c5dd809100c6071c04e86230c42133c23d800f00aa04fc03c81bb03ae091c3e9801500d6020e49f8941067e32f203cc071000a024404e82f10c46018c27c802080ab019c0368143019e01e2007c00500e2024404e82f10c42188c5ec80b507e2018c006800f011a01543bf860301061c541034055800a01c41f8800d05e2027c1f9804b00162eec02a408d801e001403883f1001a024404e82f10c42027c5ec83f3009602d40058bbb02f2020c301805589f20152007c00500e20fcc0074055811a115406b400f80aa003a041c58b0105027e002807117b20bc41f883f3009602e40488063013e109c21185af09de1854240805f1ada07a4006871f0b160904041c08316ad012e01b804a813f188c26789fd0151027632480048137001404885ea81030014038806305e216ac1cf8ae9059201e603180b90482079200dc063057a0244178801b08020202038c67b0009012e33b80790529005e240840509da005a005c0710316002c24d804b0a3e248a025c09b0096227451c8a731295026e04e884b0146248c005809b01420a94327809e81431714633409b8146026c005864f014a0b8415280a1126217a410f860f052e237c39c40a58146248a050c7e501421a0204dc00b0c9e02744e882e1054a2cc44c081fd0135028e051809d14e631a442540a38016193c21b89310016012c44e86850ce20274051800d050e16a42d540a19a9a0282051cb330015028614e8950813f055c305409d813a0474005409d8c9e002a025c07108d2002c025864f00e3027449e404b8fbe127404e85ed00e2003449e818b05ca2a34025858b04ea047c0fe8bb2813b02744a88bd90015027604e82d9013d027604e889c813f062c6a3409d8016346404e800d00e319240388d790172134a038c071024624f204ec09d05f20b540c5829114d60c4a04ec4f91245026e0b58931023e288a04bc47d099d010632485bd149208a434a804109a5018614a85670699011e04b826900c2011c04cc4b9000901861348061027e033408d409784d204fc08f404580ce011204ac295069a145c114409383fe3102048c49b0009003e0078074811b02345ce837b174102361ba836d173d022613984ce810f020c0178bb30266300a041c02f027204c45e6407f88ea107203dc07b1a4e10d45e7407b886210cc5e940798a2e032a038c49b09f217b400f406f8af215f44dc406b8af215f44d84063800a1924031406587aa381a031c7ef0009017e033806d017202d41e680e080a7192452b404b85ca057a022c13f00a5001e1c680371cd500160038004801b001c0064043800e214a01dc00708bd00e600384628063001c232402d800e2572015c0071075009625c819880470c2c38d401f800e001400ecbd9002a126c32484d3099e0f641f883f308f6007c00e8023004a062c4968959061e257a012c0391422283c2268a028047134c1f983f11a6e25244a9844d12a90076453801d1a6e235a00ecd37119a113446a4015802a00744b1849b0c92134c1f884cf08f60fcc00f80230316256c4aa8907067e15e4137802b0b16347a011c49b0c92134c1f884cf08f60fcc00f80231322268451889a91471008e24d864909a60fc4267847b07e6007c3a0826f0056008a00ec0150936192426983f30e820074012890b00570bc40dd82110042188a012c58b004a305c615835704e900962c5818b005e0d5c69540238b16305c61584db1821007624d864909a60fc4267847b07e6007c255801d120a1134480401d87b20bc4311855b04d600740dd8211004302e4520401d8c2606ac0c58915003a245a00fc5bd0eb6292200ec145092a00b200ac8a7112e0b5413888908023017c504400b929e001e00e800b029a004400384c1194617d2008c01d001600540038165029a004426085f51086215421b833b0af6008456c401d8056007c651801d086e002c00a8007098222542bd88990676008625f81070155007e015801f000d00760058007002200ac5704007800e002c0314007803a008c00380250426008424783e30af22d4c14f891e804b0074010803b091e09644904023803a00ea010c01d0056225a00ec02b000e007418182e7001600540128213094a192c539829f0646188453d80fd050216a40108459004603545c740239156277c45740218056008c01089df10b629d442c4023905a277c417402190ca215c0188866803b008400e848f04b2008a010c01d091e008c258802100d50076011802b000e002c00a8025008a012c2de801d008611740328a1f113901960158015000e0094037401d803a232a025c007002a0094005802b0096019422c80f880cb002c01580428097130400e8584808b114c025401d80ca20cc22c845d003a2322011c045091e14dc011404580560044005887d107a0114229845d11c20434469406f84fe22c2025c02b001620aa021c27f105d00ee008892c8047002c00888548043010c162401d821a231a003c0110016001c07d8843003a225416286830daa008422c891114e6245a00ec011000e2474258800b108603ec025891105aa0a442ec8011005d001e00e806f007612c400580a3000e225c53981631241001e00e8007007612c403c802300e101e6539806e80e3))) (q (ReplayFast.packedGroup 6 0x1c4031807300ce000404c8dad004a00a403680070eba008a003c00b0002009403680730052019c04c8dad00c6002414a85170c210006039806700c600ec0008007016a0e0c08183b900c639fc007800d199e00e4017400d810200b2003c091004d000601d807300c6000402a8053000e00d41da8cb6800f01cc01d8001016a001c1da80630012006c00283d10039001e039803c8003003401d8021003e02e4005807300da018c0048cc3076a27f40858295000e00c40f480010a2e00540d987c91991001600c8004807b0104002403b986e001201ccbd9000900d670080048063125c002402987e20012013c4cd000900962648004803f001405c806d00e602d461b80630eba0064012801f198e2c2c65a83a9199a190c2fc806f040e1dfc18380ef007900860028c3700e6018c700802700423302013c3b500f2342a006c00b001a018c654400d800a003461b800b00e6018c02a806b00a6009c05a80b90052338c5a58019164d00a6002806b076a27f41b3810b01da14640f48893153e04ec58a8bcb0866241a013c005001601cc70083b519c100960078720801b00140068c3700c62fc40398063005100362a98005186e01cc03380251c0213341da800c804b001403180b501720ee47118e7f0206003c01288030d3e07a4013400f801e22fa003c00507e2018c003810b01722632016c00507e2018c1dc80971976163c65e402b80c6008a014c06b00a62fcc1b38bee803314c42a786f90d9a05fc00c40259cfe137c3a08059006a1ccc0c880750c9219b403d805e804732fc0298ccc803f32ec0298cc4803b331c0298cbc80372d140298b468033006401186ee802f006c016401382020012008c3830bf210fa006c0170996007c00e4009811e001e040808c8007001432484d307e20032000c0250012094c008800700060e0461e838d18821484015809d0002011c1368c311892014404180450de21bd432c81b509b238440ce40098012004c04f402580760022009c0090076002409385768023002404d8c388013001c0018381187a0e3462085210056027400080390e1a376c1e58083165e0f240288048800702740038a8117ae004457e806900e602c40018013027204c409a8c3917722da40638009024201f401f8da48027003401280428023001c5eb8c3b0052027400083a500622da4042802b017e004461e839100c2004c5dc804f02620192009c00700c201cc019809d00020e94014802b018e004c223807700ba30c402880830dda364432880890116101c0a689e48023021404e80bf000e01cc0348bd7187600a400083a500622da4019802b070e31041bc86e5012616546d780110a76310c01c8e410262111c5dc81191b4900ae04e8001000e10b4001807301622f5c57e802b187600a41d2803116d2016c5dc8433012900c6207813500623604044402b813a10b400180b115fa2f5c0038073071a0e046208c3d086210cc6248bb900b63a4c5b48c31026a053c006815b105a01fc0154095987a0e1c04a409f96d204d45eb409d800e012e1f9800480772ee40988bd6800f012c61e806b1882312c00386051871001e0258c3d00d631040298c3b0a1a312c2fc8c4900aa00042418c310a5e014412b8007033a02d473d81f3165d001e0258c3d00d631040298c3b189617e46248431000e101c34e8daf0076026e09c8bd6812f00dc04b404b9cfe012c00083b9188a14d46208081187627f42c78c42812f0a5426f8e7e809700840258c3b0c32310203fc545085a0fb40018001032613f403f85fb189210c461e80958022024a03fc00b10f60032032c1fb00710186293852f009331141008c30808b0f24622403f84ca08ea00ec01d181500560398014805b01244a0802d086e24d2016c0491282328c022858b005e245c016864d0936257c0078905007e249c478870f14ee05f45494049801e2414022895f046200fc0248926808b2f64016400b8552002a013cdd912cd007e040804b181100760108c18802f30440408c2280170014039801f01220274007800b0c0614241e280268017001400f8017013a134c05e807300da050404a8045054e0074030800b11d901863a0808e802f005c0398005027e019403f801f00e600140a0806d00c2019c05e80b50706068c081802f197a0204667407f800a12e409f844108ea31ec4ff4065897201fc3c5806480f711dc04b401f808a001409f8073186e12e43a0807b054e007a03dc3f109a630dc25c88ed128618142fd800b00f5023e65c8053198502360358cb4808b00140a0849d06320b0437f80b9011e01fc022403986d200e2044c369068100c61b4803081070da41ac400b8a8e002a040c37b001501e61f0800a80d70dd4005405586e2002a029c36d0015012e1be800a800f1434003403f89f20012010c3770015005e00281af0c8617844ff801703b635941ea401b88b6002a00bc4b901110056085836101e6105c2e584e50529003e002807107e6003c3378740801f00141788053001e005c002807117b20bc41f883f3009602d405c808100162eec0488063038e026c23e84c909da188c00d806701c6008400a81bb00d61f4c041401b800a003c5dd84f901f9005e007803300e202d405c800507e62eec25c801b002e28b403a40178066019c09d80170881006e0028071012212e426782f107e2) (q (ReplayFast.packedGroup 3 0xa54001800b001d000e0068029000a0d9c003800300c627f402580250012298c09c81350262004c0268cc500d62e8c5e8801119f1004e004800500520d9c03180131b46330a009c04b000a27f4014836700c60024035800d000e000c5318131026a04e40128ab719562e245e3801184ce14041e74009800a012c0148037052a002c00640058096018c00480150096004c00280108027001c006804b00ae17fc03a8033084d00460068015002218140038003016a018c10380130bfe109c1e78086802300941ff84dd00210056025802a801f335c669858f19b500360258007002e000a005c0131ae5000604c8000800f) (ReplayFast.packedGroup 1 0x71001a00c402580030e8214fc000809907fe38842728e1680070034014804b00c600141b3803713fa))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22696 : (runProg 6 (evenMask 217) (s22696,get4 s22696 0) p22696).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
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
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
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
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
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
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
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
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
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
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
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
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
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
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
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
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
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
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4059 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [14, 19] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4209 := (m.poolC true [14, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4287 := (m.poolC true [19, 41] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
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
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6347 := (m.poolC false [15, 63] [60] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6385 := (m.poolC false [17, 54] [12] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6403 := (m.poolC false [18, 23] [60] 0 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6711 := (m.poolC false [58, 63] [60] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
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
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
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
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  intro h15 h24 h39 h44 h56 h64 h68 h72 h79 h80 h84 h103 h108 h120 h124 h126
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u8 := (R u72 Z353 72)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u62 := (R u126 Z3158 126)
  have good : Claims4 f s22696 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4350,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1193,Z5756,Z1193,Z1193⟩,⟨(R u109 Z2116 109),(R Z7439 u80 80),(R u109 Z2116 109),(R u109 Z2116 109)⟩,(R u124 Z3091 124)⟩,⟨⟨(R u65 Z239 65),Z5014,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1413,(R Z6354 u24 24),Z1413,Z1413⟩,⟨(R u109 Z2322 109),Z7558,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3451⟩,⟨⟨Z510,(R (R Z5212 u15 15) u79 79),Z510,Z510⟩,⟨(R u93 Z1580 93),Z6951,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2526 49),(R Z7726 u64 64),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3679⟩,⟨⟨Z906,(R Z5376 u84 84),Z906,Z906⟩,⟨(R u68 Z1848 68),Z7224,(R u68 Z1848 68),(R u68 Z1848 68)⟩,Z2828,Z4071⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4596,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u93 Z1286 93),Z6066,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R Z2183 u108 108),(R Z7477 u80 80),(R Z2183 u108 108),(R Z2183 u108 108)⟩,(R u126 (R Z3207 u125 125) 126)⟩,⟨⟨Z298,(R (R Z5066 u15 15) u79 79),Z298,Z298⟩,⟨(R u124 Z1449 124),Z6414,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u126 (R u109 Z2361 109) 126),Z7601,(R u126 (R u109 Z2361 109) 126),(R u126 (R u109 Z2361 109) 126)⟩,Z3506⟩,⟨⟨Z562,(R (R Z5236 u15 15) u79 79),Z562,Z562⟩,⟨(R Z1653 u80 80),Z7054,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u49 Z2578 49),Z7770,(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3741⟩,⟨⟨Z980,Z5488,Z980,Z980⟩,⟨Z1934,Z7259,Z1934,Z1934⟩,(R u113 Z2921 113),Z4147⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4922 u15 15) u79 79),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1348,(R Z6174 u80 80),Z1348,Z1348⟩,⟨(R Z2237 u108 108),(R Z7506 u24 24),(R Z2237 u108 108),(R Z2237 u108 108)⟩,(R u126 Z3294 126)⟩,⟨⟨Z406,Z5121,Z406,Z406⟩,⟨(R u93 Z1485 93),(R (R Z6490 u24 24) u64 64),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2435,(R Z7652 u24 24),Z2435,Z2435⟩,Z3572⟩,⟨⟨(R u68 Z605 68),(R (R Z5261 u15 15) u79 79),(R u68 Z605 68),(R u68 Z605 68)⟩,⟨Z1734,Z7096,Z1734,Z1734⟩,(R u113 Z2616 113),Z3823⟩,⟨⟨(R u93 Z1082 93),Z5580,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1973,Z7318,Z1973,Z1973⟩,(R u124 Z2986 124),(R (R Z4209 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4952,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1382,Z6278,Z1382,Z1382⟩,⟨(R (R u44 Z2266 44) u60 60),Z7527,(R (R u44 Z2266 44) u60 60),(R (R u44 Z2266 44) u60 60)⟩,Z3328⟩,⟨⟨Z486,Z5182,Z486,Z486⟩,⟨(R u93 Z1527 93),Z6606,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2507 113),Z7689,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3633⟩,⟨⟨Z722,(R (R Z5298 u15 15) u79 79),Z722,Z722⟩,⟨(R Z1813 u103 103),(R Z7198 u80 80),(R Z1813 u103 103),(R Z1813 u103 103)⟩,(R u56 Z2746 56),Z3875⟩,⟨⟨Z1137,Z5666,Z1137,Z1137⟩,⟨(R u56 (R u39 Z2036 39) 56),(R (R Z7410 u64 64) u80 80),(R u56 (R u39 Z2036 39) 56),(R u56 (R u39 Z2036 39) 56)⟩,(R u124 Z3031 124),(R (R Z4234 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4426,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1198,Z5774,Z1198,Z1198⟩,⟨(R u44 Z2138 44),(R Z7445 u80 80),(R u44 Z2138 44),(R u44 Z2138 44)⟩,(R u124 Z3100 124)⟩,⟨⟨Z267,Z5036,Z267,Z267⟩,⟨Z1418,Z6369,Z1418,Z1418⟩,⟨Z2329,Z7562,Z2329,Z2329⟩,Z3456⟩,⟨⟨(R Z534 u15 15),(R (R Z5217 u15 15) u79 79),(R Z534 u15 15),(R Z534 u15 15)⟩,⟨(R u93 Z1592 93),(R Z6971 u24 24),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2549 113),(R Z7731 u64 64),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3708⟩,⟨⟨Z928,(R Z5411 u84 84),Z928,Z928⟩,⟨Z1856,(R Z7232 u24 24),Z1856,Z1856⟩,(R (R Z2836 u103 103) u120 120),Z4079⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4691,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1304,Z6106,Z1304,Z1304⟩,⟨Z2187,(R Z7484 u80 80),Z2187,Z2187⟩,(R Z3232 u64 64)⟩,⟨⟨(R (R Z321 u8 8) u15 15),(R Z5078 u84 84),(R (R Z321 u8 8) u15 15),(R (R Z321 u8 8) u15 15)⟩,⟨(R u124 Z1458 124),Z6434,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u126 (R u109 Z2365 109) 126),(R Z7634 u24 24),(R u126 (R u109 Z2365 109) 126),(R u126 (R u109 Z2365 109) 126)⟩,Z3530⟩,⟨⟨Z566,(R (R Z5241 u15 15) u79 79),Z566,Z566⟩,⟨(R Z1657 u80 80),(R Z7074 u80 80),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u49 Z2588 49),Z7789,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3761⟩,⟨⟨(R Z986 u84 84),Z5526,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1943,Z7288,Z1943,Z1943⟩,Z2946,Z4170⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4926 u15 15) u79 79),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1355,Z6194,Z1355,Z1355⟩,⟨Z2241,(R Z7510 u24 24),Z2241,Z2241⟩,(R u126 (R u124 Z3302 124) 126)⟩,⟨⟨(R u65 Z440 65),Z5141,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u93 Z1490 93),Z6510,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2469,(R Z7657 u24 24),Z2469,Z2469⟩,Z3589⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z5268 u15 15) u79 79),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1756,(R (R Z7117 u24 24) u64 64),Z1756,Z1756⟩,(R Z2652 u60 60),Z3830⟩,⟨⟨Z1105,Z5601,Z1105,Z1105⟩,⟨(R u39 Z1983 39),(R Z7341 u24 24),(R u39 Z1983 39),(R u39 Z1983 39)⟩,(R u126 Z2991 126),(R (R Z4214 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u72 (R u68 Z174 68) 72),Z4970,(R u72 (R u68 Z174 68) 72),(R u72 (R u68 Z174 68) 72)⟩,⟨Z1394,(R (R Z6302 u24 24) u80 80),Z1394,Z1394⟩,⟨(R u45 Z2299 45),Z7534,(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3373⟩,⟨⟨Z496,(R (R (R Z5195 u15 15) u79 79) u84 84),Z496,Z496⟩,⟨(R u93 Z1531 93),Z6658,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2512 113),(R Z7696 u64 64),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3641⟩,⟨⟨Z796,(R Z5314 u84 84),Z796,Z796⟩,⟨Z1818,(R Z7203 u24 24),Z1818,Z1818⟩,(R u126 Z2768 126),Z3884⟩,⟨⟨Z1144,Z5708,Z1144,Z1144⟩,⟨(R u56 Z2044 56),(R Z7421 u80 80),(R u56 Z2044 56),(R u56 Z2044 56)⟩,(R u124 Z3035 124),(R (R Z4251 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4510,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u72 Z1230 72),Z5806,(R u72 Z1230 72),(R u72 Z1230 72)⟩,⟨(R u44 Z2152 44),(R (R Z7452 u64 64) u80 80),(R u44 Z2152 44),(R u44 Z2152 44)⟩,(R u124 (R Z3104 u108 108) 124)⟩,⟨⟨(R u72 Z276 72),(R (R (R Z5057 u15 15) u79 79) u84 84),(R u72 Z276 72),(R u72 Z276 72)⟩,⟨Z1425,Z6382,Z1425,Z1425⟩,⟨(R u45 Z2334 45),(R Z7572 u24 24),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3472⟩,⟨⟨Z542,(R (R Z5224 u15 15) u79 79),Z542,Z542⟩,⟨(R (R Z1628 u24 24) u64 64),Z6996,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u113 Z2553 113),Z7742,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3727⟩,⟨⟨(R Z933 u84 84),Z5437,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R Z1865 u108 108),Z7239,(R Z1865 u108 108),(R Z1865 u108 108)⟩,(R u56 Z2843 56),Z4096⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z4907,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1323,Z6126,Z1323,Z1323⟩,⟨(R u44 Z2197 44),(R Z7489 u24 24),(R u44 Z2197 44),(R u44 Z2197 44)⟩,Z3237⟩,⟨⟨(R u72 (R u68 Z380 68) 72),Z5096,(R u72 (R u68 Z380 68) 72),(R u72 (R u68 Z380 68) 72)⟩,⟨(R u29 Z1473 29),(R Z6454 u24 24),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2385 45),(R Z7641 u24 24),(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3536⟩,⟨⟨(R u44 Z572 44),(R (R Z5248 u15 15) u79 79),(R u44 Z572 44),(R u44 Z572 44)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z7084,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2602 113),Z7810,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3767⟩,⟨⟨Z998,Z5541,Z998,Z998⟩,⟨Z1948,(R Z7298 u80 80),Z1948,Z1948⟩,(R (R Z2972 u60 60) u62 62),(R (R (R Z4192 u15 15) u79 79) u84 84)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4931 u15 15) u79 79),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1359,(R Z6234 u80 80),Z1359,Z1359⟩,⟨(R u44 Z2247 44),Z7514,(R u44 Z2247 44),(R u44 Z2247 44)⟩,Z3317⟩,⟨⟨Z459,Z5152,Z459,Z459⟩,⟨(R u93 Z1496 93),Z6546,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R Z2485 u80 80),(R Z7675 u24 24),(R Z2485 u80 80),(R Z2485 u80 80)⟩,Z3613⟩,⟨⟨Z694,(R (R Z5276 u15 15) u79 79),Z694,Z694⟩,⟨Z1762,Z7126,Z1762,Z1762⟩,(R u113 Z2708 113),Z3850⟩,⟨⟨(R Z1119 u24 24),Z5611,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R u39 Z1996 39),Z7383,(R u39 Z1996 39),(R u39 Z1996 39)⟩,Z3018,(R (R Z4219 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u68 Z182 68),Z4981,(R u68 Z182 68),(R u68 Z182 68)⟩,⟨Z1405,(R Z6318 u80 80),Z1405,Z1405⟩,⟨(R u45 Z2312 45),(R Z7538 u64 64),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3385⟩,⟨⟨Z500,(R (R (R Z5201 u15 15) u79 79) u84 84),Z500,Z500⟩,⟨(R u126 (R u93 Z1535 93) 126),Z6887,(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨(R u113 Z2516 113),Z7703,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3647⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5342 u84 84),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u44 Z1823 44),Z7209,(R u44 Z1823 44),(R u44 Z1823 44)⟩,(R u126 Z2780 126),Z4052⟩,⟨⟨Z1148,Z5718,Z1148,Z1148⟩,⟨(R u72 Z2071 72),(R (R Z7425 u24 24) u80 80),(R u72 Z2071 72),(R u72 Z2071 72)⟩,Z3051,(R Z4274 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4551,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1254,Z6046,Z1254,Z1254⟩,⟨Z2171,(R Z7462 u80 80),Z2171,Z2171⟩,(R u126 Z3199 126)⟩,⟨⟨(R u72 Z287 72),(R (R Z5061 u15 15) u79 79),(R u72 Z287 72),(R u72 Z287 72)⟩,⟨Z1442,(R Z6402 u24 24),Z1442,Z1442⟩,⟨(R u109 Z2357 109),Z7580,(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3498⟩,⟨⟨Z554,(R (R Z5229 u15 15) u79 79),Z554,Z554⟩,⟨(R (R Z1632 u24 24) u64 64),Z7039,(R (R Z1632 u24 24) u64 64),(R (R Z1632 u24 24) u64 64)⟩,⟨(R u113 Z2557 113),Z7761,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3733⟩,⟨⟨Z959,Z5457,Z959,Z959⟩,⟨(R Z1920 u103 103),Z7246,(R Z1920 u103 103),(R Z1920 u103 103)⟩,(R (R u56 (R Z2864 u24 24) 56) u64 64),(R (R Z4123 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4915,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1330,Z6150,Z1330,Z1330⟩,⟨Z2209,(R Z7501 u24 24),Z2209,Z2209⟩,(R Z3261 u125 125)⟩,⟨⟨(R u72 (R u68 Z392 68) 72),Z5108,(R u72 (R u68 Z392 68) 72),(R u72 (R u68 Z392 68) 72)⟩,⟨(R u29 Z1477 29),(R Z6474 u24 24),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2409 109),(R Z7646 u24 24),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3564⟩,⟨⟨(R u44 Z584 44),(R (R Z5253 u15 15) u79 79),(R u44 Z584 44),(R u44 Z584 44)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z7089,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2612 113),Z7844,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3797⟩,⟨⟨(R u29 Z1044 29),Z5558,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1967,(R Z7308 u24 24),Z1967,Z1967⟩,(R u126 Z2979 126),(R (R Z4200 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4940 u84 84),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1370,Z6254,Z1370,Z1370⟩,⟨(R u44 Z2255 44),Z7522,(R u44 Z2255 44),(R u44 Z2255 44)⟩,Z3323⟩,⟨⟨Z475,Z5160,Z475,Z475⟩,⟨(R u29 Z1503 29),Z6582,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u49 Z2496 49),(R Z7682 u24 24),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3618⟩,⟨⟨(R Z718 u80 80),(R (R Z5284 u15 15) u79 79),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1789,Z7174,Z1789,Z1789⟩,(R Z2731 u125 125),Z3857⟩,⟨⟨Z1131,Z5633,Z1131,Z1131⟩,⟨Z2030,(R Z7402 u80 80),Z2030,Z2030⟩,(R u124 Z3026 124),(R (R Z4228 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4997,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1409,(R Z6342 u80 80),Z1409,Z1409⟩,⟨(R u109 Z2317 109),Z7543,(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3420⟩,⟨⟨Z506,(R (R Z5208 u15 15) u79 79),Z506,Z506⟩,⟨(R u29 Z1557 29),(R Z6944 u80 80),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨Z2522,Z7718,Z2522,Z2522⟩,Z3672⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5363 u84 84),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1830,Z7213,Z1830,Z1830⟩,(R u56 (R u39 Z2795 39) 56),(R Z4058 u84 84)⟩,⟨⟨Z1175,Z5738,Z1175,Z1175⟩,⟨(R u45 Z2084 45),(R (R Z7432 u24 24) u80 80),(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R u124 Z3083 124),Z4334⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4352,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1195,Z5760,Z1195,Z1195⟩,⟨(R u109 Z2121 109),(R Z7440 u80 80),(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R u124 Z3093 124)⟩,⟨⟨Z244,Z5015,Z244,Z244⟩,⟨Z1414,Z6358,Z1414,Z1414⟩,⟨(R u109 Z2324 109),Z7559,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3452⟩,⟨⟨Z511,(R (R Z5213 u15 15) u79 79),Z511,Z511⟩,⟨(R u93 Z1581 93),Z6953,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2530 49),Z7727,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3680⟩,⟨⟨Z907,(R Z5377 u84 84),Z907,Z907⟩,⟨Z1850,Z7225,Z1850,Z1850⟩,Z2831,Z4074⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4602,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u93 Z1287 93),Z6070,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R Z2184 u108 108),(R (R Z7478 u64 64) u80 80),(R Z2184 u108 108),(R Z2184 u108 108)⟩,(R u126 (R Z3208 u125 125) 126)⟩,⟨⟨Z300,(R (R Z5067 u15 15) u79 79),Z300,Z300⟩,⟨Z1451,Z6418,Z1451,Z1451⟩,⟨(R u109 Z2362 109),Z7625,(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3512⟩,⟨⟨(R Z563 u79 79),(R (R Z5237 u15 15) u79 79),(R Z563 u79 79),(R Z563 u79 79)⟩,⟨Z1654,Z7057,Z1654,Z1654⟩,⟨(R u49 Z2579 49),Z7772,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3756⟩,⟨⟨(R Z983 u84 84),Z5489,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1936,Z7278,Z1936,Z1936⟩,(R u113 Z2928 113),Z4156⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4923 u15 15) u79 79),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1349,Z6178,Z1349,Z1349⟩,⟨(R Z2238 u108 108),(R Z7507 u24 24),(R Z2238 u108 108),(R Z2238 u108 108)⟩,(R u124 Z3296 124)⟩,⟨⟨(R u1 Z408 1),Z5122,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u93 Z1486 93),Z6494,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u44 Z2442 44),(R Z7654 u24 24),(R u44 Z2442 44),(R u44 Z2442 44)⟩,Z3581⟩,⟨⟨(R (R Z614 u80 80) u108 108),(R (R Z5262 u15 15) u79 79),(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨Z1735,Z7098,Z1735,Z1735⟩,(R u113 Z2617 113),Z3826⟩,⟨⟨(R u93 Z1083 93),Z5593,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1974,(R Z7320 u24 24),Z1974,Z1974⟩,(R u124 Z2987 124),(R (R Z4210 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4953,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1390,(R Z6290 u64 64),Z1390,Z1390⟩,⟨(R (R u44 Z2267 44) u60 60),(R Z7530 u64 64),(R (R u44 Z2267 44) u60 60),(R (R u44 Z2267 44) u60 60)⟩,Z3335⟩,⟨⟨Z488,Z5186,Z488,Z488⟩,⟨(R u93 Z1528 93),Z6610,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2509 113),Z7691,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3635⟩,⟨⟨Z789,(R (R Z5302 u15 15) u79 79),Z789,Z789⟩,⟨(R Z1814 u103 103),(R Z7200 u80 80),(R Z1814 u103 103),(R Z1814 u103 103)⟩,(R u56 Z2747 56),Z3880⟩,⟨⟨Z1140,Z5675,Z1140,Z1140⟩,⟨(R u56 (R u39 Z2038 39) 56),(R (R Z7411 u24 24) u80 80),(R u56 (R u39 Z2038 39) 56),(R u56 (R u39 Z2038 39) 56)⟩,(R u124 Z3032 124),(R (R Z4235 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4443,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1199,Z5782,Z1199,Z1199⟩,⟨(R u44 Z2139 44),(R Z7447 u80 80),(R u44 Z2139 44),(R u44 Z2139 44)⟩,(R u124 (R Z3101 u108 108) 124)⟩,⟨⟨(R Z269 u8 8),Z5037,(R Z269 u8 8),(R Z269 u8 8)⟩,⟨Z1419,Z6370,Z1419,Z1419⟩,⟨(R u45 Z2330 45),(R Z7563 u64 64),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3458⟩,⟨⟨Z536,(R (R Z5221 u15 15) u79 79),Z536,Z536⟩,⟨(R u93 Z1594 93),(R Z6973 u24 24),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2550 113),Z7733,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3710⟩,⟨⟨(R Z930 u84 84),Z5426,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u68 Z1857 68),(R Z7234 u24 24),(R u68 Z1857 68),(R u68 Z1857 68)⟩,(R (R Z2837 u103 103) u120 120),Z4084⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4904 u15 15) u79 79),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1307,Z6114,Z1307,Z1307⟩,⟨(R Z2188 u108 108),(R (R Z7485 u64 64) u80 80),(R Z2188 u108 108),(R Z2188 u108 108)⟩,(R Z3233 u64 64)⟩,⟨⟨(R u72 Z329 72),(R Z5081 u84 84),(R u72 Z329 72),(R u72 Z329 72)⟩,⟨(R Z1460 u84 84),Z6438,(R Z1460 u84 84),(R Z1460 u84 84)⟩,⟨Z2382,(R Z7637 u24 24),Z2382,Z2382⟩,Z3531⟩,⟨⟨Z568,(R (R Z5242 u15 15) u79 79),Z568,Z568⟩,⟨(R Z1658 u80 80),(R Z7080 u80 80),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u49 Z2589 49),(R Z7793 u64 64),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3762⟩,⟨⟨Z988,Z5527,Z988,Z988⟩,⟨Z1945,Z7290,Z1945,Z1945⟩,(R (R Z2967 u60 60) u62 62),Z4188⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4927 u15 15) u79 79),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1356,Z6198,Z1356,Z1356⟩,⟨(R u44 Z2243 44),(R (R Z7511 u24 24) u64 64),(R u44 Z2243 44),(R u44 Z2243 44)⟩,(R u126 (R u124 Z3303 124) 126)⟩,⟨⟨(R u65 Z446 65),Z5142,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u93 Z1491 93),Z6518,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨Z2475,(R Z7658 u24 24),Z2475,Z2475⟩,Z3591⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z5270 u15 15) u79 79),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1759,Z7118,Z1759,Z1759⟩,(R u124 Z2662 124),Z3832⟩,⟨⟨Z1114,Z5603,Z1114,Z1114⟩,⟨(R u39 Z1984 39),Z7347,(R u39 Z1984 39),(R u39 Z1984 39)⟩,Z2992,(R (R Z4215 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u68 Z176 68),Z4973,(R u68 Z176 68),(R u68 Z176 68)⟩,⟨Z1395,(R Z6306 u80 80),Z1395,Z1395⟩,⟨(R u45 Z2303 45),Z7535,(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3375⟩,⟨⟨Z497,(R (R (R Z5196 u15 15) u79 79) u84 84),Z497,Z497⟩,⟨(R u93 Z1532 93),Z6674,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2513 113),Z7697,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3642⟩,⟨⟨(R (R Z799 u8 8) u15 15),(R Z5317 u84 84),(R (R Z799 u8 8) u15 15),(R (R Z799 u8 8) u15 15)⟩,⟨Z1819,Z7204,Z1819,Z1819⟩,(R u126 Z2769 126),Z3885⟩,⟨⟨Z1145,Z5710,Z1145,Z1145⟩,⟨(R u56 Z2047 56),(R (R Z7422 u64 64) u80 80),(R u56 Z2047 56),(R u56 Z2047 56)⟩,Z3037,(R (R Z4252 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4519,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u72 Z1235 72),Z5810,(R u72 Z1235 72),(R u72 Z1235 72)⟩,⟨Z2156,(R Z7453 u80 80),Z2156,Z2156⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨(R u72 Z277 72),(R (R Z5058 u15 15) u79 79),(R u72 Z277 72),(R u72 Z277 72)⟩,⟨Z1430,Z6385,Z1430,Z1430⟩,⟨(R u45 Z2336 45),(R Z7575 u24 24),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3489⟩,⟨⟨Z546,(R (R Z5225 u15 15) u79 79),Z546,Z546⟩,⟨(R Z1629 u64 64),(R Z7015 u64 64),(R Z1629 u64 64),(R Z1629 u64 64)⟩,⟨(R u113 Z2554 113),Z7743,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3729⟩,⟨⟨Z936,Z5438,Z936,Z936⟩,⟨(R u45 (R u39 Z1873 39) 45),Z7242,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,(R u56 Z2846 56),Z4119⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z4910,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1327,Z6134,Z1327,Z1327⟩,⟨(R u44 Z2198 44),Z7492,(R u44 Z2198 44),(R u44 Z2198 44)⟩,(R Z3258 u125 125)⟩,⟨⟨(R u72 (R u68 Z385 68) 72),Z5097,(R u72 (R u68 Z385 68) 72),(R u72 (R u68 Z385 68) 72)⟩,⟨(R u29 Z1474 29),(R Z6458 u24 24),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 (R u39 Z2393 39) 45),(R (R Z7642 u24 24) u64 64),(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,Z3538⟩,⟨⟨(R u44 Z575 44),(R (R Z5249 u15 15) u79 79),(R u44 Z575 44),(R u44 Z575 44)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z7085,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2603 113),(R Z7811 u64 64),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3773⟩,⟨⟨Z1004,Z5546,Z1004,Z1004⟩,⟨Z1950,(R Z7303 u80 80),Z1950,Z1950⟩,(R u126 (R u124 Z2973 124) 126),(R (R Z4194 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R Z4932 u15 15) u79 79),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1360,Z6238,Z1360,Z1360⟩,⟨(R u44 Z2249 44),Z7518,(R u44 Z2249 44),(R u44 Z2249 44)⟩,Z3318⟩,⟨⟨Z460,Z5156,Z460,Z460⟩,⟨(R (R u93 Z1499 93) u125 125),(R Z6567 u64 64),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R (R Z2486 u80 80) u108 108),(R (R Z7677 u24 24) u64 64),(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩,Z3614⟩,⟨⟨Z695,(R (R Z5278 u15 15) u79 79),Z695,Z695⟩,⟨Z1763,Z7165,Z1763,Z1763⟩,(R u113 Z2714 113),Z3854⟩,⟨⟨(R Z1121 u24 24),Z5618,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R u39 Z1998 39),Z7386,(R u39 Z1998 39),(R u39 Z1998 39)⟩,(R Z3022 u60 60),(R (R Z4220 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u72 (R u68 Z185 68) 72),Z4982,(R u72 (R u68 Z185 68) 72),(R u72 (R u68 Z185 68) 72)⟩,⟨Z1406,(R Z6326 u80 80),Z1406,Z1406⟩,⟨(R u109 Z2313 109),Z7540,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3386⟩,⟨⟨Z501,(R (R (R Z5202 u15 15) u79 79) u84 84),Z501,Z501⟩,⟨(R u126 (R u93 Z1536 93) 126),(R (R Z6934 u24 24) u80 80),(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,⟨(R u113 Z2517 113),(R Z7704 u64 64),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3649⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5347 u84 84),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1824,Z7210,Z1824,Z1824⟩,(R Z2783 u120 120),(R (R Z4054 u15 15) u79 79)⟩,⟨⟨Z1167,Z5720,Z1167,Z1167⟩,⟨(R u72 Z2074 72),(R (R Z7428 u24 24) u80 80),(R u72 Z2074 72),(R u72 Z2074 72)⟩,(R u124 Z3079 124),(R Z4275 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4564,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u29 Z1255 29),Z6050,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2179,(R Z7464 u80 80),Z2179,Z2179⟩,(R u126 Z3201 126)⟩,⟨⟨(R u72 Z288 72),(R (R Z5062 u15 15) u79 79),(R u72 Z288 72),(R u72 Z288 72)⟩,⟨(R u124 Z1443 124),(R Z6403 u24 24),(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u126 (R u109 Z2358 109) 126),Z7584,(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩,Z3500⟩,⟨⟨(R Z559 u79 79),(R (R Z5230 u15 15) u79 79),(R Z559 u79 79),(R Z559 u79 79)⟩,⟨Z1637,Z7040,Z1637,Z1637⟩,⟨(R u113 Z2558 113),(R Z7762 u64 64),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3735⟩,⟨⟨Z960,Z5459,Z960,Z960⟩,⟨Z1924,(R Z7247 u64 64),Z1924,Z1924⟩,(R (R u56 (R Z2865 u24 24) 56) u64 64),(R (R Z4124 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4916,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1336,Z6154,Z1336,Z1336⟩,⟨Z2233,(R Z7502 u24 24),Z2233,Z2233⟩,(R Z3263 u125 125)⟩,⟨⟨(R u72 Z395 72),Z5110,(R u72 Z395 72),(R u72 Z395 72)⟩,⟨(R u29 Z1481 29),(R Z6478 u24 24),(R u29 Z1481 29),(R u29 Z1481 29)⟩,⟨(R u109 Z2411 109),(R Z7647 u24 24),(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3566⟩,⟨⟨(R u68 Z593 68),(R (R Z5257 u15 15) u79 79),(R u68 Z593 68),(R u68 Z593 68)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z7091,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2613 113),(R Z7847 u64 64),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3799⟩,⟨⟨(R u93 Z1070 93),Z5566,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1969,Z7311,Z1969,Z1969⟩,(R u126 (R u124 Z2983 124) 126),(R (R Z4202 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4945 u84 84),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1375,Z6258,Z1375,Z1375⟩,⟨(R u44 Z2257 44),Z7523,(R u44 Z2257 44),(R u44 Z2257 44)⟩,Z3324⟩,⟨⟨Z478,Z5172,Z478,Z478⟩,⟨(R u29 Z1505 29),Z6586,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2499 49),(R (R Z7684 u24 24) u64 64),(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3619⟩,⟨⟨(R Z719 u80 80),(R (R Z5292 u15 15) u79 79),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1799,(R Z7189 u80 80),Z1799,Z1799⟩,Z2734,Z3861⟩,⟨⟨Z1132,Z5638,Z1132,Z1132⟩,⟨(R u39 Z2031 39),(R Z7403 u80 80),(R u39 Z2031 39),(R u39 Z2031 39)⟩,(R u124 Z3028 124),(R (R Z4230 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z221 65),Z5005,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1410,(R (R Z6346 u64 64) u80 80),Z1410,Z1410⟩,⟨(R u109 Z2318 109),Z7544,(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3422⟩,⟨⟨Z507,(R (R Z5209 u15 15) u79 79),Z507,Z507⟩,⟨(R u29 Z1564 29),Z6946,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2523 49),Z7719,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3674⟩,⟨⟨Z883,(R Z5368 u84 84),Z883,Z883⟩,⟨(R u44 Z1832 44),(R Z7215 u24 24),(R u44 Z1832 44),(R u44 Z1832 44)⟩,(R u56 Z2796 56),(R Z4059 u84 84)⟩,⟨⟨Z1179,Z5746,Z1179,Z1179⟩,⟨(R u45 Z2089 45),(R (R (R Z7433 u24 24) u64 64) u80 80),(R u45 Z2089 45),(R u45 Z2089 45)⟩,(R u124 Z3085 124),Z4336⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4368,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1196,Z5768,Z1196,Z1196⟩,⟨(R u109 Z2122 109),(R Z7442 u80 80),(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R u124 Z3096 124)⟩,⟨⟨Z247,Z5022,Z247,Z247⟩,⟨Z1415,Z6362,Z1415,Z1415⟩,⟨(R u109 Z2326 109),(R Z7560 u64 64),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3454⟩,⟨⟨Z512,(R (R Z5215 u15 15) u79 79),Z512,Z512⟩,⟨(R u93 Z1583 93),Z6954,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2531 49),Z7728,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3682⟩,⟨⟨Z926,(R Z5381 u84 84),Z926,Z926⟩,⟨(R u68 Z1851 68),(R Z7226 u64 64),(R u68 Z1851 68),(R u68 Z1851 68)⟩,(R (R Z2834 u103 103) u120 120),Z4075⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4619,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u93 Z1292 93),Z6078,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R Z2185 u108 108),(R Z7481 u80 80),(R Z2185 u108 108),(R Z2185 u108 108)⟩,(R u126 (R Z3209 u125 125) 126)⟩,⟨⟨(R u39 Z316 39),(R (R Z5068 u15 15) u79 79),(R u39 Z316 39),(R u39 Z316 39)⟩,⟨(R u124 Z1452 124),Z6426,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u126 (R u109 Z2363 109) 126),(R Z7629 u64 64),(R u126 (R u109 Z2363 109) 126),(R u126 (R u109 Z2363 109) 126)⟩,Z3527⟩,⟨⟨(R Z564 u79 79),(R (R Z5238 u15 15) u79 79),(R Z564 u79 79),(R Z564 u79 79)⟩,⟨(R Z1655 u80 80),(R Z7068 u80 80),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u49 Z2586 49),(R Z7775 u64 64),(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3758⟩,⟨⟨(R Z984 u84 84),Z5502,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1937,Z7281,Z1937,Z1937⟩,(R u113 Z2934 113),Z4164⟩⟩,⟨⟨⟨Z88,(R (R Z4924 u15 15) u79 79),Z88,Z88⟩,⟨Z1353,Z6182,Z1353,Z1353⟩,⟨(R Z2239 u108 108),(R Z7508 u24 24),(R Z2239 u108 108),(R Z2239 u108 108)⟩,(R u124 Z3297 124)⟩,⟨⟨(R u1 Z421 1),Z5133,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R u93 Z1487 93),Z6498,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u44 Z2453 44),(R Z7655 u24 24),(R u44 Z2453 44),(R u44 Z2453 44)⟩,Z3582⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z5263 u15 15) u79 79),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1736,(R Z7108 u24 24),Z1736,Z1736⟩,Z2628,Z3827⟩,⟨⟨Z1091,Z5598,Z1091,Z1091⟩,⟨Z1975,(R Z7332 u24 24),Z1975,Z1975⟩,(R u124 Z2988 124),(R (R Z4211 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4954,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1392,(R Z6294 u80 80),Z1392,Z1392⟩,⟨(R (R u44 Z2268 44) u60 60),Z7531,(R (R u44 Z2268 44) u60 60),(R (R u44 Z2268 44) u60 60)⟩,Z3337⟩,⟨⟨Z489,(R (R (R Z5193 u15 15) u79 79) u84 84),Z489,Z489⟩,⟨(R u93 Z1529 93),(R Z6626 u64 64),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u113 Z2510 113),Z7693,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3637⟩,⟨⟨Z790,(R (R Z5306 u15 15) u79 79),Z790,Z790⟩,⟨Z1815,(R (R Z7201 u64 64) u80 80),Z1815,Z1815⟩,(R u56 Z2750 56),Z3881⟩,⟨⟨Z1142,Z5697,Z1142,Z1142⟩,⟨Z2041,(R Z7419 u80 80),Z2041,Z2041⟩,(R u124 Z3033 124),(R (R Z4236 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4470,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1200,Z5797,Z1200,Z1200⟩,⟨(R u44 Z2150 44),(R Z7448 u80 80),(R u44 Z2150 44),(R u44 Z2150 44)⟩,(R u124 (R Z3102 u108 108) 124)⟩,⟨⟨(R Z270 u8 8),Z5046,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1421,Z6371,Z1421,Z1421⟩,⟨(R u45 Z2331 45),(R Z7567 u24 24),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3470⟩,⟨⟨(R Z537 u15 15),(R (R Z5222 u15 15) u79 79),(R Z537 u15 15),(R Z537 u15 15)⟩,⟨Z1606,Z6986,Z1606,Z1606⟩,⟨(R u113 Z2551 113),Z7735,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3725⟩,⟨⟨(R Z931 u84 84),Z5433,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u68 Z1860 68),(R Z7236 u24 24),(R u68 Z1860 68),(R u68 Z1860 68)⟩,(R (R Z2838 u103 103) u120 120),Z4088⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4905 u84 84),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1321,Z6118,Z1321,Z1321⟩,⟨Z2189,(R Z7486 u80 80),Z2189,Z2189⟩,(R Z3234 u64 64)⟩,⟨⟨(R u72 Z332 72),(R Z5083 u84 84),(R u72 Z332 72),(R u72 Z332 72)⟩,⟨(R u29 Z1468 29),Z6442,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2383 45),(R Z7638 u24 24),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3533⟩,⟨⟨(R u44 Z569 44),(R (R Z5246 u15 15) u79 79),(R u44 Z569 44),(R u44 Z569 44)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z7082,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2590 49),(R Z7795 u64 64),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3763⟩,⟨⟨Z991,Z5531,Z991,Z991⟩,⟨Z1946,(R Z7294 u80 80),Z1946,Z1946⟩,(R (R Z2969 u60 60) u62 62),(R (R (R Z4190 u15 15) u79 79) u84 84)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z4928 u15 15) u79 79),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1357,Z6202,Z1357,Z1357⟩,⟨(R u44 Z2244 44),Z7512,(R u44 Z2244 44),(R u44 Z2244 44)⟩,(R u126 Z3306 126)⟩,⟨⟨(R u65 Z447 65),Z5148,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u93 Z1493 93),Z6534,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R (R Z2483 u80 80) u108 108),(R (R Z7659 u24 24) u64 64),(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩,Z3594⟩,⟨⟨Z671,(R (R Z5271 u15 15) u79 79),Z671,Z671⟩,⟨Z1760,Z7119,Z1760,Z1760⟩,(R u124 Z2668 124),Z3847⟩,⟨⟨(R Z1117 u24 24),Z5608,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R u39 Z1987 39),Z7349,(R u39 Z1987 39),(R u39 Z1987 39)⟩,Z2999,(R (R Z4216 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u72 (R u68 Z178 68) 72),Z4974,(R u72 (R u68 Z178 68) 72),(R u72 (R u68 Z178 68) 72)⟩,⟨Z1396,(R Z6310 u80 80),Z1396,Z1396⟩,⟨(R u45 Z2304 45),Z7536,(R u45 Z2304 45),(R u45 Z2304 45)⟩,Z3376⟩,⟨⟨Z498,(R (R (R Z5197 u15 15) u79 79) u84 84),Z498,Z498⟩,⟨(R u126 (R u93 Z1533 93) 126),Z6694,(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,⟨(R u113 Z2514 113),Z7701,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3644⟩,⟨⟨(R (R Z802 u8 8) u15 15),(R Z5322 u84 84),(R (R Z802 u8 8) u15 15),(R (R Z802 u8 8) u15 15)⟩,⟨(R u44 Z1820 44),Z7206,(R u44 Z1820 44),(R u44 Z1820 44)⟩,(R u126 Z2777 126),Z3886⟩,⟨⟨Z1146,Z5711,Z1146,Z1146⟩,⟨Z2067,(R (R Z7423 u24 24) u80 80),Z2067,Z2067⟩,Z3042,(R Z4254 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4527,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u72 Z1241 72),Z5846,(R u72 Z1241 72),(R u72 Z1241 72)⟩,⟨Z2161,(R Z7459 u80 80),Z2161,Z2161⟩,(R u126 Z3195 126)⟩,⟨⟨(R u72 Z284 72),(R (R Z5059 u15 15) u79 79),(R u72 Z284 72),(R u72 Z284 72)⟩,⟨(R Z1437 u60 60),Z6386,(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨(R u45 Z2338 45),(R Z7576 u24 24),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3493⟩,⟨⟨Z547,(R (R Z5226 u15 15) u79 79),Z547,Z547⟩,⟨(R (R Z1630 u24 24) u64 64),Z7029,(R (R Z1630 u24 24) u64 64),(R (R Z1630 u24 24) u64 64)⟩,⟨(R u113 Z2555 113),Z7744,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3730⟩,⟨⟨Z941,Z5449,Z941,Z941⟩,⟨(R u109 Z1905 109),Z7244,(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R u56 Z2852 56),Z4120⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z4911,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1328,Z6138,Z1328,Z1328⟩,⟨(R u44 Z2199 44),Z7493,(R u44 Z2199 44),(R u44 Z2199 44)⟩,(R Z3259 u125 125)⟩,⟨⟨(R u72 (R u68 Z386 68) 72),Z5105,(R u72 (R u68 Z386 68) 72),(R u72 (R u68 Z386 68) 72)⟩,⟨(R u29 Z1475 29),(R Z6462 u24 24),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u45 Z2394 45),(R Z7643 u24 24),(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3540⟩,⟨⟨(R u44 Z578 44),(R (R Z5251 u15 15) u79 79),(R u44 Z578 44),(R u44 Z578 44)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z7086,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2604 113),(R Z7816 u64 64),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3793⟩,⟨⟨(R (R Z1010 u4 4) u24 24),Z5550,(R (R Z1010 u4 4) u24 24),(R (R Z1010 u4 4) u24 24)⟩,⟨Z1962,(R Z7305 u80 80),Z1962,Z1962⟩,(R u124 Z2975 124),(R (R Z4198 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R Z4936 u15 15) u79 79),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1368,Z6242,Z1368,Z1368⟩,⟨(R u44 Z2251 44),Z7519,(R u44 Z2251 44),(R u44 Z2251 44)⟩,Z3319⟩,⟨⟨Z471,Z5158,Z471,Z471⟩,⟨(R u29 Z1501 29),Z6570,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R (R Z2487 u80 80) u108 108),(R Z7680 u24 24),(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩,Z3615⟩,⟨⟨Z696,(R (R Z5279 u15 15) u79 79),Z696,Z696⟩,⟨Z1765,Z7170,Z1765,Z1765⟩,(R u113 Z2719 113),Z3855⟩,⟨⟨Z1122,Z5620,Z1122,Z1122⟩,⟨(R u39 Z2001 39),Z7390,(R u39 Z2001 39),(R u39 Z2001 39)⟩,(R Z3023 u60 60),(R (R Z4226 u15 15) u79 79)⟩⟩,⟨⟨⟨(R (R u68 Z191 68) u84 84),Z4986,(R (R u68 Z191 68) u84 84),(R (R u68 Z191 68) u84 84)⟩,⟨Z1407,(R Z6334 u80 80),Z1407,Z1407⟩,⟨(R u109 Z2314 109),Z7541,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3413⟩,⟨⟨Z503,(R (R (R Z5203 u15 15) u79 79) u84 84),Z503,Z503⟩,⟨(R u29 Z1554 29),(R Z6935 u80 80),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2519 113),Z7708,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3651⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5353 u84 84),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u44 Z1826 44),Z7211,(R u44 Z1826 44),(R u44 Z1826 44)⟩,Z2787,(R (R Z4055 u15 15) u79 79)⟩,⟨⟨(R Z1170 u24 24),Z5732,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R (R Z2077 u103 103) u120 120),(R (R Z7429 u24 24) u80 80),(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,(R u124 Z3080 124),(R Z4278 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4568,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u29 Z1261 29),(R Z6054 u24 24),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z2180,(R Z7466 u80 80),Z2180,Z2180⟩,(R u126 (R Z3205 u125 125) 126)⟩,⟨⟨(R u72 Z289 72),(R (R Z5063 u15 15) u79 79),(R u72 Z289 72),(R u72 Z289 72)⟩,⟨Z1445,Z6406,Z1445,Z1445⟩,⟨(R u109 Z2359 109),(R Z7587 u64 64),(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3503⟩,⟨⟨(R Z560 u79 79),(R (R Z5234 u15 15) u79 79),(R Z560 u79 79),(R Z560 u79 79)⟩,⟨Z1639,Z7042,Z1639,Z1639⟩,⟨Z2575,Z7763,Z2575,Z2575⟩,Z3738⟩,⟨⟨Z962,Z5467,Z962,Z962⟩,⟨Z1928,Z7248,Z1928,Z1928⟩,(R (R u56 (R Z2866 u24 24) 56) u64 64),(R Z4126 u84 84)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4920,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1345,Z6162,Z1345,Z1345⟩,⟨Z2235,(R Z7503 u24 24),Z2235,Z2235⟩,(R u126 (R u124 Z3291 124) 126)⟩,⟨⟨(R u72 (R u68 Z398 68) 72),Z5117,(R u72 (R u68 Z398 68) 72),(R u72 (R u68 Z398 68) 72)⟩,⟨(R u29 Z1483 29),(R Z6482 u24 24),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2420 109),(R Z7648 u24 24),(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3568⟩,⟨⟨Z594,(R (R Z5258 u15 15) u79 79),Z594,Z594⟩,⟨Z1712,Z7092,Z1712,Z1712⟩,⟨(R u113 Z2614 113),Z7849,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3800⟩,⟨⟨(R u93 Z1076 93),Z5567,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1971,Z7312,Z1971,Z1971⟩,(R u126 (R u124 Z2984 124) 126),(R (R Z4206 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4946 u84 84),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1380,Z6262,Z1380,Z1380⟩,⟨(R u44 Z2260 44),Z7525,(R u44 Z2260 44),(R u44 Z2260 44)⟩,Z3325⟩,⟨⟨Z481,Z5173,Z481,Z481⟩,⟨(R u29 Z1506 29),Z6594,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u49 Z2505 49),(R Z7685 u24 24),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3620⟩,⟨⟨(R Z720 u80 80),(R (R Z5293 u15 15) u79 79),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨Z1800,(R Z7191 u80 80),Z1800,Z1800⟩,(R u56 Z2737 56),Z3866⟩,⟨⟨Z1133,Z5646,Z1133,Z1133⟩,⟨(R u39 Z2032 39),(R Z7407 u80 80),(R u39 Z2032 39),(R u39 Z2032 39)⟩,(R u124 Z3029 124),(R (R Z4231 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z226 65),Z5006,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1411,(R (R Z6347 u64 64) u80 80),Z1411,Z1411⟩,⟨(R u109 Z2319 109),(R Z7545 u64 64),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3427⟩,⟨⟨Z508,(R (R Z5210 u15 15) u79 79),Z508,Z508⟩,⟨(R u29 Z1566 29),(R Z6947 u24 24),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2524 49),Z7723,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3675⟩,⟨⟨Z894,(R Z5373 u84 84),Z894,Z894⟩,⟨(R u44 Z1835 44),Z7216,(R u44 Z1835 44),(R u44 Z1835 44)⟩,(R u56 (R u39 Z2797 39) 56),Z4063⟩,⟨⟨Z1180,Z5754,Z1180,Z1180⟩,⟨(R u45 Z2090 45),(R Z7434 u80 80),(R u45 Z2090 45),(R u45 Z2090 45)⟩,(R u124 Z3087 124),Z4343⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4418,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1197,Z5769,Z1197,Z1197⟩,⟨Z2136,(R (R Z7443 u64 64) u80 80),Z2136,Z2136⟩,(R u124 (R Z3099 u108 108) 124)⟩,⟨⟨Z265,Z5028,Z265,Z265⟩,⟨Z1416,Z6366,Z1416,Z1416⟩,⟨(R (R u109 Z2328 109) u125 125),Z7561,(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩,Z3455⟩,⟨⟨Z522,(R (R Z5216 u15 15) u79 79),Z522,Z522⟩,⟨(R u93 Z1590 93),Z6955,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2532 49),(R Z7729 u64 64),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3684⟩,⟨⟨Z927,(R Z5397 u84 84),Z927,Z927⟩,⟨(R u68 Z1854 68),(R Z7227 u24 24),(R u68 Z1854 68),(R u68 Z1854 68)⟩,(R Z2835 u120 120),Z4078⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4672,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u93 Z1293 93),Z6082,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R Z2186 u108 108),(R Z7483 u80 80),(R Z2186 u108 108),(R Z2186 u108 108)⟩,Z3211⟩,⟨⟨(R u39 Z319 39),(R (R Z5072 u15 15) u79 79),(R u39 Z319 39),(R u39 Z319 39)⟩,⟨(R u124 Z1455 124),Z6430,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u109 Z2364 109),(R Z7633 u24 24),(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3528⟩,⟨⟨Z565,(R (R Z5240 u15 15) u79 79),Z565,Z565⟩,⟨(R Z1656 u80 80),(R (R Z7070 u24 24) u80 80),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u49 Z2587 49),Z7785,(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3759⟩,⟨⟨(R Z985 u84 84),Z5516,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1940,Z7285,Z1940,Z1940⟩,(R Z2942 u125 125),Z4168⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z4925 u15 15) u79 79),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1354,(R Z6186 u24 24),Z1354,Z1354⟩,⟨(R Z2240 u108 108),(R Z7509 u24 24),(R Z2240 u108 108),(R Z2240 u108 108)⟩,Z3300⟩,⟨⟨(R u65 Z434 65),Z5138,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u93 Z1489 93),Z6502,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R Z2459 u64 64),(R Z7656 u24 24),(R Z2459 u64 64),(R Z2459 u64 64)⟩,Z3585⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z5267 u15 15) u79 79),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1749,(R Z7109 u24 24),Z1749,Z1749⟩,(R u56 Z2647 56),Z3829⟩,⟨⟨Z1095,Z5599,Z1095,Z1095⟩,⟨Z1976,(R Z7337 u24 24),Z1976,Z1976⟩,(R u126 Z2990 126),(R (R Z4212 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u72 (R u68 Z172 68) 72),Z4959,(R u72 (R u68 Z172 68) 72),(R u72 (R u68 Z172 68) 72)⟩,⟨Z1393,(R Z6298 u80 80),Z1393,Z1393⟩,⟨(R u45 Z2297 45),Z7533,(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3339⟩,⟨⟨Z492,(R (R (R Z5194 u15 15) u79 79) u84 84),Z492,Z492⟩,⟨(R u126 (R u93 Z1530 93) 126),Z6654,(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨(R u113 Z2511 113),Z7695,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3639⟩,⟨⟨Z793,(R Z5313 u84 84),Z793,Z793⟩,⟨(R Z1817 u103 103),Z7202,(R Z1817 u103 103),(R Z1817 u103 103)⟩,(R Z2759 u62 62),Z3882⟩,⟨⟨Z1143,Z5701,Z1143,Z1143⟩,⟨(R u56 Z2042 56),(R Z7420 u80 80),(R u56 Z2042 56),(R u56 Z2042 56)⟩,(R u124 Z3034 124),(R (R Z4250 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4487,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1229,Z5801,Z1229,Z1229⟩,⟨(R u44 Z2151 44),(R Z7451 u80 80),(R u44 Z2151 44),(R u44 Z2151 44)⟩,(R u124 (R Z3103 u108 108) 124)⟩,⟨⟨(R u72 Z275 72),Z5050,(R u72 Z275 72),(R u72 Z275 72)⟩,⟨Z1424,Z6378,Z1424,Z1424⟩,⟨(R u45 Z2333 45),(R Z7569 u24 24),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3471⟩,⟨⟨Z541,(R (R Z5223 u15 15) u79 79),Z541,Z541⟩,⟨(R Z1627 u24 24),(R Z6991 u64 64),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2552 113),(R Z7740 u64 64),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3726⟩,⟨⟨(R Z932 u84 84),Z5436,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u68 Z1863 68),(R (R Z7237 u24 24) u64 64),(R u68 Z1863 68),(R u68 Z1863 68)⟩,(R u56 Z2841 56),Z4094⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4906,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1322,(R Z6122 u24 24),Z1322,Z1322⟩,⟨(R u44 Z2191 44),(R (R Z7488 u64 64) u80 80),(R u44 Z2191 44),(R u44 Z2191 44)⟩,(R Z3235 u64 64)⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z5095,(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,⟨(R u29 Z1470 29),(R Z6450 u24 24),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 (R u39 Z2384 39) 45),(R Z7640 u24 24),(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,Z3534⟩,⟨⟨Z571,(R (R Z5247 u15 15) u79 79),Z571,Z571⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z7083 u24 24),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2591 49),Z7804,(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3764⟩,⟨⟨Z993,Z5532,Z993,Z993⟩,⟨Z1947,(R Z7296 u80 80),Z1947,Z1947⟩,(R Z2970 u60 60),(R (R (R Z4191 u15 15) u79 79) u84 84)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z4930 u15 15) u79 79),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1358,Z6210,Z1358,Z1358⟩,⟨(R u44 Z2246 44),Z7513,(R u44 Z2246 44),(R u44 Z2246 44)⟩,(R u124 Z3309 124)⟩,⟨⟨Z455,Z5150,Z455,Z455⟩,⟨(R u93 Z1494 93),Z6538,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R (R Z2484 u80 80) u108 108),(R Z7674 u24 24),(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩,Z3596⟩,⟨⟨Z682,(R (R Z5272 u15 15) u79 79),Z682,Z682⟩,⟨Z1761,Z7125,Z1761,Z1761⟩,(R (R Z2677 u84 84) u120 120),Z3848⟩,⟨⟨(R Z1118 u24 24),Z5610,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨(R u39 Z1990 39),Z7364,(R u39 Z1990 39),(R u39 Z1990 39)⟩,Z3015,(R (R Z4218 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u72 (R u68 Z180 68) 72),Z4978,(R u72 (R u68 Z180 68) 72),(R u72 (R u68 Z180 68) 72)⟩,⟨Z1400,(R Z6314 u80 80),Z1400,Z1400⟩,⟨(R u45 Z2305 45),Z7537,(R u45 Z2305 45),(R u45 Z2305 45)⟩,Z3382⟩,⟨⟨Z499,(R (R (R Z5198 u15 15) u79 79) u84 84),Z499,Z499⟩,⟨(R u93 Z1534 93),(R Z6711 u64 64),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2515 113),Z7702,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3645⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5335 u84 84),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1821,Z7207,Z1821,Z1821⟩,(R u126 Z2778 126),Z4050⟩,⟨⟨Z1147,Z5716,Z1147,Z1147⟩,⟨(R u72 Z2069 72),(R (R Z7424 u24 24) u80 80),(R u72 Z2069 72),(R u72 Z2069 72)⟩,Z3044,(R Z4266 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4531,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z1249 u84 84) u120 120),(R Z6042 u80 80),(R (R Z1249 u84 84) u120 120),(R (R Z1249 u84 84) u120 120)⟩,⟨Z2170,(R (R Z7460 u64 64) u80 80),Z2170,Z2170⟩,(R u126 Z3198 126)⟩,⟨⟨(R u72 Z285 72),(R (R Z5060 u15 15) u79 79),(R u72 Z285 72),(R u72 Z285 72)⟩,⟨Z1440,Z6394,Z1440,Z1440⟩,⟨(R u109 Z2356 109),(R (R Z7577 u24 24) u64 64),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3496⟩,⟨⟨Z548,(R (R Z5228 u15 15) u79 79),Z548,Z548⟩,⟨(R (R Z1631 u24 24) u64 64),(R Z7030 u64 64),(R (R Z1631 u24 24) u64 64),(R (R Z1631 u24 24) u64 64)⟩,⟨(R u113 Z2556 113),(R Z7747 u64 64),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3732⟩,⟨⟨Z958,Z5454,Z958,Z958⟩,⟨(R u109 Z1906 109),Z7245,(R u109 Z1906 109),(R u109 Z1906 109)⟩,(R u56 (R Z2863 u24 24) 56),(R (R Z4122 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z4912,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1329,Z6146,Z1329,Z1329⟩,⟨Z2203,Z7497,Z2203,Z2203⟩,(R Z3260 u125 125)⟩,⟨⟨(R u72 (R u68 Z391 68) 72),Z5106,(R u72 (R u68 Z391 68) 72),(R u72 (R u68 Z391 68) 72)⟩,⟨(R u29 Z1476 29),(R Z6470 u24 24),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u45 (R u39 Z2396 39) 45),(R Z7644 u24 24),(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩,Z3563⟩,⟨⟨(R u44 Z581 44),(R (R Z5252 u15 15) u79 79),(R u44 Z581 44),(R u44 Z581 44)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z7087,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2605 113),Z7835,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3794⟩,⟨⟨Z1042,Z5554,Z1042,Z1042⟩,⟨Z1966,(R (R Z7306 u64 64) u80 80),Z1966,Z1966⟩,(R u124 Z2976 124),(R (R Z4199 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z4937 u84 84),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1369,(R Z6246 u24 24),Z1369,Z1369⟩,⟨(R u44 Z2253 44),(R Z7521 u64 64),(R u44 Z2253 44),(R u44 Z2253 44)⟩,Z3320⟩,⟨⟨Z472,Z5159,Z472,Z472⟩,⟨(R u29 Z1502 29),Z6578,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u49 Z2492 49),(R (R Z7681 u24 24) u64 64),(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3617⟩,⟨⟨Z714,(R (R Z5280 u15 15) u79 79),Z714,Z714⟩,⟨(R u39 Z1770 39),(R Z7173 u80 80),(R u39 Z1770 39),(R u39 Z1770 39)⟩,(R u113 Z2726 113),Z3856⟩,⟨⟨Z1128,Z5632,Z1128,Z1128⟩,⟨(R u39 Z2002 39),(R (R Z7399 u24 24) u80 80),(R u39 Z2002 39),(R u39 Z2002 39)⟩,(R Z3024 u60 60),(R (R Z4227 u15 15) u79 79)⟩⟩,⟨⟨⟨Z194,Z4996,Z194,Z194⟩,⟨Z1408,(R Z6338 u80 80),Z1408,Z1408⟩,⟨(R u109 Z2315 109),Z7542,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3417⟩,⟨⟨Z504,(R (R (R Z5207 u15 15) u79 79) u84 84),Z504,Z504⟩,⟨(R u29 Z1555 29),(R Z6941 u80 80),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2521 113),(R Z7711 u64 64),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3671⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5358 u84 84),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u44 Z1829 44),Z7212,(R u44 Z1829 44),(R u44 Z1829 44)⟩,(R u56 (R u39 Z2790 39) 56),(R (R Z4056 u15 15) u79 79)⟩,⟨⟨(R Z1172 u24 24),Z5733,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z2083,(R (R Z7430 u24 24) u80 80),Z2083,Z2083⟩,(R u124 Z3082 124),(R Z4287 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4587,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u93 Z1281 93),Z6062,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2182,(R (R Z7467 u64 64) u80 80),Z2182,Z2182⟩,(R u126 (R Z3206 u125 125) 126)⟩,⟨⟨Z293,(R (R Z5064 u15 15) u79 79),Z293,Z293⟩,⟨(R u124 Z1446 124),Z6410,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u109 Z2360 109),Z7597,(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3505⟩,⟨⟨(R Z561 u79 79),(R (R Z5235 u15 15) u79 79),(R Z561 u79 79),(R Z561 u79 79)⟩,⟨Z1650,Z7051,Z1650,Z1650⟩,⟨(R u49 Z2577 49),(R Z7765 u64 64),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3739⟩,⟨⟨Z979,Z5476,Z979,Z979⟩,⟨Z1931,Z7251,Z1931,Z1931⟩,(R u49 Z2895 49),Z4146⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z4921 u15 15) u79 79) u84 84),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1347,Z6170,Z1347,Z1347⟩,⟨(R Z2236 u108 108),(R Z7504 u24 24),(R Z2236 u108 108),(R Z2236 u108 108)⟩,(R u126 Z3293 126)⟩,⟨⟨(R (R u72 Z403 72) u80 80),Z5120,(R (R u72 Z403 72) u80 80),(R (R u72 Z403 72) u80 80)⟩,⟨(R u93 Z1484 93),(R Z6486 u24 24),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R (R Z2433 u79 79) u103 103),(R (R Z7651 u24 24) u64 64),(R (R Z2433 u79 79) u103 103),(R (R Z2433 u79 79) u103 103)⟩,Z3569⟩,⟨⟨(R u68 Z599 68),(R (R Z5259 u15 15) u79 79),(R u68 Z599 68),(R u68 Z599 68)⟩,⟨Z1723,Z7093,Z1723,Z1723⟩,(R u113 Z2615 113),Z3813⟩,⟨⟨(R u93 Z1077 93),Z5576,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1972,Z7316,Z1972,Z1972⟩,(R u126 (R u124 Z2985 124) 126),(R (R Z4207 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4947 u84 84),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1381,Z6270,Z1381,Z1381⟩,⟨(R (R u44 Z2265 44) u60 60),Z7526,(R (R u44 Z2265 44) u60 60),(R (R u44 Z2265 44) u60 60)⟩,Z3326⟩,⟨⟨Z483,Z5177,Z483,Z483⟩,⟨(R u29 Z1508 29),(R Z6599 u64 64),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u113 Z2506 113),Z7688,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3632⟩,⟨⟨(R Z721 u80 80),(R (R Z5297 u15 15) u79 79),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R Z1812 u103 103),(R Z7197 u80 80),(R Z1812 u103 103),(R Z1812 u103 103)⟩,(R u56 Z2738 56),Z3868⟩,⟨⟨Z1134,Z5658,Z1134,Z1134⟩,⟨(R u56 (R u39 Z2033 39) 56),(R Z7409 u80 80),(R u56 (R u39 Z2033 39) 56),(R u56 (R u39 Z2033 39) 56)⟩,(R u124 Z3030 124),(R (R Z4232 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z227 65),Z5007,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1412,Z6350,Z1412,Z1412⟩,⟨(R u109 Z2321 109),Z7553,(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3430⟩,⟨⟨Z509,(R (R Z5211 u15 15) u79 79),Z509,Z509⟩,⟨(R u29 Z1568 29),Z6950,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2525 49),Z7725,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3677⟩,⟨⟨Z897,(R Z5375 u84 84),Z897,Z897⟩,⟨Z1847,Z7223,Z1847,Z1847⟩,(R u39 Z2807 39),Z4064⟩,⟨⟨Z1181,Z5755,Z1181,Z1181⟩,⟨(R u109 Z2110 109),(R Z7435 u80 80),(R u109 Z2110 109),(R u109 Z2110 109)⟩,(R u124 Z3089 124),Z4344⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22696 ok22696)
