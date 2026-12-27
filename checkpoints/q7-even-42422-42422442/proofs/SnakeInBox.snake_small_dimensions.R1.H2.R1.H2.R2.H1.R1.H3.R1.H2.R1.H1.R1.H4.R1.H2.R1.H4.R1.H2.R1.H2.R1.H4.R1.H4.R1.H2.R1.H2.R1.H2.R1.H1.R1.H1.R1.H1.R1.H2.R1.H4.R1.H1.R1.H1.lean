import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1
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
private def s35812 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3457357) (lf 118758262374436) (lf 57349)) (node (lf 8412526037914533249156) (lf 810740301567524904) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1026937276696404162) (lf 1080962878158569516) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 16443613413) (lf 138001057972280) (lf 16443613413) (lf 16443613413))) (node (node (lf 40134926082057) (lf 3391869) (lf 134156391448686) (lf 40134926082057)) (node (lf 95119232770189) (lf 963862685005709336) (lf 95119232770189) (lf 95119232770189)) (node (lf 1513262256791060552) (lf 1008911876090331200) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 131957302001836) (lf 1130538762373087342) (lf 131957302001836) (lf 131957302001836))) (node (node (lf 96217938911367) (lf 954852741804097566) (lf 9003056044246666379320) (lf 96217938911367)) (node (lf 101716973625493) (lf 9371702679952213475356) (lf 101716973625493) (lf 101716973625493)) (node (lf 48934106603593) (lf 1071941932593037320) (lf 48934106603593) (lf 48934106603593)) (node (lf 13798732086116386390102) (lf 666609716033650700) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 31337759285257) (lf 13423108168) (lf 31337759285257) (lf 31337759285257)) (node (lf 1548349) (lf 7822284265248361283614) (lf 1548349) (lf 1548349)) (node (lf 1843423) (lf 11007123492) (lf 1843423) (lf 1843423)) (node (lf 3244301) (lf 91269397528596) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1204363) (lf 3359067) (lf 140748629475366) (lf 1204363)) (node (lf 31338833174565) (lf 900815592649981998) (lf 31338833174565) (lf 31338833174565)) (node (lf 57729796874311) (lf 116559775957036) (lf 57729796874311) (lf 57729796874311)) (node (lf 7986798631) (lf 1130533261996294212) (lf 7986798631) (lf 7986798631))) (node (node (lf 900812293645844612) (lf 107215269789760) (lf 7231952429390097743908) (lf 900812293645844612)) (node (lf 7449468971) (lf 1144009971319816216) (lf 7449468971) (lf 7449468971)) (node (lf 1744981) (lf 116561655005256) (lf 1744981) (lf 1744981)) (node (lf 16175194287) (lf 675614716265152520) (lf 16175194287) (lf 16175194287))) (node (node (lf 10134659219) (lf 11275624488) (lf 9003074065242245660740) (lf 10134659219)) (node (lf 12819308695) (lf 7896071240443822080028) (lf 12819308695) (lf 12819308695)) (node (lf 123159866687700) (lf 1130504670935449612) (lf 123159866687700) (lf 123159866687700)) (node (lf 2089087) (lf 140746884644876) (lf 2089087) (lf 2089087))) (node (node (lf 10478164980977407000588) (lf 14227767363) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 12684992669) (lf 9371954882630858309662) (lf 12684992669) (lf 12684992669)) (node (lf 12987084341976450695248) (lf 15570526312) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 3522845) (lf 8707610881700160389140) (lf 3522845) (lf 3522845)))) (node (node (node (lf 4630814725) (lf 3260771) (lf 134153572876356) (lf 4630814725)) (node (lf 7046897705) (lf 1144019868133081152) (lf 7046897705) (lf 7046897705)) (node (lf 128107668906181) (lf 109962840309806) (lf 128107668906181) (lf 128107668906181)) (node (lf 132506789404841) (lf 138005084799046) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 42334217805837) (lf 95668450738200) (lf 7231952430489609371686) (lf 42334217805837)) (node (lf 3154485289) (lf 109956263641112) (lf 3154485289) (lf 3154485289)) (node (lf 121510599237781) (lf 117661971955796) (lf 121510599237781) (lf 121510599237781)) (node (lf 140753663541480) (lf 8707601867903835865096) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 99516339626131) (lf 1144021519279570988) (lf 1108004263508508752) (lf 99516339626131)) (node (lf 1107989974287171734) (lf 9371954881531346681884) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 1827019) (lf 1153006726154289164) (lf 1827019) (lf 1827019)) (node (lf 8658083905) (lf 1098955282677628940) (lf 8658083905) (lf 8658083905))) (node (node (lf 999886538786652302) (lf 17046683715) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 17114325167) (lf 7379508369780556333096) (lf 17114325167) (lf 17114325167)) (node (lf 106994141370981130044981282) (lf 1130511269615927332) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3309863) (lf 1107966880113098772) (lf 3309863) (lf 3309863)))) (node (node (node (lf 4764803079) (lf 3309935) (lf 16509747280) (lf 4764803079)) (node (lf 8560118005452542083208) (lf 139654084034686) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 59928551710733) (lf 900818886621462580) (lf 59928551710733) (lf 59928551710733)) (node (lf 16040943819) (lf 140747891277904) (lf 16040943819) (lf 16040943819))) (node (node (lf 25840603750411) (lf 810733698323603484) (lf 882806686732550200) (lf 25840603750411)) (node (lf 31339638579221) (lf 1966104) (lf 31339638579221) (lf 31339638579221)) (node (lf 52232641372183) (lf 16845438984) (lf 52232641372183) (lf 52232641372183)) (node (lf 13724904574675183108148) (lf 9002893888271801679880) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 47830836387863) (lf 900827140743299136) (lf 47830836387863) (lf 47830836387863)) (node (lf 1564861) (lf 7895981169550786134046) (lf 1564861) (lf 1564861)) (node (lf 6241820701) (lf 1130531059751780372) (lf 6241820701) (lf 6241820701)) (node (lf 3219847) (lf 6789140487533087719438) (lf 3219847) (lf 3219847))) (node (node (lf 88255274414894044227608610) (lf 900805697045331996) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 581699) (lf 1080980470076440616) (lf 581699) (lf 581699)) (node (lf 8929278100447367282850) (lf 91269867552806) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3506497) (lf 7231862349700968775702) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 548871) (lf 3293521) (lf 134151425392676) (lf 548871)) (node (lf 88859811084653856798556166) (lf 954855489643642920) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1026937276495052932) (lf 8265006130714777223212) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16443547813) (lf 1130533261190987832) (lf 16443547813) (lf 16443547813))) (node (node (lf 79791760605869319544422404) (lf 3506557) (lf 140753863966836) (lf 79791760605869319544422404)) (node (lf 130304812884133) (lf 810742494416699416) (lf 130304812884133) (lf 130304812884133)) (node (lf 1513262256791060552) (lf 8265096213702441074752) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 1648386740300103782) (lf 76974940848136) (lf 1648386740300103782) (lf 1648386740300103782))) (node (node (lf 6420178585566483398790) (lf 131952335372318) (lf 1153029265336877124) (lf 6420178585566483398790)) (node (lf 134702859460757) (lf 1080958479038251036) (lf 134702859460757) (lf 134702859460757)) (node (lf 48934106505241) (lf 1153059502443986952) (lf 48934106505241) (lf 48934106505241)) (node (lf 140204310323415) (lf 90169349013516) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 10330573011789929414664) (lf 116553870311491) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 532541) (lf 105563719991326) (lf 532541) (lf 532541)) (node (lf 17114587351) (lf 12349300792) (lf 17114587351) (lf 17114587351)) (node (lf 3277077) (lf 9932767252) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1597587) (lf 3490139) (lf 118759604551736) (lf 1597587)) (node (lf 2751782921) (lf 1144009972528431150) (lf 2751782921) (lf 2751782921)) (node (lf 57729259986953) (lf 123156845821996) (lf 57729259986953) (lf 57729259986953)) (node (lf 15638257831) (lf 1153059506470518852) (lf 15638257831) (lf 15638257831))) (node (node (lf 1006739467) (lf 123158389719136) (lf 9002839860469435924516) (lf 1006739467)) (node (lf 7449468943) (lf 954862082686615576) (lf 7449468943) (lf 7449468943)) (node (lf 64327403610133) (lf 16107765832) (lf 64327403610133) (lf 64327403610133)) (node (lf 17114718439) (lf 101164197019656) (lf 17114718439) (lf 17114718439))) (node (node (lf 14161207443) (lf 864785697394393132) (lf 130849266335814) (lf 14161207443)) (node (lf 16577405079) (lf 9371810766343270563868) (lf 16577405079) (lf 16577405079)) (node (lf 778333) (lf 137998105100300) (lf 778333) (lf 778333)) (node (lf 14093884494345342271550) (lf 7969732107153134878732) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 103914386137229) (lf 14362001443) (lf 103914386137229) (lf 103914386137229)) (node (lf 8523358271) (lf 6420241649148895789096) (lf 8523358271) (lf 8523358271)) (node (lf 141302345474265) (lf 15973179502) (lf 141302345474265) (lf 141302345474265)) (node (lf 3490079) (lf 8707691946493453205524) (lf 3490079) (lf 3490079)))) (node (node (node (lf 11074084997) (lf 3228009) (lf 14496235590) (lf 11074084997)) (node (lf 92919941079177) (lf 1144024266179592264) (lf 92919941079177) (lf 92919941079177)) (node (lf 127557845983428) (lf 9371900848231422787630) (lf 127557845983428) (lf 127557845983428)) (node (lf 132506789159081) (lf 140754333728838) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 95118293049483) (lf 116559171977240) (lf 882796791798988838) (lf 95118293049483)) (node (lf 167128854790184) (lf 116553870311448) (lf 167128854790184) (lf 167128854790184)) (node (lf 134704470204565) (lf 139652204838996) (lf 134704470204565) (lf 134704470204565)) (node (lf 7852679219) (lf 747672310303211528) (lf 7852679219) (lf 7852679219))) (node (node (lf 117108525670533) (lf 131953073610798) (lf 1099008059235991632) (lf 117108525670533)) (node (lf 35737953542169) (lf 6346436652957855711262) (lf 35737953542169) (lf 35737953542169)) (node (lf 2056403) (lf 1130531059349127182) (lf 2056403) (lf 2056403)) (node (lf 141304358904001) (lf 81373390077966) (lf 141304358904001) (lf 141304358904001))) (node (node (lf 1335331) (lf 94567664025624) (lf 1335331) (lf 1335331)) (node (lf 8657575997) (lf 7822284270745919422504) (lf 8657575997) (lf 8657575997)) (node (lf 1876163) (lf 1044925283906158628) (lf 1876163) (lf 1876163)) (node (lf 3211569) (lf 9445831925420820168724) (lf 3211569) (lf 3211569)))) (node (node (node (lf 2617434119) (lf 3195253) (lf 130856380121176) (lf 2617434119)) (node (lf 11745468587) (lf 864776894657298456) (lf 11745468587) (lf 11745468587)) (node (lf 59928551661581) (lf 131953475551284) (lf 59928551661581) (lf 59928551661581)) (node (lf 7315742797) (lf 1130534362850115672) (lf 7315742797) (lf 7315742797))) (node (node (lf 87420906365067) (lf 954852741669879836) (lf 9002893914660080746552) (lf 87420906365067)) (node (lf 64324987412501) (lf 6641539521041959993372) (lf 64324987412501) (lf 64324987412501)) (node (lf 103367511432038939215151126) (lf 1130494775062216712) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 134706416615604) (lf 1098953083654291464) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 14429642899) (lf 1008911880586788928) (lf 14429642899) (lf 14429642899)) (node (lf 2056381) (lf 6641611579735509680158) (lf 2056381) (lf 2056381)) (node (lf 15101305045) (lf 1130538756333289492) (lf 15101305045) (lf 15101305045)) (node (lf 3416479) (lf 747675608838094862) (lf 3416479) (lf 3416479))) (node (node (lf 99517413531813) (lf 1144000076923781148) (lf 99517413531813) (lf 99517413531813)) (node (lf 1663171) (lf 9371909852132142661672) (lf 1663171) (lf 1663171)) (node (lf 7047258181) (lf 1130522264866586662) (lf 7047258181) (lf 7047258181)) (node (lf 3195205) (lf 747680006213517334) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1138821) (lf 3424597) (lf 107763280150566) (lf 1138821)) (node (lf 96218610196615) (lf 783720902826508332) (lf 96218610196615) (lf 96218610196615)) (node (lf 12027736542807803314182) (lf 900814488574951468) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 7449944167) (lf 107762541969476) (lf 7449944167) (lf 7449944167))) (node (node (lf 110510650499207) (lf 3408255) (lf 747687702794911780) (lf 110510650499207)) (node (lf 1062952877763674276) (lf 131952938418200) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 102158438002440724053245970) (lf 117660629778496) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 140203907735787) (lf 6051198663690790535176) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 79724123619464) (lf 1144003926154002462) (lf 1071964470836330564) (lf 79724123619464)) (node (lf 9002857885867424759956) (lf 9371729701549977747484) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 53332287234073) (lf 1130485979237498892) (lf 53332287234073) (lf 53332287234073)) (node (lf 1144050111280365782) (lf 9395814412) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 10330573028832560971784) (lf 16107724876) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 4094009373) (lf 10603823134) (lf 4094009373) (lf 4094009373)) (node (lf 17114587295) (lf 573467) (lf 17114587295) (lf 17114587295)) (node (lf 3326231) (lf 130851816718356) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1409359877) (lf 3408225) (lf 135252279214136) (lf 1409359877)) (node (lf 57727112241161) (lf 131953476108340) (lf 57727112241161) (lf 57727112241161)) (node (lf 57730333745221) (lf 1080962878292787246) (lf 57730333745221) (lf 57730333745221)) (node (lf 1908841) (lf 138003205521478) (lf 1908841) (lf 1908841))) (node (node (lf 13624254603) (lf 1179715) (lf 972867685371658276) (lf 13624254603)) (node (lf 131403384971407) (lf 1144013269854748696) (lf 131403384971407) (lf 131403384971407)) (node (lf 102762974726248130400632852) (lf 14227767372) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 9372026984762366017710) (lf 118756383326216) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 29139004465171) (lf 900814488306475052) (lf 1044953867785797702) (lf 29139004465171)) (node (lf 12819161239) (lf 131951864938524) (lf 12819161239) (lf 12819161239)) (node (lf 680011) (lf 1044920335097200652) (lf 680011) (lf 680011)) (node (lf 140204310388959) (lf 8707691942095406694412) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 990895282651873420) (lf 1144031966183538774) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1581247) (lf 7822194198753371848744) (lf 1581247) (lf 1581247)) (node (lf 140752589668572) (lf 16846340214) (lf 140752589668572) (lf 140752589668572)) (node (lf 3227941) (lf 8707745989688981749780) (lf 3227941) (lf 3227941)))) (node (node (node (lf 13221601413) (lf 3178861) (lf 16375513158) (lf 13221601413)) (node (lf 128104447402121) (lf 139647641436236) (lf 128104447402121) (lf 128104447402121)) (node (lf 1044953874296242312) (lf 16107552814) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 1049465172316979368) (lf 138004279394384) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 95118293049477) (lf 1335320) (lf 972868784883367974) (lf 95118293049477)) (node (lf 11289920812058490978322) (lf 963886874261880856) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 9002984002601856041108) (lf 139652339056726) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16577880243) (lf 9445480638052814864392) (lf 16577880243) (lf 16577880243))) (node (node (lf 954848892909928580) (lf 954862087988478004) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 12416622761) (lf 756691603917439006) (lf 12416622761) (lf 12416622761)) (node (lf 9224371956932425629850) (lf 1130493676355878932) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 141304291786944) (lf 107761669537806) (lf 141304291786944) (lf 141304291786944))) (node (node (lf 417827) (lf 116557896908824) (lf 417827) (lf 417827)) (node (lf 141300197728441) (lf 7822320299542938452008) (lf 141300197728441) (lf 141300197728441)) (node (lf 1892547) (lf 1130534359360454692) (lf 1892547) (lf 1892547)) (node (lf 3424565) (lf 107762206408726) (lf 3424565) (lf 3424565)))) (node (node (node (lf 9597689991) (lf 3252619) (lf 129757942218856) (lf 9597689991)) (node (lf 15772016811) (lf 1144000075715018776) (lf 15772016811) (lf 15772016811)) (node (lf 16040845455) (lf 117659824472116) (lf 16040845455) (lf 16040845455)) (node (lf 13429720636300764741676) (lf 1062977065811017832) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 96216999387271) (lf 131954482839580) (lf 1098979471933358136) (lf 96216999387271)) (node (lf 64324987297813) (lf 86871887822876) (lf 64324987297813) (lf 64324987297813)) (node (lf 1108007568621101266) (lf 137997836664840) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 134705476960436) (lf 1071931485487497224) (lf 134705476960436) (lf 134705476960436))) (node (node (lf 14429642887) (lf 12885450816) (lf 14429642887) (lf 14429642887)) (node (lf 2056383) (lf 8264925058224903012382) (lf 2056383) (lf 2056383)) (node (lf 1826911) (lf 1130511268676403222) (lf 1826911) (lf 1826911)) (node (lf 3547567) (lf 9002839848374808018958) (lf 3547567) (lf 3547567))) (node (node (lf 125906229469349) (lf 810734804009386014) (lf 125906229469349) (lf 125906229469349)) (node (lf 97926681115943860034904130) (lf 139649252048936) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 7315693605) (lf 1130533259983028262) (lf 7315693605) (lf 7315693605)) (node (lf 3342661) (lf 1044917583902015510) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1138823) (lf 3424599) (lf 127554489745446) (lf 1138823)) (node (lf 15503581351) (lf 131952939237420) (lf 15503581351) (lf 15503581351)) (node (lf 48933166964805) (lf 954857684640301100) (lf 48933166964805) (lf 48933166964805)) (node (lf 7986864231) (lf 1130522266879852612) (lf 7986864231) (lf 7986864231))) (node (node (lf 110512261177481) (lf 1335363) (lf 8781397866791225835556) (lf 110512261177481)) (node (lf 1062952877763625100) (lf 95662612267032) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 16309215443) (lf 1144046259633373248) (lf 16309215443) (lf 16309215443)) (node (lf 16175194343) (lf 9002677715489687502856) (lf 16175194343) (lf 16175194343))) (node (node (lf 1204243) (lf 900827139132686376) (lf 8560262135479863541828) (lf 1204243)) (node (lf 12416606375) (lf 98966515908636) (lf 12416606375) (lf 12416606375)) (node (lf 119311441764553) (lf 1130493675819008012) (lf 119311441764553) (lf 119311441764553)) (node (lf 8658002029) (lf 129751768203276) (lf 8658002029) (lf 8658002029))) (node (node (lf 1302683) (lf 1597516) (lf 1302683) (lf 1302683)) (node (lf 12953559213) (lf 1080981568916996126) (lf 12953559213) (lf 12953559213)) (node (lf 70925010280529) (lf 1269840) (lf 70925010280529) (lf 70925010280529)) (node (lf 3391773) (lf 8707601874500905631764) (lf 3391773) (lf 3391773)))) (node (node (node (lf 2483134469) (lf 3539297) (lf 118760409858116) (lf 2483134469)) (node (lf 31338833158153) (lf 954868683783176256) (lf 31338833158153) (lf 31338833158153)) (node (lf 48933703852041) (lf 8265006131814288850990) (lf 48933703852041) (lf 48933703852041)) (node (lf 13282128667113555558440) (lf 138004547862598) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 1155085) (lf 107212852920344) (lf 9002983975657512042532) (lf 1155085)) (node (lf 1071961176664260774) (lf 963875879145439256) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 134704738771155) (lf 15033172044) (lf 134704738771155) (lf 134704738771155)) (node (lf 141303419347177) (lf 134149546344456) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 46732801155093) (lf 1008900885470511148) (lf 1044953867785797712) (lf 46732801155093)) (node (lf 855785096216887446) (lf 1080981568782778396) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 1810635) (lf 1071941932861472780) (lf 1810635) (lf 1810635)) (node (lf 9445881521099197104318) (lf 9002893890470824935436) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 10551960965571011592206) (lf 1966243) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1564847) (lf 7084333443002902364200) (lf 1564847) (lf 1564847)) (node (lf 942181) (lf 1130494776941264932) (lf 942181) (lf 942181)) (node (lf 3162407) (lf 972858889278717972) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1105927) (lf 3162479) (lf 15570108496) (lf 1105927)) (node (lf 128105521160329) (lf 14362476630) (lf 128105521160329) (lf 128105521160329)) (node (lf 1663115) (lf 8265006135112823734324) (lf 1663115) (lf 1663115)) (node (lf 7449976939) (lf 134150821412944) (lf 7449976939) (lf 7449976939))) (node (node (lf 774704907479523466) (lf 878288799225069596) (lf 8560262118987189125158) (lf 774704907479523466)) (node (lf 1466515) (lf 14362001432) (lf 1466515) (lf 1466515)) (node (lf 65426915254343) (lf 698134917183275016) (lf 65426915254343) (lf 65426915254343)) (node (lf 7852679221) (lf 882780298453483528) (lf 7852679221) (lf 7852679221))) (node (node (lf 954862087519248516) (lf 12080144436) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 516157) (lf 6420241643651337650206) (lf 516157) (lf 516157)) (node (lf 794717) (lf 85222083837972) (lf 794717) (lf 794717)) (node (lf 141303352131776) (lf 130851414065166) (lf 141303352131776) (lf 141303352131776))) (node (node (lf 1466531) (lf 756690508969213980) (lf 1466531) (lf 1466531)) (node (lf 140750441922748) (lf 954855485617045544) (lf 140750441922748) (lf 140750441922748)) (node (lf 1925283) (lf 828753601303609382) (lf 1925283) (lf 1925283)) (node (lf 3522875) (lf 127553416003606) (lf 3522875) (lf 3522875)))) (node (node (node (lf 11208351879) (lf 3449251) (lf 130857722298476) (lf 11208351879)) (node (lf 7315234853) (lf 10603446296) (lf 7315234853) (lf 7315234853)) (node (lf 130856783528078) (lf 1144046258828066868) (lf 130856783528078) (lf 130856783528078)) (node (lf 1080994218402152620) (lf 1130537662458789992) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 11745239183) (lf 1144003926019784732) (lf 1098979471933440056) (lf 11745239183)) (node (lf 99517816152213) (lf 7822176177757792567324) (lf 99517816152213) (lf 99517816152213)) (node (lf 1108007568621101206) (lf 1044920334828765192) (lf 1108007568621101206) (lf 1108007568621101206)) (node (lf 1684415537856004198) (lf 8560262102494514708488) (lf 1684415537856004198) (lf 1684415537856004198))) (node (node (lf 48929945346069) (lf 109956263641123) (lf 48929945346069) (lf 48929945346069)) (node (lf 1400987) (lf 7084360459103108497438) (lf 1400987) (lf 1400987)) (node (lf 8523604055) (lf 1044920335768289302) (lf 8523604055) (lf 8523604055)) (node (lf 3227913) (lf 9003074035555431710734) (lf 3227913) (lf 3227913))) (node (node (lf 125906229436549) (lf 10604380190) (lf 125906229436549) (lf 125906229436549)) (node (lf 97926681115943859833552900) (lf 7084360466799689891884) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15906709733) (lf 882806692436803640) (lf 15906709733) (lf 15906709733)) (node (lf 3260743) (lf 101166076067876) (lf 3260743) (lf 3260743)))))) (node (node (node (node (node (lf 90117) (lf 3178833) (lf 127554355527716) (lf 90117)) (node (lf 8412526040113556504708) (lf 864783497096069160) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 954873085387358340) (lf 98967589650476) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 15906676933) (lf 1130522266074546232) (lf 15906676933) (lf 15906676933))) (node (node (lf 9740061028098481635332) (lf 3416479) (lf 135255903092846) (lf 9740061028098481635332)) (node (lf 130303739125925) (lf 131952669949976) (lf 130303739125925) (lf 130303739125925)) (node (lf 184723389907016) (lf 131954280857664) (lf 184723389907016) (lf 184723389907016)) (node (lf 1957999) (lf 1153055655428358260) (lf 1957999) (lf 1957999))) (node (node (lf 10671480967) (lf 954849988058832926) (lf 107757508804676) (lf 10671480967)) (node (lf 134702591025317) (lf 6420241642551826022428) (lf 134702591025317) (lf 134702591025317)) (node (lf 48934106603545) (lf 1130534357481406472) (lf 48934106603545) (lf 48934106603545)) (node (lf 140204310421719) (lf 8707529812508821061644) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 48929945329673) (lf 13422362691) (lf 48929945329673) (lf 48929945329673)) (node (lf 4362575925) (lf 7896071241543333707806) (lf 4362575925) (lf 4362575925)) (node (lf 17114603743) (lf 16845668388) (lf 17114603743) (lf 17114603743)) (node (lf 3162383) (lf 101165002326036) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1335435) (lf 3391835) (lf 107764488110136) (lf 1335435)) (node (lf 22542605918217) (lf 95667175915566) (lf 22542605918217) (lf 22542605918217)) (node (lf 44535120453641) (lf 1080981569856520236) (lf 44535120453641) (lf 44535120453641)) (node (lf 6912794663) (lf 1130537660042870852) (lf 6912794663) (lf 6912794663))) (node (node (lf 900812294115631238) (lf 13087408204) (lf 828752496087728164) (lf 900812294115631238)) (node (lf 4228243495) (lf 864790088797028376) (lf 4228243495) (lf 4228243495)) (node (lf 64327135158293) (lf 117661166649416) (lf 64327135158293) (lf 64327135158293)) (node (lf 17114718443) (lf 9002686722688942260232) (lf 17114718443) (lf 17114718443))) (node (node (lf 12013707411) (lf 13087604776) (lf 118753162035270) (lf 12013707411)) (node (lf 16577454265) (lf 8265006121918684200988) (lf 16577454265) (lf 16577454265)) (node (lf 119311374647496) (lf 882790748511567884) (lf 119311374647496) (lf 119311374647496)) (node (lf 14093889002893308969054) (lf 6125057699778824273932) (lf 14093889002893308969054) (lf 14093889002893308969054))) (node (node (lf 10478164998020038606868) (lf 14228676692) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1564735) (lf 16107421726) (lf 1564735) (lf 1564735)) (node (lf 12987084341976450662480) (lf 16846225512) (lf 12987084341976450662480) (lf 12987084341976450662480)) (node (lf 3359007) (lf 9002758786880050085908) (lf 3359007) (lf 3359007)))) (node (node (node (lf 78582687194285503361908741) (lf 3342691) (lf 135253084520516) (lf 78582687194285503361908741)) (node (lf 7046766601) (lf 109960827076680) (lf 7046766601) (lf 7046766601)) (node (lf 119310502109321) (lf 11677564974) (lf 119310502109321) (lf 119310502109321)) (node (lf 132506789388489) (lf 135250333057094) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 9887797121270128132100) (lf 98966985670680) (lf 828753596270444582) (lf 9887797121270128132100)) (node (lf 4362461229) (lf 963880277192015896) (lf 4362461229) (lf 4362461229)) (node (lf 134704738771141) (lf 9371909876321398472788) (lf 134704738771141) (lf 134704738771141)) (node (lf 140753663525096) (lf 9002749773083725561864) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 117108525670547) (lf 810743601377476654) (lf 1153040260453302352) (lf 117108525670547)) (node (lf 1107989973884518550) (lf 16107405340) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 2056415) (lf 16845488142) (lf 2056415) (lf 2056415)) (node (lf 70927023611969) (lf 8707836057283482812428) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 999903581552459926) (lf 17047249022) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 17114325151) (lf 7822230227550390878248) (lf 17114325151) (lf 17114325151)) (node (lf 1892581) (lf 90170355925028) (lf 1892581) (lf 1892581)) (node (lf 3326247) (lf 1153002877057892372) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1543626759) (lf 3342703) (lf 17180917840) (lf 1543626759)) (node (lf 1044936279962468488) (lf 17046831230) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 59928820162629) (lf 7896107282434980642868) (lf 59928820162629) (lf 59928820162629)) (node (lf 16040943787) (lf 140754333728848) (lf 16040943787) (lf 16040943787))) (node (node (lf 25840603750407) (lf 810737553593761820) (lf 882806687403638840) (lf 25840603750407)) (node (lf 64325255864371) (lf 17046683672) (lf 64325255864371) (lf 64325255864371)) (node (lf 65426780905495) (lf 738675560167014408) (lf 65426780905495) (lf 65426780905495)) (node (lf 134706483601589) (lf 74772159971336) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 10256777027746147745798) (lf 107215269232704) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 1548467) (lf 1080958479172468766) (lf 1548467) (lf 1548467)) (node (lf 761933) (lf 1130533258775068692) (lf 761933) (lf 761933)) (node (lf 3260675) (lf 7231862345302922264590) (lf 3260675) (lf 3260675))) (node (node (lf 88255274378863047984037892) (lf 85771571265564) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 614467) (lf 116559507521576) (lf 614467) (lf 614467)) (node (lf 1876069) (lf 137999849930790) (lf 1876069) (lf 1876069)) (node (lf 3522881) (lf 738672806958759958) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 286739) (lf 3162451) (lf 135250937036836) (lf 286739)) (node (lf 10847144904496058220550) (lf 131952670801960) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 56630687883271) (lf 1080969475228434476) (lf 56630687883271) (lf 56630687883271)) (node (lf 15369543845) (lf 1130534360702631992) (lf 15369543845) (lf 15369543845))) (node (node (lf 9740205152083657170950) (lf 3539325) (lf 140753998184566) (lf 9740205152083657170950)) (node (lf 130303739076749) (lf 864785690750451736) (lf 130303739076749) (lf 130303739076749)) (node (lf 1728595) (lf 116561118134336) (lf 1728595) (lf 1728595)) (node (lf 1648378493627318318) (lf 6051162634893771505672) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 79724190736521) (lf 10940039198) (lf 972885277557784644) (lf 79724190736521)) (node (lf 134702322458773) (lf 94568469331996) (lf 134702322458773) (lf 134702322458773)) (node (lf 53332287332425) (lf 1130481581190922252) (lf 53332287332425) (lf 53332287332425)) (node (lf 17114783975) (lf 91268860657676) (lf 17114783975) (lf 17114783975))) (node (node (lf 10330573028832560988180) (lf 116561319460940) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 4094074925) (lf 9371810767442782191646) (lf 4094074925) (lf 4094074925)) (node (lf 14967038111) (lf 16845832248) (lf 14967038111) (lf 14967038111)) (node (lf 3162391) (lf 118757188632596) (lf 3162391) (lf 3162391)))) (node (node (node (lf 7158066364012550996100) (lf 3539291) (lf 127555697705016) (lf 7158066364012550996100)) (node (lf 7046766631) (lf 864790094165835828) (lf 7046766631) (lf 7046766631)) (node (lf 48933703852101) (lf 16107536428) (lf 48933703852101) (lf 48933703852101)) (node (lf 16577847527) (lf 10402529350) (lf 16577847527) (lf 16577847527))) (node (node (lf 5033287691) (lf 16107462800) (lf 882795691616272420) (lf 5033287691)) (node (lf 61026049810447) (lf 963869282075574296) (lf 61026049810447) (lf 61026049810447)) (node (lf 64327135043605) (lf 139651399532616) (lf 64327135043605) (lf 64327135043605)) (node (lf 140203773452463) (lf 107761266884616) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 7748434236364146507923) (lf 878307491996762156) (lf 134148203872326) (lf 7748434236364146507923)) (node (lf 12013854871) (lf 900805692481929244) (lf 12013854871) (lf 12013854871)) (node (lf 761939) (lf 85221547048972) (lf 761939) (lf 761939)) (node (lf 141304358953199) (lf 8707601870102859120652) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 846763051944411276) (lf 14362632278) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 4228243487) (lf 7084324435803647606824) (lf 4228243487) (lf 4228243487)) (node (lf 1153045214564942040) (lf 16846274670) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3522847) (lf 9002839851673342902292) (lf 3522847) (lf 3522847)))) (node (node (node (lf 13221568645) (lf 3260777) (lf 15570108486) (lf 13221568645)) (node (lf 128104447402149) (lf 116557896908876) (lf 128104447402149) (lf 128104447402149)) (node (lf 118760746287240) (lf 117659421818926) (lf 118760746287240) (lf 118760746287240)) (node (lf 1080992019110461640) (lf 118757658394704) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 86321394720901) (lf 116553870237720) (lf 7969876236634862157862) (lf 86321394720901)) (node (lf 167130062766124) (lf 117653516156952) (lf 167130062766124) (lf 167130062766124)) (node (lf 9003002018649834406084) (lf 123159664394326) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 7986896979) (lf 7969741112153366380552) (lf 7986896979) (lf 7986896979))) (node (node (lf 117110136348821) (lf 11678277678) (lf 9445831962804215513176) (lf 117110136348821)) (node (lf 31339638497305) (lf 6420223629252828135454) (lf 31339638497305) (lf 31339638497305)) (node (lf 1728667) (lf 10403086356) (lf 1728667) (lf 1728667)) (node (lf 141304358772929) (lf 90169483231246) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 303139) (lf 95667175669784) (lf 303139) (lf 303139)) (node (lf 8657575993) (lf 7896071247040891846696) (lf 8657575993) (lf 8657575993)) (node (lf 1876131) (lf 1130531060825522212) (lf 1876131) (lf 1876131)) (node (lf 3244337) (lf 90170020102166) (lf 3244337) (lf 3244337)))) (node (node (node (lf 4764917767) (lf 3277173) (lf 134154915053656) (lf 4764917767)) (node (lf 11611234443) (lf 85767007469592) (lf 11611234443) (lf 11611234443)) (node (lf 100344827939109294114947084) (lf 12080218164) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7315742765) (lf 1130537661385048152) (lf 7315742765) (lf 7315742765))) (node (node (lf 96216999387275) (lf 954848888547205148) (lf 101160439038008) (lf 96216999387275)) (node (lf 31339638464533) (lf 7084261378811794538524) (lf 31339638464533) (lf 31339638464533)) (node (lf 119311441748119) (lf 1130504670667014152) (lf 119311441748119) (lf 119311441748119)) (node (lf 134706416484532) (lf 972852292208951304) (lf 134706416484532) (lf 134706416484532))) (node (node (lf 10671546503) (lf 131954281570368) (lf 10671546503) (lf 10671546503)) (node (lf 1564851) (lf 7084333437505344225310) (lf 1564851) (lf 1564851)) (node (lf 15101304989) (lf 1153059503249293332) (lf 15101304989) (lf 15101304989)) (node (lf 3449251) (lf 9445480641351349747726) (lf 3449251) (lf 3449251))) (node (node (lf 95119098552453) (lf 756691608480841758) (lf 95119098552453) (lf 95119098552453)) (node (lf 1728707) (lf 1080987067146305576) (lf 1728707) (lf 1728707)) (node (lf 7047258149) (lf 1044926383417786406) (lf 7047258149) (lf 7047258149)) (node (lf 3227973) (lf 882787995705966614) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 1204357) (lf 3539285) (lf 11140644902) (lf 1204357)) (node (lf 127005338443943) (lf 864785696119324716) (lf 127005338443943) (lf 127005338443943)) (node (lf 98531217821732469624815622) (lf 7896107278036934131756) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7986815079) (lf 138001863196740) (lf 7986815079) (lf 7986815079))) (node (node (lf 92918464454789) (lf 3441023) (lf 7969741127546529169444) (lf 92918464454789)) (node (lf 1062944631225090188) (lf 11543085080) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14430150867) (lf 9371909865326282195008) (lf 14430150867) (lf 14430150867)) (node (lf 16175194347) (lf 7231790284410349322248) (lf 16175194347) (lf 16175194347))) (node (node (lf 9731948684) (lf 1144021518340046878) (lf 1098986069003206724) (lf 9731948684)) (node (lf 9002839869819446395028) (lf 7084360458003596869660) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 12691760790363645214744) (lf 10403020812) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 2089211) (lf 9395896332) (lf 2089211) (lf 2089211))) (node (node (lf 237595) (lf 622627) (lf 237595) (lf 237595)) (node (lf 499757) (lf 1080980469405351966) (lf 499757) (lf 499757)) (node (lf 1843297) (lf 1269830) (lf 1843297) (lf 1843297)) (node (lf 3408153) (lf 134150351650836) (lf 3408153) (lf 3408153)))) (node (node (node (lf 2483101701) (lf 3440993) (lf 140749837434936) (lf 2483101701)) (node (lf 3825541157) (lf 12080775220) (lf 3825541157) (lf 3825541157)) (node (lf 48933166948361) (lf 98967723868206) (lf 48933166948361) (lf 48933166948361)) (node (lf 1621353597059760200) (lf 127553751547974) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 11476787339) (lf 1597584) (lf 1044925280483328036) (lf 11476787339)) (node (lf 131404458746023) (lf 900825483422728216) (lf 131404458746023) (lf 131404458746023)) (node (lf 102762974708232082422267924) (lf 1144030862041055308) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 132507192107241) (lf 127552476479496) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 46731190509587) (lf 94568939356204) (lf 1153040260453302342) (lf 46731190509587)) (node (lf 16577454247) (lf 10469605404) (lf 16577454247) (lf 16577454247)) (node (lf 12765570287955020955674) (lf 1130531059214909452) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 9445881521099734106334) (lf 9002839847275296391180) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 8117414155484147122316) (lf 15033720928) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12953575599) (lf 8264916056523206393896) (lf 12953575599) (lf 12953575599)) (node (lf 140752589668568) (lf 17181139072) (lf 140752589668568) (lf 140752589668568)) (node (lf 3260709) (lf 9002893894868871446548) (lf 3260709) (lf 3260709)))) (node (node (node (lf 11074183301) (lf 3195245) (lf 16509747270) (lf 11074183301)) (node (lf 101716168319113) (lf 1008922874427998292) (lf 101716168319113) (lf 101716168319113)) (node (lf 7181279307) (lf 139649654702126) (lf 7181279307) (lf 7181279307)) (node (lf 1080992019110232232) (lf 129752774836304) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 6346382602072256233604) (lf 548888) (lf 1044926379995037734) (lf 6346382602072256233604)) (node (lf 1482931) (lf 14227767320) (lf 1482931) (lf 1482931)) (node (lf 9003002017000365523092) (lf 16107962464) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 9224480056519836713138) (lf 7231952413996934955016) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 954862087519248530) (lf 954862082686738484) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 12953526441) (lf 1080956280149180446) (lf 12953526441) (lf 12953526441)) (node (lf 1810525) (lf 747682760227078164) (lf 1810525) (lf 1810525)) (node (lf 141304291655872) (lf 9530032142) (lf 141304291655872) (lf 141304291655872))) (node (node (lf 1351843) (lf 16107307032) (lf 1351843) (lf 1351843)) (node (lf 106115624304824) (lf 7896107275837910876200) (lf 106115624304824) (lf 106115624304824)) (node (lf 1892515) (lf 1130537657895387172) (lf 1892515) (lf 1892515)) (node (lf 3359035) (lf 10066903062) (lf 3359035) (lf 3359035)))) (node (node (node (lf 10134560903) (lf 3277175) (lf 134155988795496) (lf 10134560903)) (node (lf 8633859947400709554314) (lf 783713199668314136) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 15973728458) (lf 9371909858729212428340) (lf 15973728458) (lf 15973728458)) (node (lf 132507057873069) (lf 1130533264412213352) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 9731956871) (lf 10940022812) (lf 972878680488017976) (lf 9731956871)) (node (lf 93089501971846011145191444) (lf 9371657643955939688476) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 999917878962176150) (lf 85221278613512) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 2023543) (lf 1098953083654373384) (lf 2023543) (lf 2023543))) (node (node (lf 963857191810515078) (lf 13087801408) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 1466539) (lf 1080959578684112926) (lf 1466539) (lf 1466539)) (node (lf 6510338135) (lf 85222218055702) (lf 6510338135) (lf 6510338135)) (node (lf 3358983) (lf 972855590743834638) (lf 3358983) (lf 3358983))) (node (node (lf 125905424130181) (lf 864777999537930270) (lf 125905424130181) (lf 125905424130181)) (node (lf 97926090784102505085681668) (lf 8264925065921484406828) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7852564549) (lf 1130534359494672422) (lf 7852564549) (lf 7852564549)) (node (lf 3162439) (lf 1062931982679932950) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1204359) (lf 3539287) (lf 129753513033766) (lf 1204359)) (node (lf 8486285992611741450374) (lf 11543904300) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 57729259987013) (lf 131952938680364) (lf 57729259987013) (lf 57729259987013)) (node (lf 7449927751) (lf 1044942876092203076) (lf 7449927751) (lf 7449927751))) (node (node (lf 756683911430455428) (lf 10939924504) (lf 9002758795676143108132) (lf 756683911430455428)) (node (lf 1433647) (lf 963865983540641816) (lf 1433647) (lf 1433647)) (node (lf 14430134419) (lf 139650862661696) (lf 14430134419) (lf 14430134419)) (node (lf 132507192058031) (lf 82472499068936) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1543675923) (lf 107213658619944) (lf 8707836088069808390212) (lf 1543675923)) (node (lf 12416606359) (lf 9371756723147742019612) (lf 12416606359) (lf 12416606359)) (node (lf 123709622509769) (lf 747682759690207244) (lf 123709622509769) (lf 123709622509769)) (node (lf 1711438234930348092) (lf 130851279847436) (lf 1711438234930348092) (lf 1711438234930348092))) (node (node (lf 1269907) (lf 139651063988300) (lf 1269907) (lf 1269907)) (node (lf 12953559197) (lf 117658348077086) (lf 12953559197) (lf 12953559197)) (node (lf 106390194929471084095537232) (lf 2056272) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 3440925) (lf 9002749779680795328532) (lf 3440925) (lf 3440925)))) (node (node (node (lf 4630618117) (lf 3162467) (lf 127556503011396) (lf 4630618117)) (node (lf 57728185999397) (lf 1008911879311720512) (lf 57728185999397) (lf 57728185999397)) (node (lf 57729796874249) (lf 1080969475362652206) (lf 57729796874249) (lf 57729796874249)) (node (lf 1621353597059530792) (lf 130852286480454) (lf 1621353597059530792) (lf 1621353597059530792))) (node (node (lf 24740957888523) (lf 89620801110040) (lf 9445705833427346587684) (lf 24740957888523)) (node (lf 1071952929991475342) (lf 1008911876090232856) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 119311307530389) (lf 1966156) (lf 119311307530389) (lf 119311307530389)) (node (lf 1153054011731837160) (lf 135249057988616) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 29139004465157) (lf 131952939393068) (lf 1062968266563715152) (lf 29139004465157)) (node (lf 1107989974287270054) (lf 117658213859356) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 2056413) (lf 1130534357749841932) (lf 2056413) (lf 2056413)) (node (lf 9408965512754617893054) (lf 1062926485121712140) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 10551960982613777399830) (lf 1966147) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1564831) (lf 7379481348182792060968) (lf 1564831) (lf 1564831)) (node (lf 876647) (lf 828752501791981604) (lf 876647) (lf 876647)) (node (lf 3211559) (lf 1044916484390387732) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1006706695) (lf 3211631) (lf 15838576720) (lf 1006706695)) (node (lf 828755251310133384) (lf 15033565280) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 44535388921925) (lf 1080969475765305396) (lf 44535388921925) (lf 44535388921925)) (node (lf 16040960235) (lf 138005084799056) (lf 16040960235) (lf 16040960235))) (node (node (lf 774704907278172292) (lf 756690501989851164) (lf 9445705834526858215462) (lf 774704907278172292)) (node (lf 1990835) (lf 1144031961552699416) (lf 1990835) (lf 1990835)) (node (lf 48934106488855) (lf 1130480481410842632) (lf 48934106488855) (lf 48934106488855)) (node (lf 7852564565) (lf 882780299124572168) (lf 7852564565) (lf 7852564565))) (node (node (lf 1237015) (lf 13087703092) (lf 1237015) (lf 1237015)) (node (lf 516147) (lf 6641602572536254922782) (lf 516147) (lf 516147)) (node (lf 6510321693) (lf 85222083919892) (lf 6510321693) (lf 6510321693)) (node (lf 3162371) (lf 135249460641806) (lf 3162371) (lf 3162371))) (node (node (lf 1351717) (lf 783712106733486108) (lf 1351717) (lf 1351717)) (node (lf 140750441922744) (lf 1008898681950797864) (lf 140750441922744) (lf 140750441922744)) (node (lf 1990851) (lf 1130504672680280102) (lf 1990851) (lf 1990851)) (node (lf 3350935) (lf 129752439291926) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11208417415) (lf 3187075) (lf 134156257230956) (lf 11208417415)) (node (lf 7315234829) (lf 1144001175226662936) (lf 7315234829) (lf 7315234829)) (node (lf 15973728398) (lf 139650057355316) (lf 15973728398) (lf 15973728398)) (node (lf 1080994218402152620) (lf 1153059508886437992) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 96217938911371) (lf 756694358199435294) (lf 1153022668267192376) (lf 96217938911371)) (node (lf 103916265447589) (lf 8264898035527627112476) (lf 103916265447589) (lf 103916265447589)) (node (lf 1108007568553951382) (lf 1130531058946473992) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 1684415537856004182) (lf 9445777875628221857800) (lf 1684415537856004182) (lf 1684415537856004182))) (node (node (lf 31337759301641) (lf 109962102145096) (lf 31337759301641) (lf 31337759301641)) (node (lf 2056363) (lf 1080962877219045406) (lf 2056363) (lf 2056363)) (node (lf 6376054815) (lf 1130537656955863062) (lf 6376054815) (lf 6376054815)) (node (lf 3293449) (lf 82473304375316) (lf 3293449) (lf 3293449))) (node (node (lf 6641602578041397330052) (lf 1144001176435408926) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 125908377215173) (lf 7379508371979579588652) (lf 125908377215173) (lf 125908377215173)) (node (lf 16443580645) (lf 1130511270958104632) (lf 16443580645) (lf 16443580645)) (node (lf 3293511) (lf 107763145932836) (lf 3293511) (lf 3293511)))))) (node (node (node (node (node (lf 286725) (lf 3211601) (lf 129753378816036) (lf 286725)) (node (lf 1368103) (lf 900812294115098664) (lf 1368103) (lf 1368103)) (node (lf 1026930679425286276) (lf 9371756731943835041836) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15906676901) (lf 1044936279022436408) (lf 15906676901) (lf 15906676901))) (node (node (lf 9740205143286557491204) (lf 3441021) (lf 140753461313646) (lf 9740205143286557491204)) (node (lf 130303739125901) (lf 11274616856) (lf 130303739125901) (lf 130303739125901)) (node (lf 184724396580940) (lf 12885524544) (lf 184724396580940) (lf 184724396580940)) (node (lf 69826438324271) (lf 1153059509691744372) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 11745222791) (lf 963857187447791646) (lf 972885277557702724) (lf 11745222791)) (node (lf 134702591025301) (lf 6641602571436743295004) (lf 134702591025301) (lf 134702591025301)) (node (lf 53332287348809) (lf 1130537656016338952) (lf 53332287348809) (lf 53332287348809)) (node (lf 17114783987) (lf 82472767504396) (lf 17114783987) (lf 17114783987))) (node (node (lf 48932092846101) (lf 13423370312) (lf 48932092846101) (lf 48932092846101)) (node (lf 4362575917) (lf 8265006123018195828766) (lf 4362575917) (lf 4362575917)) (node (lf 15101321375) (lf 11141341222) (lf 15101321375) (lf 15101321375)) (node (lf 3244303) (lf 107762072190996) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1597579) (lf 3440987) (lf 12348604472) (lf 1597579)) (node (lf 57727112241189) (lf 131953073455150) (lf 57727112241189) (lf 57727112241189)) (node (lf 57730333745223) (lf 117659287601196) (lf 57730333745223) (lf 57730333745223)) (node (lf 16040927463) (lf 1130538759554515012) (lf 16040927463) (lf 16040927463))) (node (node (lf 900812294115631236) (lf 116557896908867) (lf 8560118002699601379364) (lf 900812294115631236)) (node (lf 3154436111) (lf 900818886352863256) (lf 3154436111) (lf 3154436111)) (node (lf 64327403610181) (lf 9371909869724328706120) (lf 64327403610181) (lf 64327403610181)) (node (lf 140203773485231) (lf 90169080578056) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 14161191059) (lf 1144006675268616232) (lf 127550328799302) (lf 14161191059)) (node (lf 12416508055) (lf 1080969474154692636) (lf 12416508055) (lf 12416508055)) (node (lf 123159866687688) (lf 1130511268005314572) (lf 123159866687688) (lf 123159866687688)) (node (lf 14093889002893308837950) (lf 6789140486433576091660) (lf 14093889002893308837950) (lf 14093889002893308837950))) (node (node (lf 10478164998020038606860) (lf 1144030864524427348) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 4362592303) (lf 1144046257351671838) (lf 4362592303) (lf 4362592303)) (node (lf 12987084341976316444752) (lf 15838961772) (lf 12987084341976316444752) (lf 12987084341976316444752)) (node (lf 3408159) (lf 828743699994705940) (lf 3408159) (lf 3408159)))) (node (node (node (lf 9463472261) (lf 3178857) (lf 140750642741316) (lf 9463472261)) (node (lf 57728185999369) (lf 131954818285640) (lf 57728185999369) (lf 57728185999369)) (node (lf 128106595131529) (lf 1144009971320061998) (lf 128106595131529) (lf 128106595131529)) (node (lf 132506789388457) (lf 138005219033158) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 86321394720907) (lf 105564055535640) (lf 8560118003799113007142) (lf 86321394720907)) (node (lf 4362461225) (lf 13422362648) (lf 4362461225) (lf 4362461225)) (node (lf 119311307415701) (lf 123159530176596) (lf 119311307415701) (lf 119311307415701)) (node (lf 7986913395) (lf 7231871349203642138632) (lf 7986913395) (lf 7986913395))) (node (node (lf 117110136283283) (lf 864786796906020910) (lf 1062977062656868432) (lf 117110136283283)) (node (lf 1515577) (lf 1144046257217454108) (lf 1515577) (lf 1515577)) (node (lf 1826971) (lf 828747553117241358) (lf 1826971) (lf 1826971)) (node (lf 8657838145) (lf 9445705820233207054348) (lf 8657838145) (lf 8657838145))) (node (node (lf 999903581552459918) (lf 85771570872344) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1581121) (lf 98967321215016) (lf 1581121) (lf 1581121)) (node (lf 1925349) (lf 137999715713060) (lf 1925349) (lf 1925349)) (node (lf 3457325) (lf 9003074038853966594068) (lf 3457325) (lf 3457325)))) (node (node (node (lf 2617368583) (lf 3482023) (lf 127557845188696) (lf 2617368583)) (node (lf 1044936279962452104) (lf 783712100156669976) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 44535388872717) (lf 109963242962996) (lf 44535388872717) (lf 44535388872717)) (node (lf 9224444023324234301610) (lf 1044953871208480856) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1215997189164187654) (lf 878307490923020316) (lf 7969876246530466807864) (lf 1215997189164187654)) (node (lf 29140480991253) (lf 6198817663272125448220) (lf 29140480991253) (lf 29140480991253)) (node (lf 103367511432038939215151174) (lf 1130493675550572552) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 134705544077493) (lf 972852292208869384) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 10671546515) (lf 954868679756505152) (lf 10671546515) (lf 10671546515)) (node (lf 1548459) (lf 94568603549726) (lf 1548459) (lf 1548459)) (node (lf 6241755165) (lf 1130534358286712852) (lf 6241755165) (lf 6241755165)) (node (lf 3326211) (lf 738668408912248846) (lf 3326211) (lf 3326211))) (node (node (lf 88255274414891845003001860) (lf 954848892573876252) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 680003) (lf 9371900844932887904296) (lf 680003) (lf 680003)) (node (lf 7315726437) (lf 91269867634726) (lf 7315726437) (lf 7315726437)) (node (lf 3547567) (lf 8560027923010472411158) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375445) (lf 140748495257636) (lf 77978150488493595035746308)) (node (lf 10847144907794593103878) (lf 11275468840) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 12027736550504451858498) (lf 105564659515436) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 9003074085041038983332) (lf 1130537659237564472) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 9740205152083657170948) (lf 3359103) (lf 6789149506826970382372) (lf 9740205152083657170948)) (node (lf 130304812884109) (lf 94563100622872) (lf 130304812884109) (lf 130304812884109)) (node (lf 5839167571) (lf 8265105220901695832128) (lf 5839167571) (lf 5839167571)) (node (lf 1648386740300103726) (lf 630578719991365640) (lf 1648386740300103726) (lf 1648386740300103726))) (node (node (lf 79724123619464) (lf 10603749406) (lf 1044942872669454404) (lf 79724123619464)) (node (lf 6936804533563976614036) (lf 1080959578549895196) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 53332287332377) (lf 698139315498287116) (lf 53332287332377) (lf 53332287332377)) (node (lf 17114783959) (lf 101164465455116) (lf 17114783959) (lf 17114783959))) (node (node (lf 84628054252196339615170568) (lf 123156241842252) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 4094074909) (lf 109961766567966) (lf 4094074909) (lf 4094074909)) (node (lf 2089183) (lf 13154607172) (lf 2089183) (lf 2089183)) (node (lf 3211543) (lf 127553281785876) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1089541) (lf 3318163) (lf 129754720993336) (lf 1089541)) (node (lf 31338833174537) (lf 954862086713409588) (lf 31338833174537) (lf 31338833174537)) (node (lf 57729796874309) (lf 1144046258291195948) (lf 57729796874309) (lf 57729796874309)) (node (lf 16040911015) (lf 16844980294) (lf 16040911015) (lf 16040911015))) (node (node (lf 9597722763) (lf 16107724944) (lf 7969876235535350530084) (lf 9597722763)) (node (lf 96218744414351) (lf 131953475354648) (lf 96218744414351) (lf 96218744414351)) (node (lf 102762974726248130400632900) (lf 963886874261880908) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16040911023) (lf 9127378952) (lf 16040911023) (lf 16040911023))) (node (node (lf 1220629) (lf 900814488306286627) (lf 135247849717830) (lf 1220629)) (node (lf 16577355943) (lf 109961632350236) (lf 16577355943) (lf 16577355943)) (node (lf 761931) (lf 137998105182220) (lf 761931) (lf 761931)) (node (lf 141304358953151) (lf 7231952416195958210572) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 990878240020267148) (lf 14362001475) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 8523341871) (lf 7379472340983537303592) (lf 8523341871) (lf 8523341871)) (node (lf 123709958095064) (lf 16846323828) (lf 123709958095064) (lf 123709958095064)) (node (lf 3178789) (lf 882786895523250196) (lf 3178789) (lf 3178789)))) (node (node (node (lf 10000375941) (lf 3309929) (lf 15838576710) (lf 10000375941)) (node (lf 101716168335497) (lf 16107307084) (lf 101716168335497) (lf 101716168335497)) (node (lf 127556839309448) (lf 9371909855430677545006) (lf 127556839309448) (lf 127556839309448)) (node (lf 1080992019110461608) (lf 138003205521488) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 95117487743109) (lf 16107462680) (lf 91264834388006) (lf 95117487743109)) (node (lf 167130062766120) (lf 622616) (lf 167130062766120) (lf 167130062766120)) (node (lf 8117540287063797563540) (lf 16107880534) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16577896691) (lf 8707610875103090622472) (lf 16577896691) (lf 16577896691))) (node (node (lf 117110136283269) (lf 98961147199523) (lf 9003074085033454960744) (lf 117110136283269)) (node (lf 35737953443865) (lf 7084306415907579953182) (lf 35737953443865) (lf 35737953443865)) (node (lf 2056395) (lf 16845537300) (lf 2056395) (lf 2056395)) (node (lf 141303419248833) (lf 91268994875406) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 319523) (lf 98965710602264) (lf 319523) (lf 319523)) (node (lf 11806492703664705601592) (lf 105564391079976) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1925351) (lf 1062939682415673380) (lf 1925351) (lf 1925351)) (node (lf 3162419) (lf 91269531746326) (lf 3162419) (lf 3162419)))) (node (node (node (lf 4765048839) (lf 3162487) (lf 135254426697816) (lf 4765048839)) (node (lf 15772000427) (lf 963856087935844376) (lf 15772000427) (lf 15772000427)) (node (lf 100344827939107644646129676) (lf 116560312827956) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 7315693645) (lf 1153040260453302299) (lf 7315693645) (lf 7315693645))) (node (node (lf 9731956875) (lf 963856087936163868) (lf 972878680487936056) (lf 9731956875)) (node (lf 64325255864357) (lf 8264852999531353325596) (lf 64325255864357) (lf 64325255864357)) (node (lf 122610110881943) (lf 882790748243132424) (lf 122610110881943) (lf 122610110881943)) (node (lf 1103514964915290292) (lf 1044909887320621064) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 118208171532423) (lf 131954483134528) (lf 118208171532423) (lf 118208171532423)) (node (lf 1564843) (lf 783713201681711134) (lf 1564843) (lf 1564843)) (node (lf 14832803997) (lf 10403102742) (lf 14832803997) (lf 14832803997)) (node (lf 3457285) (lf 828740402130911246) (lf 3457285) (lf 3457285))) (node (node (lf 125905692598437) (lf 774706006990356510) (lf 125905692598437) (lf 125905692598437)) (node (lf 1613893) (lf 123156577386536) (lf 1613893) (lf 1613893)) (node (lf 7852630117) (lf 1130531060959739942) (lf 7852630117) (lf 7852630117)) (node (lf 3260741) (lf 82468741365782) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 1335429) (lf 3359063) (lf 11140726822) (lf 1335429)) (node (lf 11342766215) (lf 900814493138354220) (lf 11342766215) (lf 11342766215)) (node (lf 1646665) (lf 109962706092076) (lf 1646665) (lf 1646665)) (node (lf 7047274567) (lf 107762542051396) (lf 7047274567) (lf 7047274567))) (node (node (lf 110510650499205) (lf 3506559) (lf 8560036937906308562980) (lf 110510650499205)) (node (lf 1062952877763674252) (lf 1144008871808172056) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 16309199059) (lf 123158187999296) (lf 16309199059) (lf 16309199059)) (node (lf 132507192090799) (lf 666607516339306504) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 9731948680) (lf 774711505823563816) (lf 1107993268392165444) (lf 9731948680)) (node (lf 9002857884217955877012) (lf 810733699934355484) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 12691792317210438467608) (lf 16845471756) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 2056435) (lf 118756651761676) (lf 2056435) (lf 2056435))) (node (node (lf 253979) (lf 1335372) (lf 253979) (lf 253979)) (node (lf 499741) (lf 116558836432926) (lf 499741) (lf 499741)) (node (lf 53332690018385) (lf 2056262) (lf 53332690018385) (lf 53332690018385)) (node (lf 3424537) (lf 135249863294996) (lf 3424537) (lf 3424537)))) (node (node (node (lf 4630585349) (lf 3490145) (lf 13153910852) (lf 4630585349)) (node (lf 2751766537) (lf 1144013271063314484) (lf 2751766537) (lf 2751766537)) (node (lf 57729259970569) (lf 9371756733043346669614) (lf 57729259970569) (lf 57729259970569)) (node (lf 1621353597059760168) (lf 138004279394374) (lf 1621353597059760168) (lf 1621353597059760168))) (node (node (lf 13624270987) (lf 139651064135806) (lf 8560262117887677497380) (lf 13624270987)) (node (lf 131403384938639) (lf 105558217064472) (lf 131403384938639) (lf 131403384938639)) (node (lf 102762974726248130400518164) (lf 14362001484) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 141303419363565) (lf 129751499767816) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 29139004497941) (lf 107213927055404) (lf 1062977062656868422) (lf 29139004497941)) (node (lf 16577454231) (lf 1080980469271134236) (lf 16577454231) (lf 16577454231)) (node (lf 1827037) (lf 1062934733606715404) (lf 1827037) (lf 1827037)) (node (lf 9445881521099734106302) (lf 7969876222341210996748) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 1302559) (lf 15033172035) (lf 1302559) (lf 1302559)) (node (lf 12953575583) (lf 1080958479843557416) (lf 12953575583) (lf 12953575583)) (node (lf 140752589652184) (lf 17181925504) (lf 140752589652184) (lf 140752589652184)) (node (lf 3309861) (lf 81369229738004) (lf 3309861) (lf 3309861)))) (node (node (node (lf 13221666949) (lf 3244397) (lf 17180917830) (lf 13221666949)) (node (lf 128105521160357) (lf 14228258900) (lf 128105521160357) (lf 128105521160357)) (node (lf 5167996939) (lf 7822284277342989189172) (lf 5167996939) (lf 5167996939)) (node (lf 1080992018976014504) (lf 138004547862608) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 702640716170477700) (lf 1597464) (lf 1071947978161913894) (lf 702640716170477700)) (node (lf 12148170899) (lf 1144030862041055256) (lf 12148170899) (lf 12148170899)) (node (lf 9003002018649834291348) (lf 139653010145376) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 2007157) (lf 828737102924939272) (lf 2007157) (lf 2007157))) (node (node (lf 954862087049461892) (lf 12080021539) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 106115288703145) (lf 92369580261406) (lf 106115288703145) (lf 106115288703145)) (node (lf 6510321749) (lf 1130494775867523092) (lf 6510321749) (lf 6510321749)) (node (lf 1157564758318907584) (lf 127552879132686) (lf 1157564758318907584) (lf 1157564758318907584))) (node (node (lf 1368227) (lf 1179672) (lf 1368227) (lf 1368227)) (node (lf 1153027620231151800) (lf 1080973873006575656) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1990891) (lf 1130538757407031332) (lf 1990891) (lf 1990891)) (node (lf 3391803) (lf 10066984982) (lf 3391803) (lf 3391803)))) (node (node (node (lf 11208302727) (lf 3309943) (lf 135255500439656) (lf 11208302727)) (node (lf 1417261) (lf 864777994168942616) (lf 1417261) (lf 1417261)) (node (lf 14899822734) (lf 123157382692916) (lf 14899822734) (lf 14899822734)) (node (lf 132507057823917) (lf 1130534363923857512) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 96217938927759) (lf 10469531676) (lf 1044936275599687736) (lf 96217938927759)) (node (lf 93091568025198314593337364) (lf 6641584557038233780252) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 9076798002144061571222) (lf 137997836746760) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 69826975260759) (lf 1107960283043332104) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 13745439023113) (lf 1144019866924638272) (lf 13745439023113) (lf 13745439023113)) (node (lf 1466523) (lf 95668115193886) (lf 1466523) (lf 1466523)) (node (lf 8523620447) (lf 85222218137622) (lf 8523620447) (lf 8523620447)) (node (lf 3178761) (lf 1071934784022380558) (lf 3178761) (lf 3178761))) (node (node (lf 99517413499013) (lf 1008893187614048286) (lf 99517413499013) (lf 99517413499013)) (node (lf 97926681079912863791333380) (lf 95669054717996) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7852564517) (lf 1098969578946330662) (lf 7852564517) (lf 7852564517)) (node (lf 3211591) (lf 1107967979624726550) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1335431) (lf 3178841) (lf 130853024677926) (lf 1335431)) (node (lf 1384489) (lf 1144008873016803372) (lf 1384489) (lf 1384489)) (node (lf 40136939708425) (lf 11543347244) (lf 40136939708425) (lf 40136939708425)) (node (lf 7449927719) (lf 1130531062973005892) (lf 7449927719) (lf 7449927719))) (node (node (lf 900799099506311300) (lf 94568939913260) (lf 9076545771971115532324) (lf 900799099506311300)) (node (lf 3154468903) (lf 131953072652312) (lf 3154468903) (lf 3154468903)) (node (lf 16309182611) (lf 131954817728584) (lf 16309182611) (lf 16309182611)) (node (lf 17114734831) (lf 6124994647185017716744) (lf 17114734831) (lf 17114734831))) (node (node (lf 5570207763) (lf 954870334661230632) (lf 8781623064364780814404) (lf 5570207763)) (node (lf 16577405107) (lf 864776895462899740) (lf 16577405107) (lf 16577405107)) (node (lf 123709622493385) (lf 1130494775330652172) (lf 123709622493385) (lf 123709622493385)) (node (lf 1711438234393477180) (lf 134149814779916) (lf 1711438234393477180) (lf 1711438234393477180))) (node (node (lf 1269899) (lf 131955623747668) (lf 1269899) (lf 1269899)) (node (lf 12685058221) (lf 9371909846634584522782) (lf 12685058221) (lf 12685058221)) (node (lf 12986944728738600517712) (lf 14496784472) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3473693) (lf 7231871355800711905300) (lf 3473693) (lf 3473693)))) (node (node (node (lf 2483200005) (lf 3195235) (lf 129755526299716) (lf 2483200005)) (node (lf 57727112224777) (lf 131954281414720) (lf 57727112224777) (lf 57727112224777)) (node (lf 57730333745161) (lf 105564793733166) (lf 57730333745161) (lf 57730333745161)) (node (lf 1621353596925313064) (lf 138004682096710) (lf 1621353596925313064) (lf 1621353596925313064))) (node (node (lf 42333143932939) (lf 107213658325016) (lf 8707908128071660404772) (lf 42333143932939)) (node (lf 1071961176664260750) (lf 12885426200) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 121510599237829) (lf 17046683724) (lf 121510599237829) (lf 121510599237829)) (node (lf 132507124990184) (lf 140746616209416) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 46732801187861) (lf 11544059948) (lf 1071975465952673872) (lf 46732801187861)) (node (lf 1107989974287270038) (lf 9371909845535072895004) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 1810587) (lf 1130537656284774412) (lf 1810587) (lf 1810587)) (node (lf 2105473) (lf 972854491232206860) (lf 2105473) (lf 2105473))) (node (node (lf 10551960982613777399822) (lf 1966275) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 2089151) (lf 8264925063722461151272) (lf 2089151) (lf 2089151)) (node (lf 942183) (lf 1130504672546062372) (lf 942183) (lf 942183)) (node (lf 3227943) (lf 1062930883168305172) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1543577607) (lf 3244399) (lf 15972810832) (lf 1543577607)) (node (lf 1044936279962468516) (lf 1144037460319125600) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 44535388921869) (lf 105565196386356) (lf 44535388921869) (lf 44535388921869)) (node (lf 15906726091) (lf 135250333057104) (lf 15906726091) (lf 15906726091))) (node (node (lf 774704907479523460) (lf 878294296783290396) (lf 8707908129171172032550) (lf 774704907479523460)) (node (lf 16308920467) (lf 131956428505112) (lf 16308920467) (lf 16308920467)) (node (lf 65426915254295) (lf 698136016694919176) (lf 65426915254295) (lf 65426915254295)) (node (lf 7852564533) (lf 7969876220142187741192) (lf 7852564533) (lf 7852564533))) (node (node (lf 17044108140563) (lf 1144013272338382900) (lf 17044108140563) (lf 17044108140563)) (node (lf 417835) (lf 7084324430306089467934) (lf 417835) (lf 417835)) (node (lf 6241820749) (lf 137998642053140) (lf 6241820749) (lf 6241820749)) (node (lf 3187075) (lf 140747018862606) (lf 3187075) (lf 3187075))) (node (node (lf 29140078370853) (lf 810733704497758236) (lf 29140078370853) (lf 29140078370853)) (node (lf 140750441906360) (lf 131952670244904) (lf 140750441906360) (lf 140750441906360)) (node (lf 1990819) (lf 882796796832153638) (lf 1990819) (lf 1990819)) (node (lf 3375425) (lf 135249997512726) (lf 3375425) (lf 3375425)))) (node (node (node (lf 747680011046158471) (lf 3219847) (lf 135255768875116) (lf 747680011046158471)) (node (lf 59926403915789) (lf 810740295393411096) (lf 59926403915789) (lf 59926403915789)) (node (lf 130856783528078) (lf 109964048269376) (lf 130856783528078) (lf 130856783528078)) (node (lf 131957302050988) (lf 1130534364192292972) (lf 131957302050988) (lf 131957302050988))) (node (node (lf 10671480971) (lf 878294296917508126) (lf 9445705844422462865464) (lf 10671480971)) (node (lf 103916265447573) (lf 1080956280014962716) (lf 103916265447573) (lf 103916265447573)) (node (lf 1777753) (lf 1062934733338279944) (lf 1777753) (lf 1777753)) (node (lf 1684411689229664342) (lf 81373255860236) (lf 1684411689229664342) (lf 1684411689229664342))) (node (node (lf 48929945346057) (lf 109964249628744) (lf 48929945346057) (lf 48929945346057)) (node (lf 2056347) (lf 98966650126366) (lf 2056347) (lf 2056347)) (node (lf 8523603999) (lf 1153059503383511062) (lf 8523603999) (lf 8523603999)) (node (lf 3326217) (lf 675621313334919188) (lf 3326217) (lf 3326217))) (node (node (lf 8412526040113757855906) (lf 774711504548495400) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 117111478853765) (lf 810742496027377708) (lf 117111478853765) (lf 117111478853765)) (node (lf 15638241477) (lf 101165472202808) (lf 15638241477) (lf 15638241477)) (node (lf 3342663) (lf 11006427172) (lf 3342663) (lf 3342663)))))) (node (node (node (node (node (lf 90119) (lf 3244369) (lf 130852890460196) (lf 90119)) (node (lf 56628003266567) (lf 92368641032232) (lf 56628003266567) (lf 56628003266567)) (node (lf 8412670170696942895236) (lf 7896071249239915102252) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16443547845) (lf 1130531062167699512) (lf 16443547845) (lf 16443547845))) (node (node (lf 9740205152082650513412) (lf 3473789) (lf 135256305746036) (lf 9740205152082650513412)) (node (lf 103915460010125) (lf 1144006672784883736) (lf 103915460010125) (lf 103915460010125)) (node (lf 184724396580936) (lf 7896161332227578953792) (lf 184724396580936) (lf 184724396580936)) (node (lf 69826438291503) (lf 1153059509825962102) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 11745353871) (lf 963877533244899358) (lf 1098986069003124804) (lf 11745353871)) (node (lf 103915996881045) (lf 7084324429206577840156) (lf 103915996881045) (lf 103915996881045)) (node (lf 53332287348761) (lf 1130538755527983112) (lf 53332287348761) (lf 53332287348761)) (node (lf 16577880279) (lf 6051207673089068548108) (lf 16577880279) (lf 16577880279))) (node (node (lf 48932092846089) (lf 116559171977292) (lf 48932092846089) (lf 48932092846089)) (node (lf 4362575901) (lf 1080969474288910366) (lf 4362575901) (lf 4362575901)) (node (lf 1827031) (lf 16845684774) (lf 1827031) (lf 1827031)) (node (lf 3326223) (lf 9932685332) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1335443) (lf 3473755) (lf 12348686392) (lf 1335443)) (node (lf 3825541159) (lf 11678122030) (lf 3825541159) (lf 3825541159)) (node (lf 48933166964745) (lf 1080987067414741036) (lf 48933166964745) (lf 48933166964745)) (node (lf 16577798375) (lf 1153029267149291588) (lf 16577798375) (lf 16577798375))) (node (node (lf 1138699) (lf 117660831580246) (lf 8707691955289546227748) (lf 1138699)) (node (lf 7449468967) (lf 98961147199512) (lf 7449468967) (lf 7449468967)) (node (lf 48933972254741) (lf 123158724870216) (lf 48933972254741) (lf 48933972254741)) (node (lf 16040943791) (lf 91268592222216) (lf 16040943791) (lf 16040943791))) (node (node (lf 12013723795) (lf 810742501865848876) (lf 129749620490310) (lf 12013723795)) (node (lf 16577405095) (lf 105563585773596) (lf 16577405095) (lf 16577405095)) (node (lf 123159866671304) (lf 85221546967052) (lf 123159866671304) (lf 123159866671304)) (node (lf 14093889002892771967038) (lf 7231862344203410636812) (lf 14093889002892771967038) (lf 14093889002892771967038))) (node (node (lf 85837127663780156267462668) (lf 1144030862041055299) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 4362592287) (lf 139648580960286) (lf 4362592287) (lf 4362592287)) (node (lf 141302345490649) (lf 16846258284) (lf 141302345490649) (lf 141302345490649)) (node (lf 3440927) (lf 828743700665794580) (lf 3440927) (lf 3440927)))) (node (node (node (lf 10000343173) (lf 3211625) (lf 655430) (lf 10000343173)) (node (lf 101716168335525) (lf 13422952520) (lf 101716168335525) (lf 101716168335525)) (node (lf 128107668906121) (lf 7896161322331974303790) (lf 128107668906121) (lf 128107668906121)) (node (lf 128108474212521) (lf 140747891277894) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 95117487743115) (lf 5100822552) (lf 8707691956389057855526) (lf 95117487743115)) (node (lf 4362444841) (lf 1144024264971190296) (lf 4362444841) (lf 4362444841)) (node (lf 134704738771093) (lf 16107864148) (lf 134704738771093) (lf 134704738771093)) (node (lf 7852679251) (lf 747672309632122888) (lf 7852679251) (lf 7852679251))) (node (node (lf 99516339626117) (lf 1008901984982138926) (lf 1099005860212703312) (lf 99516339626117)) (node (lf 35737953542185) (lf 139648446742556) (lf 35737953542185) (lf 35737953542185)) (node (lf 1728715) (lf 85221681184782) (lf 1728715) (lf 1728715)) (node (lf 141304358904033) (lf 9003074034455920082956) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 8191210140077751713934) (lf 92368640737304) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 4362592313) (lf 864783492532666408) (lf 4362592313) (lf 4362592313)) (node (lf 1990885) (lf 1130522264732368932) (lf 1990885) (lf 1990885)) (node (lf 3178801) (lf 9076897043945958047764) (lf 3178801) (lf 3178801)))) (node (node (node (lf 4764852231) (lf 3178869) (lf 129756868477016) (lf 4764852231)) (node (lf 3154485291) (lf 810733698323546136) (lf 3154485291) (lf 3154485291)) (node (lf 59928820162573) (lf 954862082686812212) (lf 59928820162573) (lf 59928820162573)) (node (lf 1941613) (lf 1130533263338471512) (lf 1941613) (lf 1941613))) (node (node (lf 1215997190170861574) (lf 900827138327379996) (lf 8707746009480191049784) (lf 1215997190170861574)) (node (lf 64324987412517) (lf 6346391615862070296604) (lf 64324987412517) (lf 64324987412517)) (node (lf 103366625961301253300994070) (lf 747682759421771784) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 134706416615636) (lf 1044909887320539144) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 118208171532435) (lf 963875879145463872) (lf 118208171532435) (lf 118208171532435)) (node (lf 1548443) (lf 9371720695450234617886) (lf 1548443) (lf 1548443)) (node (lf 761885) (lf 1130537656821645332) (lf 761885) (lf 761885)) (node (lf 3350935) (lf 8560027918612425900046) (lf 3350935) (lf 3350935))) (node (node (lf 88255274414894044026257412) (lf 10470162460) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1614019) (lf 117659019165736) (lf 1614019) (lf 1614019)) (node (lf 7852597349) (lf 137999850012710) (lf 7852597349) (lf 7852597349)) (node (lf 3178821) (lf 9002749780780306956310) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1106053) (lf 3391829) (lf 101166210285606) (lf 1106053)) (node (lf 11745435815) (lf 1144006673993547816) (lf 11745435815) (lf 11745435815)) (node (lf 12027664485213765386246) (lf 9371810775139363586092) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 1892455) (lf 1153059505665212472) (lf 1892455) (lf 1892455))) (node (node (lf 92918464454791) (lf 3383707) (lf 7231871364596804927524) (lf 92918464454791)) (node (lf 846771849111306380) (lf 963864884028997656) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 7718232147) (lf 1080981571198697536) (lf 7718232147) (lf 7718232147)) (node (lf 1648386740300070958) (lf 81372987424776) (lf 1648386740300070958) (lf 1648386740300070958))) (node (node (lf 79724123619464) (lf 13087522846) (lf 1062957271447371844) (lf 79724123619464)) (node (lf 9002857885867424759972) (lf 95667980976156) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 48933972287513) (lf 1130484879725854732) (lf 48933972287513) (lf 48933972287513)) (node (lf 16577781975) (lf 107761535320076) (lf 16577781975) (lf 16577781975))) (node (node (lf 10330573028832560988168) (lf 123158389325900) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 499765) (lf 131951999156254) (lf 499765) (lf 499765)) (node (lf 1826975) (lf 16845930564) (lf 1826975) (lf 1826975)) (node (lf 3277079) (lf 129752305074196) (lf 3277079) (lf 3277079)))) (node (node (node (lf 872488965) (lf 3375457) (lf 134152767569976) (lf 872488965)) (node (lf 57728185999399) (lf 1008905282241953844) (lf 57728185999399) (lf 57728185999399)) (node (lf 44535120437257) (lf 139649520484396) (lf 44535120437257) (lf 44535120437257)) (node (lf 16577781927) (lf 118757658394694) (lf 16577781927) (lf 16577781927))) (node (node (lf 11476770955) (lf 1335440) (lf 8707745998485074772004) (lf 11476770955)) (node (lf 131403384971431) (lf 12080021528) (lf 131403384971431) (lf 131403384971431)) (node (lf 102762089264516544363790356) (lf 131955623100492) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 17114718383) (lf 9127460872) (lf 17114718383) (lf 17114718383))) (node (node (lf 15944596496403) (lf 900814494413422636) (lf 140746078945350) (lf 15944596496403)) (node (lf 16577355927) (lf 954848888547278876) (lf 16577355927) (lf 16577355927)) (node (lf 778323) (lf 972862741059141644) (lf 778323) (lf 778323)) (node (lf 141304358887615) (lf 828739302619283468) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 990895282651873428) (lf 14362894422) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 8523341855) (lf 774711499985092648) (lf 8523341855) (lf 8523341855)) (node (lf 1153045214564942040) (lf 16510050422) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3195173) (lf 882786896194338836) (lf 3195173) (lf 3195173)))) (node (node (node (lf 11074117765) (lf 3342697) (lf 15972810822) (lf 11074117765)) (node (lf 128105521160359) (lf 1179724) (lf 128105521160359) (lf 128105521160359)) (node (lf 127557845983368) (lf 123156980039726) (lf 127557845983368) (lf 127557845983368)) (node (lf 8855486620552901755048) (lf 127553751547984) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 95118293082253) (lf 286744) (lf 1071947978161831974) (lf 95118293082253)) (node (lf 167130062749736) (lf 139646433067032) (lf 167130062749736) (lf 167130062749736)) (node (lf 9003002018649834406036) (lf 1144046261109768278) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16577880275) (lf 9002758780282980319240) (lf 16577880275) (lf 16577880275))) (node (node (lf 810733704834072708) (lf 107214463926324) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 12953526453) (lf 7379454321087469649950) (lf 12953526453) (lf 12953526453)) (node (lf 1663131) (lf 738675560972320788) (lf 1663131) (lf 1663131)) (node (lf 141304291786976) (lf 101164599672846) (lf 141304291786976) (lf 141304291786976))) (node (node (lf 352291) (lf 109960827043864) (lf 352291) (lf 352291)) (node (lf 141300197744825) (lf 900812289551695912) (lf 141300197744825) (lf 141300197744825)) (node (lf 1990887) (lf 1130533259848810532) (lf 1990887) (lf 1990887)) (node (lf 3195187) (lf 101165136543766) (lf 3195187) (lf 3195187)))) (node (node (node (lf 79187223900077411688054791) (lf 3211639) (lf 140751984918616) (lf 79187223900077411688054791)) (node (lf 11745452171) (lf 10469212184) (lf 11745452171) (lf 11745452171)) (node (lf 16040681615) (lf 1080981570393391156) (lf 16040681615) (lf 16040681615)) (node (lf 7315497005) (lf 1153059507812696152) (lf 7315497005) (lf 7315497005))) (node (node (lf 87420906365063) (lf 963877533110681628) (lf 1062950674377523256) (lf 87420906365063)) (node (lf 64325255864341) (lf 1080950782456741916) (lf 64325255864341) (lf 64325255864341)) (node (lf 135804250415255) (lf 1130511267736879112) (lf 135804250415255) (lf 135804250415255)) (node (lf 1103514964915290292) (lf 1062924286098538504) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 14429708439) (lf 12886237248) (lf 14429708439) (lf 14429708439)) (node (lf 1564827) (lf 7895990176750040891422) (lf 1564827) (lf 1564827)) (node (lf 123160135106716) (lf 16845553686) (lf 123160135106716) (lf 123160135106716)) (node (lf 3514795) (lf 8707691943194918322190) (lf 3514795) (lf 3514795))) (node (node (lf 99517145063557) (lf 783713206245113886) (lf 99517145063557) (lf 99517145063557)) (node (lf 46734412161093) (lf 16107503656) (lf 46734412161093) (lf 46734412161093)) (node (lf 7315693637) (lf 1062940781927301158) (lf 7315693637) (lf 7315693637)) (node (lf 3293509) (lf 972859988790345750) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 1597573) (lf 3408215) (lf 118758396592166) (lf 1597573)) (node (lf 11745419399) (lf 94567664287788) (lf 11745419399) (lf 11745419399)) (node (lf 44535120453701) (lf 9371846803936382615596) (lf 44535120453701) (lf 44535120453701)) (node (lf 7047274535) (lf 138001863278660) (lf 7047274535) (lf 7047274535))) (node (node (lf 110512261111941) (lf 3539327) (lf 8707610890496253411364) (lf 110512261111941)) (node (lf 8707709974640019669132) (lf 864786790262095896) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14295916691) (lf 16107700288) (lf 14295916691) (lf 14295916691)) (node (lf 140203907735783) (lf 666607517010395144) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 9731932296) (lf 878296496611885096) (lf 1153029265336959044) (lf 9731932296)) (node (lf 9002857885867424645268) (lf 7896017197248293535772) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 123709622509781) (lf 738675560435449868) (lf 123709622509781) (lf 123709622509781)) (node (lf 2056427) (lf 127552744914956) (lf 2056427) (lf 2056427))) (node (node (lf 1286299) (lf 622659) (lf 1286299) (lf 1286299)) (node (lf 12953559221) (lf 9371900839435329765406) (lf 12953559221) (lf 12953559221)) (node (lf 53332555800657) (lf 655387) (lf 53332555800657) (lf 53332555800657)) (node (lf 3375389) (lf 140747421515796) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1409392645) (lf 3514795) (lf 13153992772) (lf 1409392645)) (node (lf 7046766629) (lf 900825488254632000) (lf 7046766629) (lf 7046766629)) (node (lf 57730333810761) (lf 7822284274044454305838) (lf 57730333810761) (lf 57730333810761)) (node (lf 13282128667113555558440) (lf 129752774836294) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 7453250302387237781643) (lf 89620666875928) (lf 8707836070477622345764) (lf 7453250302387237781643)) (node (lf 855780147877691534) (lf 954868679756480536) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 119311307530437) (lf 131956428505164) (lf 119311307530437) (lf 119311307530437)) (node (lf 141303419363561) (lf 130851011411976) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 46731190542357) (lf 954857689941966892) (lf 1099008059235991622) (lf 46731190542357)) (node (lf 16577257623) (lf 116558702215196) (lf 16577257623) (lf 16577257623)) (node (lf 1810643) (lf 1130533258238197772) (lf 1810643) (lf 1810643)) (node (lf 9445881521099733975230) (lf 8707745985290935238668) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 10551816850382935736334) (lf 15033983072) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 17114341567) (lf 94569274638376) (lf 17114341567) (lf 17114341567)) (node (lf 843877) (lf 747687708499165220) (lf 843877) (lf 843877)) (node (lf 3326245) (lf 1098959680724058132) (lf 3326245) (lf 3326245)))) (node (node (node (lf 13221798021) (lf 3309933) (lf 14496235600) (lf 13221798021)) (node (lf 128104447385737) (lf 1144030863249358932) (lf 128104447385737) (lf 128104447385737)) (node (lf 1925323) (lf 7896071253637961613364) (lf 1925323) (lf 1925323)) (node (lf 1925227) (lf 138004682096720) (lf 1925227) (lf 1925227))) (node (node (lf 774698310208405636) (lf 139648916504600) (lf 1107976775717748774) (lf 774698310208405636)) (node (lf 16308936883) (lf 131955757334552) (lf 16308936883) (lf 16308936883)) (node (lf 1761367) (lf 17047617662) (lf 1761367) (lf 1761367)) (node (lf 7852679253) (lf 828737103596027912) (lf 7852679253) (lf 7852679253))) (node (node (lf 7822230220957683957892) (lf 12080930868) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 105565532881064) (lf 9371702681051725103134) (lf 105565532881064) (lf 105565532881064)) (node (lf 6510321741) (lf 1130504671472320532) (lf 6510321741) (lf 6510321741)) (node (lf 1157564758318907584) (lf 129751902421006) (lf 1157564758318907584) (lf 1157564758318907584))) (node (node (lf 1400995) (lf 139647641436184) (lf 1400995) (lf 1400995)) (node (lf 1153027620231151800) (lf 109962437656616) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1925315) (lf 1153059504323035172) (lf 1925315) (lf 1925315)) (node (lf 3506491) (lf 118757322850326) (lf 3506491) (lf 3506491)))) (node (node (node (lf 10134610055) (lf 3342711) (lf 140753058660456) (lf 10134610055)) (node (lf 3020201997) (lf 131951998779416) (lf 3020201997) (lf 3020201997)) (node (lf 15973564558) (lf 16107601972) (lf 15973564558) (lf 15973564558)) (node (lf 131957302051044) (lf 1099005862830047336) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 10671497359) (lf 13087506460) (lf 1062950674377605176) (lf 10671497359)) (node (lf 101716973740197) (lf 7084306414808068325404) (lf 101716973740197) (lf 101716973740197)) (node (lf 1108004270019068054) (lf 1130522262853320712) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 69826975162455) (lf 1152996279988125704) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 31337759301653) (lf 1144021520621748288) (lf 31337759301653) (lf 31337759301653)) (node (lf 2056371) (lf 9371729702649489375262) (lf 2056371) (lf 2056371)) (node (lf 6510338079) (lf 137998776270870) (lf 6510338079) (lf 6510338079)) (node (lf 3211529) (lf 8707908115977032499214) (lf 3211529) (lf 3211529))) (node (node (lf 125906229502117) (lf 131951999713310) (lf 125906229502117) (lf 125906229502117)) (node (lf 97926681115941660810297348) (lf 9371729710346070769708) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 6778560549) (lf 1153059504457252902) (lf 6778560549) (lf 6778560549)) (node (lf 3227975) (lf 91270471270436) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 1597575) (lf 3277145) (lf 135251071254566) (lf 1597575)) (node (lf 2751782949) (lf 864786795630952494) (lf 2751782949) (lf 2751782949)) (node (lf 48933703852103) (lf 1080980470344876076) (lf 48933703852103) (lf 48933703852103)) (node (lf 7986798663) (lf 1062957274601717828) (lf 7986798663) (lf 7986798663))) (node (node (lf 7379454313395251101828) (lf 95668451541038) (lf 9445480653445977653284) (lf 7379454313395251101828)) (node (lf 3154468879) (lf 11677319192) (lf 3154468879) (lf 3154468879)) (node (lf 8929188018558074372242) (lf 13422395464) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 140203907735727) (lf 675614715594063880) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 3422740499) (lf 963877533915988008) (lf 9445705851019532632132) (lf 3422740499)) (node (lf 12819308711) (lf 7822284264148849655836) (lf 12819308711) (lf 12819308711)) (node (lf 1008925627905638600) (lf 828747552983023628) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 1711431637323710524) (lf 135249326424076) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 1286173) (lf 14228414548) (lf 1286173) (lf 1286173)) (node (lf 12685058205) (lf 123155906297886) (lf 12685058205) (lf 12685058205)) (node (lf 12987084341976450695256) (lf 16846094424) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 3490077) (lf 747678907372978196) (lf 3490077) (lf 3490077)))) (node (node (node (lf 4630683653) (lf 3228003) (lf 130855037943876) (lf 4630683653)) (node (lf 3825541129) (lf 12886081600) (lf 3825541129) (lf 3825541129)) (node (lf 99135164195684672269221896) (lf 9371810776238875213870) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 132506789404873) (lf 134150821412934) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 42333143932933) (lf 95660598911000) (lf 9445777891021384646692) (lf 42333143932933)) (node (lf 1071961176664227982) (lf 1144019866924613656) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 134705007239381) (lf 1080981572540874836) (lf 134705007239381) (lf 134705007239381)) (node (lf 140753663541484) (lf 7969732104954111623176) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 83418980840614172431630340) (lf 11543273516) (lf 1098997064119550032) (lf 83418980840614172431630340)) (node (lf 1107986675349635222) (lf 123155772080156) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 1827027) (lf 1130538755796418572) (lf 1827027) (lf 1827027)) (node (lf 8658083937) (lf 1062926485121794060) (lf 8658083937) (lf 8658083937))) (node (node (lf 855771350710796430) (lf 17046986878) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 12819226783) (lf 9371729708147047514152) (lf 12819226783) (lf 12819226783)) (node (lf 942187) (lf 882795697320525860) (lf 942187) (lf 942187)) (node (lf 3260711) (lf 1098959680724140052) (lf 3260711) (lf 3260711)))) (node (node (node (lf 2617319431) (lf 3285391) (lf 16375513168) (lf 2617319431)) (node (lf 1044928033423917192) (lf 1966224) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 42336231399437) (lf 9371810779537410097204) (lf 42336231399437) (lf 42336231399437)) (node (lf 15906726059) (lf 138005219033168) (lf 15906726059) (lf 15906726059))) (node (node (lf 1171471) (lf 783715955829489692) (lf 9445777892120896274470) (lf 1171471)) (node (lf 1482805) (lf 15033171992) (lf 1482805) (lf 1482805)) (node (lf 47834326425623) (lf 10402988040) (lf 47834326425623) (lf 47834326425623)) (node (lf 7852433461) (lf 8560172030501967134728) (lf 7852433461) (lf 7852433461))) (node (node (lf 17044108140551) (lf 1144013269854871604) (lf 17044108140551) (lf 17044108140551)) (node (lf 11584834534455200006170) (lf 7379472335485979164702) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 761941) (lf 1044920335634071572) (lf 761941) (lf 761941)) (node (lf 3195139) (lf 6125057700878335901710) (lf 3195139) (lf 3195139))) (node (node (lf 88253503491431971867082756) (lf 864776900026302492) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 565315) (lf 11274911784) (lf 565315) (lf 565315)) (node (lf 1597603) (lf 1130511269750145062) (lf 1597603) (lf 1597603)) (node (lf 3408193) (lf 140747555733526) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1122313) (lf 3375485) (lf 140753327095916) (lf 1122313)) (node (lf 90673421238057828838834188) (lf 900812289282998296) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 53331750395977) (lf 954868679756578880) (lf 53331750395977) (lf 53331750395977)) (node (lf 130307833233580) (lf 1130537662727225452) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 11745222795) (lf 878307491057238046) (lf 8707908139066776682552) (lf 11745222795)) (node (lf 134702859493557) (lf 92369446043676) (lf 134702859493557) (lf 134702859493557)) (node (lf 53332287348821) (lf 1130533257969762312) (lf 53332287348821) (lf 53332287348821)) (node (lf 1684415537855905878) (lf 666609715362562060) (lf 1684415537855905878) (lf 1684415537855905878))) (node (node (lf 48932092846103) (lf 954873077803057219) (lf 48932092846103) (lf 48932092846103)) (node (lf 9224227824150015983770) (lf 9371756724247253647390) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 15101321431) (lf 11006148635) (lf 15101321431) (lf 15101321431)) (node (lf 3195149) (lf 90169885884436) (lf 3195149) (lf 3195149))) (node (node (lf 8412490009117514285188) (lf 783718703803252776) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 125908377182341) (lf 7822230229749414133804) (lf 125908377182341) (lf 125908377182341)) (node (lf 15638241445) (lf 101165472284728) (lf 15638241445) (lf 15638241445)) (node (lf 3375433) (lf 11006509092) (lf 3375433) (lf 3375433)))))))
set_option maxRecDepth 524288 in
private def p35812 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xf7c01a83f6a5970f9c96552d58c464832969d2ad0ced48563cc87a48dff48543f441578352055a37dc6ff0b7a1bea968c1cd259f188410552cb80aa4b2a966c1cd0c46082a965c441080d48860e6817b2442022a964c4c523d14b1e3be92c58fb61ff491552c387c2187c26c8412a5830f0c95fc59123c14af627186c50df94aee8d187f489f313e43e152b9905a1f0295bc75d0fcd13ae27684eb0aa14ad631c92b3a3f62112958c2a704114abe33c92ad8baa1b9a955c3df0be612941fb44f98fb61ff420844f789ee14fc27c52a98d9a181c2f052a781da044a901c6070986480a8b6c3e722d94a9630f84e308254a8e9398061109a02243bdc82d0ef50d0603980a0867f0cfc1b58340a54301140859254a53f17ec32851ed839647b294ec1cd045e082c909863aa5371ef43c2c8710f094a6600781728f1f217c3c74317888e028a189c31706c60c4a94bc1950aea0ebc392915b03754a562c384f0a52715a42bf85aca52316042d8528f8b1a1a7439951ad878246b2946c53b0a6a0ef439b528b808a026c00c80d6a5134a247c1818320514a260c081871f154a1e1a3927ca50b4a149439003047240aa943c23d048a3fe2942ceb31d5208ec7525283a11240341788f96a5033a3c75c82f11d4949fe0e9804f03f549f6557834d18b949ee93d8f8b205205dc7eb527ba4f63e0c0bf8f7aa4f706140bc8fcea4f304840a746f18dbe2cda375c5690a3a16b2340c6f10b8e1baa33ec6810b8a19f293bc8870f8b21943e2527588f611cc05a8108a4e7185431c52718c16080a937c6cd0dd149b636686070dd107161b383610b0a0712935c0fd00550c8e191831d06fd49a61dc8338a4cf04840b952658b8a1ac2427c7db109d498e30b926180da497e31c925d8eba21120f1c1cb007209f40f1525b8cb619fa92cc0ad0211495e2c38550a4ab02b406b52538e261d4a928c143248d493e1d991b0a49b14d4924524b8b0216b4924c53908e516d61f385690811070e2c781c28b6716d429a85b28fb30d7c3f287d8a48f15b40d752458d3a1d4a8d7c3bf235d490e388833709e5490619484f28363065c0d8523f8b0a16b291ec0ad01a948ee0ce819701a948e624a86d290d321f4434523783ae09ac01552358e561ac2906c061241948ce8ab814ea4630ecc1e9522f8eea1d763ae87f3082148b600e85e0a457188c208c3e1082148a61f0806d0825489e3d9886b90be21aa912c36706f20a3a911c1d50c5a1782910c20b243f45a43ba521d8b0211d290dc24d0c5a01d410d521980e247aa90bc0870f5f1ebc90ac87d0eed212642487cb90e21f2a909d169108920264168808a42321ec3e3520fa3f6200a906c3e10822482e04392098fe621ec3ba520788761084678520584d20ada706ce0d05d6359a408c8791021480e1f384430096101a900c5930eb147fe220864a91031894326476991021da4418859e87eb0f7c1fa51fd87c210328fdc87b0fe547e68fc9019043e400a8fcc23704563fda8fbc1cb03c547d6039809ca3e701c423a51f187be17a421683f4a3df16042d651ed85d617ac01e81e4a3d709a40598108a3d304840a840dd8b220f0c39c40d981b2004406e51e78e2616243868736a3cb0e4c337871ca3c720d441b87e0a3c306640e144e989d20f763b587a682b3064c2cf84a90345054e0a9801302b10f6e0e980490c120c0c1298200814b0f741b083da8147029400780a28ec30154201475f801a1d843af51df8b42477639391db911a20ba3cac8790f2947661e0873aa3af17f420051d58bd6078a8dec3bd0e690ab605982ad0211002600480012379474e16d837ea3a30b4c19d51cf804205ca39dc7130e7547361f381d300ae00aa8e5c603080147263018408a38f471431c485990f621628e2d1c1108d470e305805708091fbe41687eea38321f43d751bf82460dfa3dbc053061605523b3c7670f6d02de0ce80b6a37b17a431c919b07ed207e42f881ea36f07ac01547718f5616843b888388f4746dc3d151bb8d060af23cfc56b0f3d46e608382bca36f223c41751b58292050c01551b3820e46c613482bca35f163c0cc8107038946b6389858d0d5e1ce28d5c39b07b146a63f5878190e21e028d3d1a70e961d1c64151a7996e1d24640519f832e467a3c4c85f0f1121564388854a34b1b3437351a390fa1fa240ac88f102946863cc883090334584418476b8ed620628cfc39b036146763f7882d0f691cd63898734a3371fa443e8846a3331f4443c8884a32f09a415c51958c4e192a32ac5fb0dd2173c32546538ca6170c32a51938ede22228c8c0b90cce46228c7c88d10fd46361cc83d2a317075c0ec837ea31309a414a5187a2e60f328c2c7df0f33220c3cc518383d246061ce828ea2ff0fa41f58550a2fb1234274517b825a1b54267517985a645de134839d06fd45d60c98567034545ce8b087dea2e306c40d6839f02a945be2b3871aa2db181c203516b8f5a45a643d87b88fc71dc43f1483b8eba20ec2e05167824200aa8b2c1990389458e24984cea2c3220c440515f8fba457644787a2a2b722543d4c8370f512236447888ca2b302e414a515786aa45561cb83d2a2a70e74148479f874206c23b7c76f0f3d454650d80c1149d06be0cb81ae8b4b064c2ad83870345168e0ca8577074e06ea294c5a50a52168a8a7c45708e5) (ReplayFast.packedGroup 6 0x47fc9b4825126e14dce18484caa6e33d2c7fe8ff726df019c99f52a5a54a48aa9b4d1ff1ffe4dac9b4536d8c0610129b5cf4b20063ff4921c0670c2a490a9b4d1ff00e6400443d81211efe061456251ff80e647fc9b3c12110f547fe039935323fe4d229b2c53f0a8e11d29b1c3b9067547fe23b862523aa21ec09491fea6a73ffc80184211ff94d267ff9001083e3ff29a0c0c500554cfe9158623054a4a92980c74d01494b761dd92a98b0a459294dc56b035942c6072929b041121ce43990b1084242d2952c7fd0f860822951c6b70ca54a76120822721294a1e8f7858126a542b6316821aa15742ac8588417215942ae215841f2155490e20887f7100e121c2c98524a4430bbc55651ff8c96148c29283f90bf615a426951d58d6e148c29291718ad24a42447c58f07864592441c789001921f64388ade90f705cc1dd88798b1e4592439c437083e42ca438d1ef0b024b723c5c1790f1505662ad815890cb18bc92147bd80ca1ef242fc6172539210e21492a2908308b4910483f832e45c241bc5e5269120d630b9340905b066499f470180d61c02415c06d260120a61f392a8904f0f849524825878a4a1a3f2c1cb23a90fe62fe91fe8347064c0d141b7832a06da0dec195037907860e581e083cf072c0f341df8396077a0f2c1cb03c906960c981a4834f064c0d341a1832606821f8c3df07e10fce1ef83f2841b0f7c1fc41bb832a06ea0dcc195037107360e6820c88270f842094209839a08223d5c7e50f551e863f287a08f9b20dc3e647db906e20d23b2c7db0ec91e1e3ed87868efb1f6c3be47fb905a1fea021c8650085200643288008fa321e43e8477391061dca3b6c8830ed91f3e44787ce80df223c037482390be21ca403c871100d0b4643e82d08eff21f43bf449190f612423b1c87b0ec51d6e43d875a8b83210c2e0482190821702405c83f0b8114ce41585328faf209429947d5904e14ca3e7c8210a651f3641485328ee7208c2994491901612421afc7d706bd1db63ea835e85a31f3c16847638f9a0b42037c77300dd010e3b68042801b1d8c006475b8eb600323b2c76500194abe30092aea5fb065c97e52e580ce4b929b0c56b247d4a4e28b9292a59b01b496652e3884e4b8a938c1d324e148e638a923883c717c40f1528f8e264a3a915c06d245547b611d91ec8ec30f9c3b0535f876646328e5c3e7239547261f391c8a3af0f9c8eb42ad80f20ab23cfc1970f3d04ae0cd812a8da71c54369427383ae09ca399c7130e651cde38987368e731c4c39c421b83aa086a0d5c197035506b60cb81ac8367065c0d9420383a6080a100c1d3040107f60e981fc83ff074c0ff440387ce100a204c3e70811199638b8664893f0fac24f41fb83a607ea0e0c1990381071e0cc81c6837f06640df516f872a45ba202c3e7080910061f3840090bb163442e51e7877a479a06ec71301b9470e1f391c2a6bb019c0368f5ea6b70dcc1b6833aa6b300ac2e8821a881b18541f092b508194d5e24984f0a6ab03a401542998ada0552149c29306ca0a629a9c53908f14d4635086bca69f0a341bf534d8a6a4b7629c8474a437180c9765179a5ba1fea159c3b922f10abe0ea921b055e0acc9a3534b85be05523e1c7db0f854d261208636a68f0c641bf53378c564cda9a2c04b08860d029a1c65b229d13e630a84f8a4bb185492e5341845e4b449098638a67f0eec0df533d8a8e13ea407c883101d4cb61f0932ca67704942a843f787be0fda99cc5e70c71082e0e6820aa45f185491753378e561c4299ac60123494cce30a8410a66300c40c18088a65f03fc015532d89b6104a958c1cd25614cae0588550a65317a43088636a3bf466c93951d98cb619da427c77d109e18da437c84f0ef9217635791d8897712ec2a8483d8aea477a3c8c50b15a5002e30c86590dfa21bc43b887d0fb620f43c885c10016058a3dec2a50c460734429885d10e21ef410648538cb21a2a23dc87d10a511de23b854108f51e0e43d8782a64f21c442e532584f617bc23492ea8f731ee416453218c4601b40e682a7264148460e69210a647011c05053218cb2082498fc68b263b1f0c3ed8862a59717f4965531b8e8e4c662c185b0a62f03e405152cb898a4b2a3e9c88f0fa60d7a98ac3b70e920f62989c39d06294c462c085aaa61f1b34388530189b64c02986c5f90cb61acc33d530b8b6e1042984c77d0fb61ff4207c3e1081d4c061f0822d0c464c04966481d876e455a3f9c7f310f6207428952c580da4b149665307898e149a26ac04701351346268853709a94b1696287c2a60b17ec981c6b71101101e1f38406a6034ae420952ff81ca1e143fb52fd8ada06b297dc6270c994be62a3854109e14bde1b982b6a5b319342f082710d2a0af23f4c7e910fa01b496c521184120b343dcd2110f714bd6311806d09f14bce1d8833906c60f4a978c62904a24bbe22292da8f1700fc253811b07ee058c3f3887b0f154bb61f3805108094b1e96380888df31b1437c52eb8cb219c20e1c1c324b14ba618d837ea5734ae43fd52e78c361a2a972c61b08214b8e03092c28667163439d432d865a0ccc1bf52e18b6e483296fc87d107a1702380c61f07c24a9427187fb0e024b76416887490db21ec43652db8bfa194296cc7f524554b3e01080da811b073402f92ce8117022c000808ca5af)) (q (ReplayFast.packedGroup 6 0x11ac40087d4a81f17d49f653bf84964efa958c61d2561503612a85ff28170c04100540785da501a347c5fb0c951a3634685bb0d1d50262fb83f4a80f17d40f252438bee490aa02c61b005e48329e0c2d306791efe20a93c08f131e243df54038bfa110432854018c5219429ffc07b277d4fee30d8061005e4fec20853fd882a19429fdd20901094f1e17d93c6a7f301d405053f7884218da9fac465179d4fce1fa919b0c6d4fc603893ef821602729f6c03904ee47da9f5c03f27d30bac0f253e7888e012412b83408faf20443eb53e58c1208029f1c2f117894f5e020841b27ae07929d5c0412756211a9f0c2d307720cf29efc2c91093212431d53dd873a46229edc257009201d49df53d98bfe07fa9ebd1c1108e49ca9eac84d0c75495e2499256a7a714fc2d653d1808217dc9e682eb0fe21d9c0f253cf84b202829e6c4a707ed4f2e7f287aca7930194152861724214f1e14381faa78b136c20f8412a70b18949c253c380920a4a9e0c5f723ee46741fb53bf8c5217fc9dec21b04020acc0ff53bb8c1608029dcc36d05294ede30581fe8fe735fc26d87f2a76b01240fd53b3a3da4ec62f591c6a75747040f2539d8b1e47829bfc04b088a027a9b8c345067d4dae02085eb0c6e211c8e091f726cf09d4950534b80820fdc0f284a12695428630b90a0a6ab185c1188208a65b188c03682a725494b9e01f939ca587296452d84ff14a9477e2f491df1fc52d3e30a8421082247ec4228b4ea57704849aa9266a4270ad485651ff805605940844fcba3fe3f8a7a5c3bb06791b4624e86d1025512ee26084ba9aff01ac99640ab81563d2a43ec28510e7197c9d5482387620f523fcc03b08ca1e123dec59f0ee620c23c2c483100a200c8d191fb24251bee03392e505524bfa365c2d3061916fe317821a87db0b6c91c41cd84e21782055cffd00ce07343de80ab07da0c9c20a90012016111c221861f20063fec20885e923f6211431945978a8a153c23a4515a5764b921f6c0ab1ffa019c3de84151ff24004223844320063fec1208f0681cf132420440ab9ffa019c7ff81cd00ea1ef420a84fd26d64ec49d983ed089218a410d829b01ce0c9c6bf900b258602ac9b840e78f7a07347fe8fff26d64ec403a84fd27660fb42248067082a3fe4073851520160cdc7e5817f10f914567fc84fd0a2a05fc43993671f95039e6bf80750c52086c14d84fd082a02ac805833726fe3f2c0bf8ad8815716642ca859700ce187c96184d90fee1fe43c293271046039c07286fd0df602ac2df86cb075e1dcc44892e70e4d4ece9b587bd1ff6111480153b184a2400a9b5cffd00ce1ef420a861508221fdc8fd8807108a4ec40e683271ffe1ef420a861526d6121c2cc90052016403426c8ccd0d6a11da9d8c0670c2a10448fd88450c764ebe1208ff8a75b173433b53ab815e09ca9d4cfe308ca4e7a9d3d08f26f14e961db83d8839b3d2c7fb8ffd0f7a10540e651a98bde02a401d827b018646a41fa53a395c2141c66653a18c4a17e4359864ca3e3118c8f8539f8c7a120a9cec4a707e54e6e2fc864ca7330ef41bf4515a586136428a5397a69a4c429cac7990b494e261b281b0a6fb179c319536b8bca18ca95ac5810dd51b3e3679336a3ab15a426650a1a1424dea847c8451fcb47ec9154f078c2a10442f492b490e73dfc7fc818520011ef67a5937d00ea47549be8075211e3ffc43987bd26fa3c1c1268fe51ff94da60a2812a9fcb3ffc7f2936b1ff205fc8004fe59586136c9b590009fc700ec9b44f0780ea3f8c050804b008a3c1a7f1cfe300ce08747f2537d9e963fdc7fe87bd039b48ac3fe87c30c46019c0e653538be60fda0e6c2a503994d2610592b908252d3e9c4863694ff29fc5e98161169d3d9e15282089ec7094405047bd8f7a3ffc7b3935d1ec51ef63de935300ea4756128908f8142011408980a28f7b47549a98fff1ffa105c3de937d211d1ef605181131ffe4adc977921b0c4a40143de9006a4431a8423b51d5a6a609647fc8fff10e64d4c12c93491f964adc90192cb08ee475480483131efe05dc91053938a8216c2859c6170c4642ca858c2a521614e463138650a71f089c962538d873606ba9c5c3b5037d4e262f184049fcb3f9430a8411256618ea28ac7f9103e14529c3c0b101a94e1635b864aa707094403a809ea53b189c98750a585b204aa846d29d214a08ac84652b79ffa105c7fd4fe18a8216b2783cf071fca3f8c7f0861500ce00ec95b93688c7b201c3f5463b8c7a16dc31d53818b0a07029bfcffd2002136c7e5516d899245b29bec4770c4a4bba9aec04b21294cfe2c881c6a617370c6e28550a48711941fa5213a6160fd2327c5f90d66193a7b2c07310f53d8e7b284171ec521ce0398873002621ea8ffd19b26f1428690993789ec34de42f4803f108e468c1fb487380e6028443991ff1ffe08741288259211a3d848518065267e105c85090958bfa10127afc45908f121ce8ff8fff10e60d049a98f5f049a3d84852924321453d7e10e8fff0a4a164c84a8f651ebe4dc49155095890e200c8b491fb26ba42cc9159094a6bb4dec848935d26654dee03282a50c2e08229bcc5e90c6d3d9e7b384211ec921ce8ff807310e602829bbc61508224dc6907848690e73ffc439821d1ff209349b85375a5724b329b4c46523e147fe03980a1043a) (q (ReplayFast.packedGroup 6 0x8744c841e399fa0d9c1bc82951a1a078c10e89351323346c10f822b1a2e4f6469849358336067413d89351bde119c8e68de503e7087c7ff41e3833606740f9827b126a37bc23383e7239a3794715802b1ffe188c03685cb03c610143d6875d882a1d720f9c19b033a06644c88d1704f224d46f783e7005617742e585d30bb2245449d84050d4207cc04c81089323349c695819b033a06640e991cd0056348c6f78417123626444be86a10c92042404c844caa6b0264a99c6490899394e90f80869c6f07fc0e985c90055387e1d383cc926b066c0ce8933126a00aa6f7cdef08ce118c6914def9a5611a470a4ce79bde087c11a8ce69bdf36dc1148ce29a3f347c11b822b1b6d347e6e4821f1bd533f61b38379052a34340cd819d1bde394c01581d31b9a087c68f8e1f1c6e188c69a81d31b9a09dc48a80390b96101420a889d241a026467e4d1f86ce0de414a81d31b9a34d413b8d1f126539c604c825e9ca70d9c1bc82951a1a34d41f38e1f1ca654cc6e64e539bde38dc31183e71c3e00ec2e481ff043a394c738825719fa10749064e53843a37bc71b806d0c460f9c70f841b0bd2394c3fd84109ca7188c42693f71ca534360cd819d03aa00ac1f385c91a1a34d470f8e37007654d46e681ff043a09241258cfd1ce210d4a9bc615241954d61f38e1f2a6709dc49a8d1f88ca394a686cd1f1a19471e11b91c70fc9347e1f38279126a347c69184631a55347e1f38d1eaa6308dc3f2952fa382211c31a4d0d8b920f9c686827b126a347e23484671c2934360cd81971a46349c68b85ef03fe087412382490496347c66c8d31006a10d403086150c6e211c42691a30ef60fdc04484a103020544686552d84f2345aa95c161037107f618181fcaa5303040d241f38c92097c0e9802b03e61782a93c3eb09e5549630186010995548e3a28559230e1c72330c7170cc21542a90c56d016a02b42a883690361547e2ad919882db059c0b6802aaa3b15d40c9855b0ee5546e27b84fb0926149aa8cc4930a321332a8bc26f057954561dd858b02de4782a89c5730aea324aa88c3bb02d606faa87c5470a8213d2a86c1bd2a171e8c2cf5509911a45741d794e3037a1a0c06f847caa0f161c99e847caa0b124c2c38519252f4a5427986f302b64a5aa81c5750aee2e2a76ac417085e3b52a80c20f057553fe0798476a9fb19fc35e54fb811e0452258c48d0a0612c2a7cc58d0e6d53de1b294f488b714c422d84ae857f1abc15dc2bf06da0aeaa7ac0f90d420af23aac6af0ea953ce3a394f18d3e53aaa77c73d252153b62ff8202a9d70f0439c54e98e9a16caa73c3b707a5539624d812aa9a3534444254e3875e15f439354e188b202daa6bc60503fd52560969494a8ef0e44a3b86df0f42222ca6b54df8ad647baa6ec39728fd46ee06f91ba85cb0b940d354db8ad64a42a38c56928e1491e1cd9246a9b3083c15c54d78cde158c38f51e58ac64792a6ac6a101f211e2a69c57f0b61534640884b0a9731164a5c54cf8e0a1c2ca66c6750ce61782a65c3a90e49532607c82b6a98f0e3c36f871aa98b0d4c1e954c38d3a1afaa5dc0cd2975530613480f90d5e0f0415e54bf8e7a16caa5ec1e9061952ee063802aa97303b405b54b783d2096aa5ac2d3062152ce2d985ad0b061d42a58c603080d52be10a8338a95b1d1c2d942f5871e0bd438d54ab8ad606baa54c69f07820ae403c82bca9430e84a5054a78d420ae2a52c2d92947125c09554a18ad651b2a4fc605040152761ca85670cce1c72a4dc1e9061d52661cc947ea92f124c27954958daa0c42a30c5c728c1524e2b59490a8df094ca3754918e9a4a42a3ac3bf28e9523e1d78725291b456c0de548b8172199c14a5199826a068a17ad19905e9522618a948786e60a42a42c3b70e960f62a41c14b035d52068e184caa8ff0ecc1ec547d87660af225cc4b90aa151ee2b5938ca8f30b9c13f54718afe51c2a3bc38b0aba030409e81a6a8eb03d495454738ad216baa38c5170b5d51be02480a0a8db033c0d8546b83461e4e3cc8792a8d30a3ca33c26d0ced519602a936ca8c7180437494618baa19da8aac3b1069e4552a2fc4c70d01517602981faa8b7056c379833ca8b3083c15b4fe986a6194a763c5ff03f93a7e2b5919e9d3b15ac0d840699fd201a4036806b1d3901a67f48ec700d23a7a7f4c05d00be01847f4520980be109c31180892412104aa2bc5f727d951562ff9453809207faa28c23327d94fae0c093eb0f5e022aa27c041280e4674955516780ee459aa26c6230411512e90b93eca89300cc90b942aa88f185c02f820aa88b185ca21c5eb0c6d51060278116a6a712ac9a9534989ae4d22909c079242550fe30b8638a79b00c421993cca87b013c0ff543b887618eaa0bc60b282d50e63e084150ef6021aa1bc2350bea0bc404194358f5e0792a06c05328194d2e2fb934a82af01340ab54338566086aa18c053060e07ec1d09278a85f014c304830b040150b60288402a85717ac9f654298c16015c2045427810e4f563bd93d4a84b1f7c1e654238f960b22a10c615085200cc2f5884ea83f09cc1bf46638cc609caa0ec5eb0c22471c9f6541b80b6021aa0cc12106020552a0bc057080d213e4278086a82b0a041bf5413898a1d8292fc61124bd50462fb91f704ea49528b6c057277d1f5602a916c88d7) (ReplayFast.packedGroup 6 0x1ae4326489d833606741f3804b005516666c9891706ce0de4451828f1b3202ec0f185991a1a25f4497889d0842105c70d489d9a3e065c44e8b2b13c2024c9fa8d8c93c3290c4f080c114292cae04b809513b2281c06089fc913b347c0cd819d113a00aa497cd1f03360674025802b165622764978d8104ee245404c889c925f24bc13b8d8096570d9c1ba84150842107ca588dc91cca130c26282771cee357c18a82f1124d25f60f1836706f2228c147930c8b33346c68b821f0b3124d684794448b33066c2a2853d033a25f46918603009610140158415088617649968d2f0cf634e435a85991a81245e1b3837911460a3c6cc81e307ce005c48b8d231a3624d44bec4170c464cb469c930d274e34c248bc5970bae0d9c1bc88a3051e078c2e4867b1b3202ec1b794a707ce153c2a2819d03320424239930d1a3e3634232841712fa026448d48a39b3202ec6c98d13033a066c0e98049005647346c6853d0a96119420b88a312fa026448d8d850456089c6d08d89088e50342668d9d1a96129c4c549158336067448a89170055264635a82c9059a398413a827707963ffc6ff804904a626420fec22925a902ee0f181fd017625e62fc8d0d0eff196c061c6b30ced001e20b803b09061fe440280070efe030a099c21d0a9e15149d084728177066c0cb819d1a6233e47278e33005e108c1f080611c6e318413b8dc903a647342268e1b165625e44be80bb0056014c6af81330eee021c0428229047e05d46f58d351c0904ce8d1875f02660fca630cd3119f2393c7198e3700c2108c017819b032e06747178dc903a647342268e1b165630444be802b00a607d46af8c61026a04f404286ff07e538be0308423005e38ba71bc061084600bc0cd819d08ca386c8e68dc91c5f08d4970944a9beb0a3c33e4def81f228126bcc2df0d01351e11f8e049a6b0c946bc4ced8c5233b251eca25147a0b0c50c4d018c364832676c24f0c99338e8b592b099b3018490592e283fb078c66c865b03fa0de40cd8367033a337430191cd051e19fa66cc1fd0336067466c91cd19bb337421a8d3499bb33cc2168cec99b307f40ce81991a8e33646808ce304ee08dca1587b10f9638dc1648cdd0536045c0844d47887610a471541fd99be090c6f78cdf1bea337c0fe82430c62153c2a2853d0a964c2ca24941d00be016c02e8e3b1bc2351c6b98e27a4260c941324df99c2237946df4df5805e090c318819b033a47342268df52a6e38426fac02f1bf238ac30a80611be937e60e9819b032e06747f184651f961fc44be8bcf165618543be802b03de022c0298c61026a35622eac5d50cfd37be0cd819d1a4e37bc30a8061239a348c01a8df5a63e4de20fec02f03f937be68b8d271bcb0184a104ddd810e01846c94dd98e761d5a37dc0a90df536ee11b942a9aa701842094d458336065c029815099fb196c91146398c2618e2673c0610472061c04445998b5616644d94c1b8b9a19fa60cc74118f52ff62fe844128012c162328a1683fb090ca9b41e383c63692041c05d02ea020a0f1c36706f20a540f181fd19be2c140258d8d04f63512582ccd90096012467e8c1a8f034e7c1fa41fd83fa344a1fcc0610bca090c2148615109d07f60fe8ce704f601fc1b38379052a1e020fec1fd04f601fc0f1836706f20a541fc8781822e285a1fcc06108ce37bc7278057048650847ff41fd84f634340f1802d06ce0de414a819706ea07f40ed81cb0be208d49f687ad0f6a1dec60c83f907c20184a258083083a108c70a8e5900aa0c546ad82f1160a2ff405e812f0eb50fe660c8625005a1e041fc8e3f0d6e1c647234781846a17c49f687b10f0209eca2580070186339e2338e2a87f30d9c13d8379052a339c1fc8e111a8b11a460e4ce79c7e076c1b3853d06ea152c71784331c22015418a8d59099e0bc42548bfe9833306413d836706f20a5460e4c19846a17c401684671bde015460c8415289601847154c1988ce08d42f893ed0f6a1dec8eb84c31ab6392c0c1808b084e38aa0fec27b06ce0de414a819b033a07f460c91cd183737bc60e4c1984f60d9c1bc82952a763ffc60d86491822108c6e14bb787ea215e37f808683fb215c13d807f06ce0de414a81fd19ce3ffc2338bae83fb09ec68681e306ce0de414a819b0a7a152c0ce91cd00a617fc5db8d4503fa134c6dd82291bba354c6fa8469095630626ddcdef175d351613d8dd91bf208a46f24bb784f60d9c1b78345047e2ebc981846907aa389c1e58baa90af0d9c1bc829510ae351411f827b176d351642b81e3049608fca968779100e3ffc6e184670846120a42bc8570496093c6dd48579a1a189413d81e3002a005c1b38379052a0dbc909821b1a8a17fc42b85d525b146a623491a89a8b484c03f836706f20a540888fff08ce285a42bd2130c4a005c0cd819d239a17fc91188571a8a37e423493fd2351215e1ba854b064e54fa3f7c8570fde0fd2a9fc1fd0da554f68e087c8aa77119c7ff55398aee5432a96c02d0a9e151429e854b2a5a54e4043552d805a153c2a2853d0a9654b4041953980c24c2aa96c1811a9e01546df841d1b854c7e43780869c6f0aa41644de588d22eba6e6c629043534d621d8e1484134c7c10441e383c634362a7854508e533f667e952d1a6933f613b827b1b99078e0f185969323066c0ce8e36926b)))) (q (q (ReplayFast.packedGroup 6 0x9a48a9429786e60a5aa0ec6d725bd50263378f188d271a4c34c85e09e970b4c7a55405873e06ba9ffc58708f14ff61ce81f70d3709a414846958d2a1a6c2f053fb807a50da9fbc41724b91fe620b87f89087106c4214d5f8842357a296c1972a41116e296845aa7eb0e24a914ce7884e339a66cc42719b14fae11b9448a7af08dca22525f8842497a9e4c5f727ad477e21091dea78f08ac9e453c58c2a4fda9dbc24b27fd3f2e2168fcaa14310b48504f0788363c1a420c05f10814ec63038400a74f179c31c4d738bea35ca9bdc0f129f54dde2bd952a810700c4041535d8afa523a8ccc38d23314d561ce949aa6a708dca0e534b88464fea99fc06b2789379611e8de4a48700e49214f6780ca3d9a248c3e509211d8e0e8876285a30744168520987224822730c57d1cc137ae1ca8deaa63f0104a04530b80da5132981c55f298d4b8e01f9352a5c301cc93352d9874251b2969c56d29054b3e02793c6a55f08ac9bd482780d6209a952c3b52551214e30d82a910a5071e2c781c68407181410140e78c0e039a938c057276d48ee12b9454a45b11149ae521780ae49c2905c3af22ba22342be8e6103761bcc0ad84f4a4131594a9451db8aca0f348c29528a33b06bc0d880ad2369454610a807104bd42c60a481b29cef15f443f915d111a06f4732c2a929c539861d787249cbb0e542b3879922c2068ca4a916e9cb3157c09b83950345393e10792689c97160c1de8736838f0efc08381c69c8f1d0c2ba859e8427084c34d91969c871d648d64e3f8ae6156c2cf4e3b82de20b2274c4e90375220e1b68361052102a60548037110538de2bd8161037538ce2c2874d0b6138be2c78e2b81ee459270dc59f1c2b476c3924e1187725162702c59107861cda06ec69d01b937f61b9836303d20a426fcc39d290e0c3a6f5c5670349378633386be8e6b0f0434f87349bbb07a41324dc987864cfa101c04f0516080a6e1c60119f9210e01a85e9108618542f49273006a211c42291a323f60fdc2818d529b7f0eec8f04157809a06a496781569b43017c9aa4d9d8c0a0a240ff4d85a34647049a540e780aa039a6c0c0410bee0fda689c19b033a344a6bac60125a535ce17881e49abf01b492f4915a34624526acc0711b0935066c68d9d0832364a4bcc5f712f104ce0998d751a82357c91d4cdd80da33724bcc04112f104ce0998cde9a9f01042fb91f69a8b092c6c44d27803e48b24bcc3f5233a47da099cda512f204ca66ec623254927762fc877e939b1ae495749c58bee4faa1bac375139a04dc4ee4375827a04e44e2413380fe36941ba8133082a486c66e8da09a27074c027802a826704cc6d046ed82720792099c37500fe3694099802d006a00cc0188197033a036c1458dbf1a9e180c90d8409098a113a099c6ed0266344c3bb8ddc9a2704cc6d2854f032e151429e854b033a470406d827505161f94689930a8ddb013c026805102661bb43bb808700c2017c02e8e111ab2370c6f08d730bd24fac1928dfc8ddb04cc6fc91c1234604cc6d285e907ee12846898d591b864d4c0f28e3f05be04e4300808b0dda1dec366884d1c86184c9bc4d13826654da1bac375005e344a1bac133017601642cb80791a4e35141ba81fd1bd5349e7198d271c5600bc21d94269a8b18542148133241924562f483f486eb108c72741339b4a08740998d451b02362405d891500f235142a7854508fa196c099821d06ea152c48a8d47048608d46e486051b1202ec00f800f2446080418183270da5351e1218d469b13013c6c448a38bf2228a6ffc86b0dc1043e026810e9a8b351466f4d819b0208f46d04d898c0a0a2c0ff4d85821602ea6a2cd451aeb003c02280ba8cf7066c0ce867a9a8b351410e809b0176357e08585969a8b153c2a291f29a83153c2a291f3017534e637f93309a6b45ac8fb4d3186f20d9c0cb819d01aa036402782909a5f013406d4d2b8bee0104691d21723ed347e06f84749a37088c0434d0d8afa06f2630c63d07e92ec6319919b1fc52ebe2b383950e392cae8af83cc932345444f3491f88424dda48bcda10456361248ac229048637aa47ec42328091ee615387b92561220e441813e91bb117c3e7482b884e20aa45ec17d09b648223b3c0410bee3184a2b467b8b92172c015459980ca42c20f1c4a5134502ee05d81e30b3234343b3867b1c9e09449d0467b817616640ea889d0ece38540f1819b0a8a14f42a5819d0c62346c33d8605009208040158e2b083622f41208dff064e0c941ed83011cba35d427d8e591ab6134c27184ab198122f60cd81970332237447e8919089222f448a891d0a3205cc48f81611ae9245625081371a8a356a33dc7671a5616646868d1b0c5a086c14d80bb03aa227470a81e30cb614f41bc8367032e152c14789171ffe08dc6dd8915175e1ec40238b2b0f962eb44c883ef0cf62ec430084d29a3702ec2cc81d5113a1d9c70a85e91a56087412682491bfe3ffca2891c1108e38ac68bc41b142b18549bc4767817616640ea889d1a26285410e825104921d9c70d8dc91c66119401d82770bee47dc20b8c61a33a0fd23b3c54f0a8a14f42a58c611a2e3f8c7e587f10c2a1d9c6dd930a9a2f38446df861519f34ec46dd4c61884210b47084a158b323434909859692fb36ec497d4230f61245e69582771ffd001e23280069147) (ReplayFast.packedGroup 6 0x225c331944cad07074c0ea825cad03054c09b8f82acff011406a567d8b861ac2b3dc3b52cf30e641ec56778e1a2172b3ac161031559ce32486c2ace30ecca6255a1877a5682b37c3b106a60f52a80c3bd0e7a55d28bac6a12a01263e4c7879a8cc70e548ba42b18562198ab36c36507a504ee1a980a4826304c409d87648e471a0c3798722acd70a3cb30c6052cc159a610b82b6accf0a44b32c04f2cc717fc100566180920802b2fd15d111a516c1b991baacbb09a48c888910f4a46eab2dc5fb0c9a173c37456598bfe0a4a8bac79922c245d4b2bc2ef22dd59561c68561027a068a8c8c3950ace1e648b09190a3770ebc8dd56538b861ba28c8cdeb23221c72b28c7990345593e02b93baac9b1e6c3e882f2ac9717ec374564987660f52b23c0130036026aaefc567072a577c6f55645852a0a44b21c04f27c95906011801501a958fe027804d06191aae35286aaac7b1924132563b801e0542b1cc31100a60c3ab1bc04704b558d624a8550ac6715f41d781ba9a1b0ebc68656318c7e1132b05c6e72c154c7e20a931eab5b56b456f562f8b9e1932b16c753206558ae1cb9230996f19bc65b56298bfe17ec18955a78b0e569aaf5c1072bd5589e34180df05755896ac68726ac47075c0ea82b8ac374cbcb0d543d873e51540a5943ca91b538c93bc3af0afa5232356d27704fd1a9e35386ad0bc158862e68678ac3f1a0ca71561d82d60594015561b8576545c10b802aaa531c54a945619809a013c18946638166198ab0bc6490d81585666a8741192956461cf81472b21584e3d3898f8f2a062a258c6d5025a12c24c6c98d131e00aaa1ed611287a0c32a2dc57d075e4574446945aac230c343048310ac1f1bcc27d560d87760ceab05c39f028e0c4c02781aaac13116406b54af877652baa22c2d3288913a62bd850309d1581e0238150ac0b051493555fb876e57eab01d17322dd5806231931eabff0edcaba55df8f42577a5d0c3ab075a2e82a0fc54d016a115ca0f55fd8a9214ec26655fb8e9255d2ae6c6252b9957e68c283cc8f271e4c0c855f58ac257d292cd259001e48f2afbc561070e57d609b81a2ab3b567464a55dd873a0bdcaee55f3873a07d4ad955f1802e00a40a855ef8c5a1ac2af6c58d0e721cdc3519450ab171bcc0ad958aabd71a8415d55e9847e090c11490c49d8b089c76255e1abc21e9aaf3c39522e9579612e86b901495546a6695510bc156263a780a489d31234274515b875e15f4ac494e29df70ebc8ad4ed19da208ac77d557f872a55faaf1c2d3067157863ca818eab4b0e54ad255df91161c7aaeec28306fd576e06a828eabb3478403b9164abaf0e740a380d103555756022809aaba733ac1208cfaaba31e940dd55cf91021934ae6c6270e7547ae8f592590529572e2c38472ab930dcc14755c7808a0272ae2c6e70629564e2c39592ab8718bc03c821aab8301c404d95bf80220422aded5bd047208b47fb55bd9d4e088475255bbab7608bc1168eb2ab7740641228ea6ab730e740fa81470619522e1ca948aab6f1bcc394515b84d20adc8cb80df0d06456c6864df983ee37e2adac0470625456e8ad94e2a95f05aca5751b984d246e28bbc3bf22ed4ff633a93fca3730efc8dc55b381a20a3a8bec50322f956c634e86c0ab5f056c8f055ad994e143c66254558ada5152ad5c587077a1c34acf55a98ac6119c38e55a7a6ca13caad2d17522de552e096954aa44f489c37055a387121c6aad0c70d0e75567e34e873aab3b2b7c1a68becab37494c6da51b98d4246e2accc1e90525565e1389550ab2b151c2795593aa8e13ca332c4570d461992ac8c1ef061955d634e9574ab1f0144266558da89a225aac5ce612b13456c0dd545b9cc2516c0dd558783b2553aac2c219232d46eea7191bb1a19560e23490e2ab03464c6f5557fa2c21e642b38deb0e3a02e433393dca3671abc8d9548ba2c21e641ce85671cba37ac38e8373291555f638b826d06fd55ee34186bcaaf31b549aa526b820649aaabbc1e90cce1b546fc55758b1a1ce2ab9c5670e394cbe082932eaae3066c16a9176aadf159c1ca956f0345555608095548da30e7c16a814102560c4436884970dcd55be8c9916eaadb07d491e556b80f6086aab4c54f08e5559e2818cc4aacb1b9c18855638282051c01555618dce0c4a0dbd15f036d557e3729450aabb190ca284d318cce34c25b8c3a5074e2dc2aadc16d23c10cce1de8332aab30dcc1b283790399555e1b98365061d555607d802a88fb0fa423e555385ae1b4a8d9c3c12365554622b8664aa9f0b54015554d873a45dc8c582d70bc1552e36a8314a8a31c2ca28554985a60c52aa3c54708e507368c581cd06fd551602793d8aa8706c40d7804d24a9550634e858d077a533c39d553f83d2097aa9dd1eb24b2460aa9bc69d0b1a54b61de8738a98f1a74a63552b878246c2a94c2d706fd548e1fd86e50c190a5e14b8314aa4321543d854fb86fe462c13685e0a98f16341e1944b0e7552c61f48472a94f07dc149549b80a21022a4ac73d2359523e0598272a90f36cc159548385ee0dfaa36c59107861ceaa2cc6e110d62082a2ac14b03651aae35585e0a8a31c142f0519d8ada4672a26c7e30799512e19491e0a89345bc09686d509a151161dd837ea86f0e7c188830f028e535aa15c39f25a5508e0f88264a843)) (q (ReplayFast.packedGroup 6 0xb4c9cc4a0788fe281a75fd0b51d7e089411e8eca9d7f3afc1189092a16b42d477c822321b15906542851117ad0a5e1ce805100aa0a5aa25c1990e260f0c8c582d328961c2c414830ea587228456c84ff15a52c1683290391e2a3f2c82b485b873a1a74389872d0e121c0c8c594cd10b627840fb92590525216e2f096232d6115be2f086e703a60c4a24fc50d0a2232820a5c593016615bc2c6869d296256ac1de873b0e0a1c2c0a5885b13c24964b4d849f299a1af414995990bfe4e424f0c26927fa588caa8485b8166052c2c9869d0b1a0ef439d95ab29621c8406c92c30a3e278414d9623229e514458286b90c06523c42d9057207210b48324b058b26147c35e91d7291e419c78a9057207209ec58249e1a4ea003c20189e0aad301dc03c95e293c3164c28f80d92b7e523c7588f1520ae40e421789e0a58702cc0a5869d0b1a0ef439d870b0e0a56ac2c9856f0e42127caae86b901b2164c290829b082a4b0c42dcf1520ae41a4832868d26a6216c80091a328523f8c81c555d8d3a0ef4b11858d0e7652c435e95972ab9127e34e858d0e265accab4849f0aa2115c93a96b100e2190c35e86030899052e34e858d077a1cec385870505a652c405981992dca036491e9641073a55f402681f5299a052ca2856e583321a742c683bd0e761c2c38282d329621c4cb72839d2afa462ca6694512cb21af2b72c10703321a742c683bd0e761c14ad58593016615bc3a4871323c20cdc0b28521093e154422b96e5291e288e82b9069202e0a9c510847f14455b962c985212dca5b9e35e84490c0619fab72c64908f928468d192d688fb284423e56e3a3860c0c26856e1a316553eaa7837eadbf2eacb6c56d185520a9480e52c38b264b0a5d5c3a72dad11f650f96d108fa2eaab6ec5cf0b861b9ab6dca790a1a2e52b6cc9ef13e60b144f5550daa1a2dae5a68b6b05822d72b6bc38907995b4e8b091e4ad7715dc1d396118b421e8c0de530b84564c2a285cc8b0a1631f2ae2d1e516c9564655e850d19154b4e2bb83a7165606f2924c3ab2a7111f61608a0281670e7c96980b303f31a7423b414b862a17ec35e40b3832e0e7c38983bd05a60dfc059869d0b1a1cec0fc870b0e0a462cad5814b24920504ab2847d056655f4ae296b12d7607dcac855c5819e045aac8c2750b261484b5886750d7a190c2fe948f12f3405c758903920ce400482b8229085e118c4bc55658d3a163403894b10055492634e858d2492501223ec1f90d3a16341de873b0e0a0e7c389819723160b4c1bf847d02825594a58961aaacb1a742c683bd032e0e7c38982d306fe09ce059914f04e5523e45086d088fb0b4c1cf847d06520d44ab285c90b8a523cb0d812b0a6e5012ab2c1ff2b8907e60a381f92aca14e4a0255658d3a163423c41f9802e1a742c683bd0e761c2c382839f0e26065c8c581f9299a07d4068829283f30e7c0a381f9254206aa0fcc39f0d3a16341de873b05a6051c38280170e16065c389814b2aca07340fc8315266a17ec9a84a7f9fae40e483291f92092106c53f5565801e004408480cb022d54367af94c7a98e2d2c1618b48a98f0b141638b589ebf15dc1d3950c8da32b642828ac488fb0c44366943c82973d7c368839f0e26065c1e1918b0d3a51b42c682d30e0a1c2c23e837f2afa040c0a594c7287a0504a589236a87b5844ab2414b873e065c0a594550ada0a048bf83150dca17827afd5d70da12286283850d19811b468d788a1073e1c4c0cb83c323161a74a36858d0e7a0b4c1bf943d08fa512c368447d8d3a163423e8f5e8da303f4a4785d70b8a49acb0e86d0a87b0b4c34e946d0e0a5b24a1e83452b212846b698a11058e27faac8c389144e0e941e687df22c25642b6ac64923ad564652791e514353d7e6e48f5f2c3950f61cf81472b225844188943d0dcd582e2838c9091430e7c38981970786462c34e946d2d921d242c6888f235e4784aec80fd114247fc16987050652051cb08960b2d2d5b4e16182c513f95b461608a12ac1750ac2eb85c52c1647fab67c88d22ba46ee13483b923755b362b692d8ad970eec71756c981ee223ab63c29500a6527ab4cc39b24cb0ec41ec4881910218949325573872a1e648b08deb2ae602e4b4c56c582c2584c71b56c38b1e0ed471556c1841e5322b5fc1612bc14e961cd93a4ad7b182437456bb855a0cb2b5cc0890f5e47dab5bc56d03615ac6b4d96b10bc156fe03895bf013956ce8c5926a9e0307acad94e8d9d1a3cf40c18f00ad6b012404d56b38042006c08456b19a4e009408456af83b2009c00e8173068559760c9819515d956be2c795aeaab7162caad550f87320eccb2e53ffaa1e4ffa858c56d0742034485856ad8dbe3312b55c3b52739597e1dc965ead5304dc7cb520b8b0e482ab53c3890e395a9602892548e3f0e3c38f558b8772083c1d7857d1c9e562c19d4cb7873659ba613ccb7184d5a8e3579690ad4304a42a8569f851e196cb4ec6050ced5a6e011801d02115a663338292ac9b0e3409a964d23315a5e2c685e128a21aa439d56958e7a5262b49c2db06753bee10783b91df55a46107968f8772465ab12c3a92c490b7638a82dd06fd5a36010801301a95a2e01080d4ad13457444691ba85eb1b7c2af813905e953161d894c4ad0f59548c99302a89b0e54a265685869257e48cc544d9122) (q (ReplayFast.packedGroup 6 0x1814a29430b8b86306a184c3090d3a12fc07680f30b1a052c05986b908e6151c29c8a0725a61944ae6836106da0a44185811701b60534ac7430ba45a4c8c26643098d3a1634a588473229e153c18486bd060e5b9a184c69d097e163423985590a9e14e42a380f9194603b407980f701be52c40a587490e261cf435c88290216025491684cd0996520c0a286d506160c24015829323162dac1d1872d0aee06f427887a522c2568c46248298c7e052c34e84bf0b1a11cc50386b90a72151c8a780ed01e652c4059844b07fa045c06d839d239a0a441b681d7246e1cec0a28829099d473629c854703a647341409551028a5432142c285062a0dacb7048c5ac162312a25c5772a1606e2969d1c325a548e618096e2897f12fc0fc4a378d7a5494183867e90b756ac29244bf946e052c34e858d0e2652c425f80712b66512c1e0885d01fe588cacb8667229e04cc53f885b064e557c189485ba32e0ae433f837306ca560a25fc58d0d3a52c442d8593029612fc1e0885d2c4648e435e95ab229e5144301844d0a4927b64f682c713e548e634e858d0d7211cc2a3853907821634ae6869d2c4652c4aae8651253e17f4269814d028a586a8e4c6e3247112fe25f869d0d7a199c099858d29621d24aca4ca380f24722368c6d10a0e144465155b3829a026aacbc69d0782588c082885d0b1a52c435e95972b660c9caae9451264658a2ad9c3c10b1a1a7435e95cd020a465c15c923b06e60d94aae86512646560e3728314a5a7133418584ca90b7052c42d92d310ba0f042c6869d29621af4b118473229e151c29c952528a153f622883fb87f619fa969c6b90d3a0f042c695cd08e6281caae8650940f14e42a386e50bfa132a42dca370b1a1a74a25869d0b1a4b4cae1869d097e1af43338133146e02cc2c694b10e9253f423e867310b6113c50354fd8d3a1af433381331d7e1634a5886051b3a5a4c0ff544b80e249d225fc69d0b1a12fc9694ebf8022003c08444bf8d7228dc059874924b23afcb4d869d097d3afe149847c897f1634a5885ff229e514225cc4bf097128de1e1858d22ca1a740a595832b7a51b41e1858d0e26453c51b91c329fa0e74a254a37a3c211cca588593144213bc2924a218a72151c0cc84cd099605340a283092b65281e5038a371442281251bc50514b1288651b82c51441281e75f8a05140e4cd2a7ed4fd2c0b180c35e55bd8b1a52c41e195cd0ca2172c37285fd08e6151c29c84d3029a5812ac1d583020e06643a4858d0d3a52c435e9595860e11f2ac1c58d0d3a041ca58869d0e9218fc321946d0786066438982d30e0a11f4a7dc39d29f5543637184ce960b4194582861120d1523eade8ea9046a3fe2a0fc3610e7515beac190f68a3f32146069209164d142e04c81148297052c0fc4307873a5a4a0a5c69d0b1a4b4ca8685930a3e1cb4a86814b0a16087407680f30166163434e94b10e260c1c33386b9239604cc8a78a7f2912042cad592c32dd22c12183c69d0b1a1af4b6a8645234a0c1c085825704a209640499483062611cca4791e92b290c1e34e86bd01f219148d286410b1a1a74a5882d306a21c149aa8473229e15bc2a7941f28a20c1caa7c1d504b554360a5850b0d3a0264324950ca98f036c08b548986a2099299ad123227210a477551c98b1a16fc9694a7f83a61814aa7867e92f30e74a444873802a036a285c5932392149c0a5887302161a742c6874912f247248a786bd2396199c07980f901ee29fc1b0839d0e7619fc2df93350c0a520c991850b0626531c1a283a727e929fe0a5869d0b1a25e423986bd0cce04cc07c94b105a60ef4b49941e90e747242c9851f02961a744bc86bd022e36242c680b32392472c07680f301f203dc4398361073a1cec06d85bf266a58648fc95ab0652590453f487382961a744bc86bd022e199c09980f92dd621cc76556eb8d3a25e435e858d0cce04cca589692add3419430a9048adcb4584b5356b38e061c24a66554f873a0a0c0fa954ead271c4c1de918b2a8147260a5869d12f21af4b4980952392164cb598448ad27052c4bc869d2a1b1af408b844d2733180ca4d52d3877a1cea4bcc14b01e603e407b80df0b1a1a743a4873d0d724e648eb84730a8e54344bc810b05264b4c2e785c32b9a1b9c991836b06c20c52969c593043619449919629068a4b4c2939482a5a7142ca63838925a525e62c6869d23ae11cc2a3950d2d2618a4b728978ad271a742c680f323ae11cc2a3950d01f2164c10d852712f325e4ad5948eaa1b17fc328860f2b9a189c314836106da54340858295247554362c9852709e2523c82b9017209240e4758842f2a194e660a580f301f2163434e94b101661d2439e863f0c86086c239914f0a8e153cb4993992dcb164cb59d5ab0a414e662c684730a8e453c20a80f701be52c4b5896b3012a48b4b6d9591273215dc1d383890bc206f4013915d02a21f742b7834507995ace08b949b08955ac683490172002412410f932cad2703e4079821b03a650a42f09399088e045c02793d9073a0a04765550d806a08a4906539988964e6408592c32907415c81c901720923c5403687f8a7331c0c94a4b6ba98e2daa86cc3bd0e0a5a4a4bcc97920ce09e480050b5aa7254323d1c7a30375147ead5851e82971a740a58476a12715dca8581ba85f70beca414ecb8e26) (ReplayFast.packedGroup 6 0x48a2ae6c2571b111fbe234803b0fde4c9288bd117083244baae1c2ed222556f67ff90f905e23e9a0f3c04103cd56ce2b484ca995f0e6cb5b4c1f983e19bc6574a45948a11fc5264e158aea3852acbc075043542e685c87192175565600d963aaab70ed4aad51638ad2145c8b1459b8ace166c40c916ea42b579c90a81baab1f466490a8e36a9a34c0c36f94d0ab0701e46e6556d875a0c1a48fc067123d339e0198ce6a14308ac8504d73807a35caaafc5fb19d9547e1c6951eaabb0de4099866706ce0a52aa8c0331ffd50460209410aa1315f4a844785882e1e129b8c15b26e14aee03b92ba8f170f7c3c5554f889a149a16ac3fd05aa00aa769c3871da5434e11b821f21a50b760cd82dcaa9b03dc08a553b87ce112a6fcc5fb1bf139de1d28e76a3bb15d48ee859eaa1b543406d55259526141c612550d80420542a85c45901b553f61c881a4a9b30d8419e54c7a3ca2c1aa44c019001e036a9acc1d526b143065b2920915e13b4eafc81a49d8b3b1486082291da53b1611f8ec4a90715d42bb8573173951563038408a8a715d42bb89faa88b0e9c71b53698f3237ac05c839d052a0dcc72e51599cba37ac1b99158a63b0aa46864a13a3ca284a969c5430a9a11e2956c6b708ed49662c384f2a473039caab522595c648662888caa852f0a5c20151ff8bc209b4aa84a239dba288c77c47718ee2134a70ace150b410dae1b58361061d476e02f885ea39b008400980d6a39311a478950b5824a0542834c21f046a3b2251bc1d3146d405e1ce82912ada0a5270dc3a91079306e2a1854d08e52ee62c394b08d1b0e7ca2a44978d1a291a16ac49705a9278e2ad855713c50b5e16b91c896d70664a224b5d8722476a582d5d3047e090c7034a7faac606ba203c2a7080d292e1c381a4946f075c1484a2388363b92510c429086a44124f6c9ed13d52786333813290e70184783485ba4121e8444591e48f03155c2aa8a4a8dc709e413b8f3e8c3b470c20087610c0e0c4a2eac601255a19fa2a7c5fb0bfe0c3a203c61d24210ffe2fe840687f70fec55b8507190d0fee28684ff15710c2650e8a290586290214bc057052d0c1e2ba8e1a855b171c2ea42858166164c3a941f188c617bc3c0414d873e561c188830f03a6558a0a5c0b30b2645543a940b38d3a02cc23b41458756424a081d3c91ffd02ce2c9814b0612040c059885b0b1a1a74a5880ed01e61c4c04c86490d7a045c3338133089a0fec26184c507fa0e740f482848167163434e8103296203b40798309043a052c05981f1028a042c049814d073a07a4acc828f0d724db41b681d7160a1cecb5986d0829b02cc081830901e603b40a280930216052c0f8858d0d3a52c4239914f0a8e14e40a686bd26da21ca0a6c251245a28dca4141458166052c18481f10b1a1a74a58814d022e033423985470a720ab435e83ff26da0754266814529750ab60f4839d0d7219141488405246e0514266414d8166052c184869d0b1a045c06d814d00a2134437286e3055a00542c6869d29621af4320914f0bc107c62c6869d2962026432484510d7a0ff4a63866702660c1a081c1030a9e07c2462c269051d197e0e9954e820707c4184814b0d3a1634389864929621af4081865f00e2025c2218473229e49d42a3853908b20f04b11932f2ae221ca32fc69d0c921af433381330b1a52c4389865f03d219cc33a825f00f254ec1e082132a99197e2c683fba29e0fec22641038d3a0c2432486bd0cce04cc2c694b1078651b407e810323c20cdc32f8097060e20a4b0e465f8cce04cc389948904c6197c53f4771a3860c4a0dcc5770ee206e21ffc8c504bd07c62c6869d29620c240a580b303e207a41ff9599244a0c1a1ffc58d0d3a52c405680d5029a014426886e307fe49641e0821313c10ffe2c694b10e260f0c5108472855b453c33f4271948e11fc52741f18d3a052c18482ad0b1a52c41ff81f100e20274adf814d00960f0426886e50dc653641e0871304e2556433f95cd0d7907c634e82ad06121634a588a2310ba083c0f8468d8a2227520f8c3c105360874389872105721a3436887030e12556432281f104bd1a367589069202e017c346931d2561288e34e814b055a0ffc2c68a2300f249d2511c69d055a288c51bd5ab0da1231691c826287ff1634a588713078651b408380fd0206478419b8473229e288c51086d102ce1c0c38488c50b960ffc01548c5880a00542f042ad8166052c184869d0c921af44628a37055a025c90c8b5c855b07a4228825f07fa0ab45aed23d230528de34e83090c9216348a796e6940f192422748c58b1a52c41e1946d020e03f408191e1066e23140f4832904b9231619b83c31052231404b91fe918b199c099871329fa5224131865f8cbe0bea184c69d061211da25fcb5d24122baa184c4bf0612153e2c9885a897f0c2425f80ed01e6163434e94b10296153c04a8d590886111c239914f0d7a151c29c830710e50b5616a936890e720a433f802b0dca0514269454f897e03dc3a4830909fa1a7407c8ca301be1cf408b854f0d7a199c6c4813323f215642c6869d29620c1c85a8b6b1ebe0eac5dc454f816612fc08b869d01da1634a58863f0c8611cc8a7854f0e260b4c1de873b0e0a5144a7d887286131a742c684730296151c29c854f229e0c24a588a369053172c2ec867e8e5b))))) (q (q (q (ReplayFast.packedGroup 6 0x2401f94470e2a215430a86371ec2211c25084ab234647c45e8485590ae17bc004803f288e023438a81d31ca2118c5e7891b07ea11343f5804910aa07fc13a92eb0d2639d242bc009288e023438b871503a6215c72a86050cee246472886151a233d8425084ab17a31b9c72d49198e2e1c54b858bd690af215cb828009025a215cafe9447011a2464318844917a2129c2558e6a9233002409688572bfa511c04691df2e2e12ac5e8891d0896112496b971890af0024a23808d123234446ae91df2e2e17cc2558bd1123a4b5c739971910ad4b5e04687170e2a074c6c486051a66178431f8676a3bf02342328bd9095639fc60d93a11cf1357600489191a22511c8ef8d1727aa5c5a688c7152de12466004812d288e14ec2a484d31a22150c2a6847303a6150c38a854d0e2e0234a23860912325af423a921306e20ddcb838d5c9233146448c85e117aa1a642394e53a446306a6aec609288e023438b8d5d1b1219fc13a8e53000e34fa729c7150e264a749a487111bda18ac7294d5d8e2639cc94e907c9a23128401f85e907ee468c4238d16801302346cd800908ca2f7a004cd9b011a3574a1785490a763444265970d011a4b5c25094472e263624699861500125c6ab89d7131ce55c5e0468e7f1b1234f29fbc5e90be639e296bc4a1011a50bcb8b92d727ee215c6c485f31cfd4b5ea0685ff011a0dc41bb844727ce4e4419e4857a88e02349fb8d8919fe018401a885725ad5c5e046970d88c62f7ab85c63f2e1534466888d9aadf700ecb7d4d11811a3574a1787172e2e118c2328d110bfe5c34b8c971d8cee1acc60d57198bfe511c04687170e2a074c73f97190bc218a43128df11cfb4cb473e57199232247422384a51ccd5c3604685ff288e1c5c38a81d327ee362467f80351a0239f4312970b924617829fbc5ff288e1c5c66d8d37006a19dc3598d011a75344623284632e163444b8f8d3319b601849fb8d169a23023488b971d1a215c2e23184652e16014c226970d2e3247a4b8f8d119a2201acb8d571f811a5c72b8cc46508c60234029971901360164b8d971d9b12369ab8dcf071a655c66046942f00a614ecb8c85c925b207fab86c053011a14eca2e815302aa4b64b23570b811a50bca23940b06021814a2e8e7f1a6e5c34226970b019e054ab8cc3690a7602440a680c503615c564238845234647ecb494d5d9aba5c54b8bc08d17bd5c56046846308ca358c6c48d0eae2718540048f06ae23361c1178d8a8fe705fc3f9570f83020222b86cbd10dbe2f02b85c0490602591c0aa57058c125c12a05c05328155c263ca818cae0b023438a942f2bfa1b9aa23c415288e470c6ca96f999c210746c75207a40e33d42148e2ca88f511cb7ac0712dd7150c2a68474a88f012420a808d014137fe3628dfea7ab466c971525da7aa022a046cd952dd6338492e808d0496368a92ec21d0852497431d541989de4d2638a87130c5e1c4231ac053283113e6423863a811b361c10e96eb09f2023442291690c694ae620d92e28c6b4b34678408d89f25bac04692b90c2e087431a85e72d7a341267bccf5086e33da27cd2b9288e4d24214805f09f15bce3fd9332a693511c8b488452572185c046821d0e2a4d24b7a943b2de55bd6716843b0c6d5af638a934890df18dc4379618a88f4ae410e9446a6930c0cb5e52b9811a09546d14e53a65a39d2709c7150e261c4426b9708811b5c146d1837106ee5c340e985ff2692362cb7c96eb0e2e1c541b883772dda178495c8e13006a0234b7a833b0e2a1c4cb85408d843a1c54389808d0e2213bcb878e30811b378c02f8e451ca6023295cd2b906ee0dc419d52b9a572107410e87150e261c4426b84ef2e1237a4b87c18711a95c269ba9228a573087438a87131bbe188cb848e250e22135c27796f5259a4ae46a95349ae0a5be4b758cfb2e1e5bb49a4570f86e20ddcb86c62706754d266788ce90e2a1c4cb848d0726925bd4b85c4ef0e214d26311806d043a1c5438993490e215c261b883772e0f1bcc19d5705add618c4131525d8852018492e57038e2a1b9ab80c02f0062343ab7fc02f010d5bf638b87130d620a6c66e56fb88d20fd2b7cc37706e20ce2684ce29083a3422b7ad6f519ee38c420e8e18adeb5bd467784271c255bd620c843319e1367e6cf84371b355bbe2f38634add75bacb7796f52def5bdc210842d1c255bde716841b1c2d5bd620a80490c161012b79c5e71cb55bc630486e6addf095c6d156eb84ae5bac71a96eb04ae5bbc1248fe51bd95bae12496eb043a5bbc8b496f1041609246c356f1849236540368d86addf211412b821d0c76368ab76c7170e2a074c1f3860b0bc15bae30a86171bc5388e2f485e71c45318623185ef18c21222b74c623043e3d9c8b58d4eadcf01d4126809eadc709e48fb4f2984f23ca2a9ec23704f2353ca9e82ceadc3181c8b14dbf864a36fab6ac743299529363378a4cad730e6c0d556b78c4a18b412f56b3894a17cc3705693882e118c2f7841100020fd2087c047021d590e09b898f2be905660ac916eac8316141da91e0a2670d5c19e512f84f208d4b5c511f8606590a88bc073264516f62de86e0a213445c8979109085644ca88bd117223e105c8a15117883e445ab1dd1692599586e038809caba700bcae94d1b8066346ab0cc05f2ba708a404352298c46) (ReplayFast.packedGroup 6 0xfa4483847501ee229a0acc1590ace167c6b8c9af0a0e23526aac3e90b1a349c4de415982b235526b0c3951abb1e648b095a91bd535561f495cb13861c8e34e89bc82b30f9c0ac89a30e461e648b094492bcd056639183950f3245840ac472391220fa41f592950e46572a6a6c46508c6342a6a4d193175d349e34e84729a3b0f9c1f585691a3a1334691c6d51a3f04b4ab74d1d87ce0facad94d118e26160c8bf4d0bab022eba5e1c4a5094e55ba57cc3e70872109c881420d89560832338c5f1225d0c7e18f93468b773d9c2dd867095eb04e409a8af894fb2f0c57a813714f9341e03a932280b7016c21d808699d301746744ceb80c200cc6914ce9806605ec11c808899670e6ca3f4c9d873646723b3c4650ecd2f3e5e7906520ae10848244be197c23f4c26e905297c3136c26c8fdc97a317c416a4bcf979e41642129046979f10dc20f904a942b15a42d64a0b846e08cc815491d846643d2437c2371b451fa620b87e92c01217e2f582372789215e31184231081215632d967d0ced1e0e02083f685ab09e411991f6811b366c0048855011a110c8e1408d80125bb4505808d0a86152416a878309e22f9a3c1c783183521261ca9187175d1e0e42b885f00125bb4316971085ab1e0c00482d50c160f9c38a81d317a2247450a8693179d1e0e046800910be215c16a927104ea511c3898e670f062f445f78bf11cd2212435a8e6e90af21bc42a80090c16023429d854907b6215a5e8c6831835285671c84d920f9247671e8e8109b239a2437d4290011217e42a8009123a11146d148559b2a1c5c00483e70e2a182c729944700125bb442f885505aa183c0468a150c4a39cc6f68d89045221bc9064a1585aa00240468bd11bda37c46f98a151b1208fc68e8ddb269650346aa81831bd22f7622091c297a30024305808d288e1c5c38a81d304524cb473a86092385215642a8cfa90bf511c42f8bd119d2340c115932c97a30b54046944700c2090c50a8bd9010e00bc5e88d891cf92f66b1d877497a34cb469d4a1585aa02346f88df31b1223f468e485f8c620b540469447142a0184121885f1be23624437942690bf018416a885f00c2511c5e8961890bf18c4004860b288e0234018886f1b12358c42f940b1c112f46a23922e90df00243059447011a00bcb80940b10dd285600496ed0c560234b27944719d2341c115806d10be33ac1818d05211e4e9a16ac0092dda183ca23854d0a860b5450a8bd119f6179467884730c5a33a4115926097a3023400492710cce0dec1b482950012023402b854d0a8611d40388bb18216026a50ac00910aa5bb2505c62b183521be6998d1d23b6348216ac2d500fe0024b768855089e24723dcc05f04521ee242bd40b099d0b565d880092dda0234b27891d0882306c3168243288e2854938866706f60da414a96eb015a215c1f381d3141603dc079942905aa499c4374bb180125bb460d862d123a1104a238e351bda08a49624a158012306c30583e70e2a074c349491da3860022437cda31b0e35342f280310461215e00491c30a3250a2118c2310c2e21ba3f5c22b1f951e0e1208e02890701cc04d400980123652061c22b1b0d00266cd891d0012023438b871503a6306c24185ff0c4a349c2f0801727b2030c1bd8369052a1e0c23189988f075bac9098df1045233fc244c10b2ba9030e38b80c289072474046848308c611942448e731b1234ca244cc1b123a120c2328bd089072474a23808d09062f3c24496eb193a113403896b502161fac699448998362474a2396eb17624e7c7f144839836023424484831b1234cc42b8bb11a15120e2448c1b123a0024a23808d17b239cc69984831a92484c6f68229142a33ea241c5ef00ce120c3c288051006000c23d91a323f61e0cb4980e50b760b043384bd9983612245e8c54d0a8611d45d8c009011a484c5d88bd1048628546744bd18456002250ac07114292ec61158d1c90af15342a18d1e8913306c48e9447011a15342a1848910ae2ec47398ded0bde1fa4b7d4bb1923a511c5d847eb81720dec1b48295176239cc13d8c1c891324745e8803b1836511c04686050d6a2ec473d84891a92484c6f64489923a0024a23808d0a761c4c2a48229044e33ec70383db28164fdc73c84d31ac20fd425587eb1966201c39f8488976318542f48bb097a3019c3fc4bcf8e2e5a7248ec717123a38742ff8bcf2e3a38825e7cc1b2dd6199c48e8e1d0bfe023438b837b0e2a0da40e986250bc2005c0ff8295011a247470e85ff0e2a1c5c31292131bbe349c004822919de285608596b4923b185400494470482090c1158dfb19de377c1ed83271c463894319884523f6209c1928d709233019c99940098012363a424c74110920b3a42bd21308e921563128c1a8fe31adc60d4609ae162fba004c08d10ae5c3430485ff10ae17bc004803f025a511c04681d310aa5c0c25095fd07ee5af43f387f11c0247ec3be891919ea01242238341272235dc4138e5e92330184b874855825a1c5c38a853b0a92134c72d8bd7095624742f0863f17c1182642b8009007e04b4a23808d0a76152442a860909a6246430a891b1cb612ac7b0491ba3e2466c50a49199ca239e423184ab17b1215642b808d10aa246448d8e509233215442b808d1232246e2318bdc9233185400494470e2a344242ac8570bde)) (q (ReplayFast.packedGroup 6 0x2ccaba415982b223da48ec237123923960ac88e49afb16748d0951e9ad70eacac74d27826a062a684c3e90b1a349a4d1c08d2779248e067918891df095c32848d987de3e1245cc69f057921d61aa80a490470d3c4114311872e0c423f6c41d1d651f9e84d82291d851b5e6fe9354899746140d1431185a60d3c18844aba34214a21f5c8b911de058446c41e383c636cc8bf41e383c61f9c25083eb0b6214821f5c4d706d202341bb87e7094200a400b83e71c5212ac6b58155061e39241f584cb082a1b5c3f684fb1d0e187c19286fd1bee21d43fd92288fdb02346eb832706a237dc10f89228fcf078c4d183e71c5202346eb85f306d21c4c1bb85d10bb61f9c16f830f1a12105428c87830e221fb46ff8e869a13261472483e71c52007c00b841b1a124f3c73d47e792b602346eb83e71c5217cc72487130ba2176c1768e0f0996105428c87830e221f9c74391fb104e35f4192922b1bed132e4c28e4907ce38a420b8e6283c70f9c71483eb0996078c7374df387d20fac7418e850aa1377e75e8223204136360ad86f309ed350641891612605338e2ba96d493331d044e148f191e2266467185b29a23095c10048f1a3de15ac2d9873d11e1266e0cb856b1a2125064cd91e51281239e2b5815911cd26663dd83e708922612431c57f09e51e1e1d9920481cb218c3c380e4929f096432849138be25b8a3ddc7bb12261064215904692270f9c3dd9037083e40d23ddc91307ce363410e90491332094412c8df30f76432c6a0894f22120f2c6ef494f93321adc35c894f2642446a6efc9731b1a244c1f390491332096405247bb87ce41244cc84150ba217243259049082e37ec89d89131b1a0f9c4cc825121a201b412b8ddf008217dc12c8df3043a176c359894f25621eec8e0940703ca44fc16f964a9bf741244898d8d07ce2664128841721a2095c6ef821d1bd258ec3d64df3a1ca105c8794de984f2353a6ccc2792dd135066a08d9920c9350682483e71a81363682484150ba217243288d8c9bbf0f9c8558ffe9b270e6498a4d8d87ce26626a0c41b20712be613b8f4293332664885841b2271266621084172231253e89e84172239244e57c83e712263b7477284171dd5244e1f38913084610bc882491387ce442c20e912291e3056447845df877e4592004c159122600242b588f085ab042c9a6400982b20b5448985df1332172401480170bb60f9c68891ef129e14741bb836900121b9c3a888f7035e05541a7830e93330824473856b133236544a791ee9333082468885d70ba20fa41f383eb0b0215440048d83183611d435882b51b0e087cb7e45df9b6a0b541f483eb11ee15ac2ef491382b2244c2b588f692274a444cc815905aa244c4a783e70892338e35b891a933308244c2491b8b0252c2489c20907d20f9c2a180091b1e36d46ca8d831b3611cc02086b70d6a368c437891b1b4d177e2c0855085ab065c47b420987ce0b520acc3e702b2082416ac5df05aa244c6a08d93082e347216acd950836105c16a8da29227244c2ef83e907d626642d385a90aa126666ef82d5179d244e2ef90551bd2106468e906e8bbf177c1f38d8f208a40d46c6841f129e40e2104c3e7041240dc0ac820905aa244c20d90589227056410482d5209610c44db85291062244c4cc42d5a08e418c2ef841d082a17442e486510c964e1410e86b920ba3abc82d825904ae09442f790271ffe4054020806d19c60b52104c159082a17442e48dfb041219426efc42b082e4122104c1591bf637a41f38df30d6e1ae4104842f1a9a105c8268ead209e17bc12c8257204a4adc02082791bbe0b52104c21d1bf60f9c81a903f207a108c30d86591d560944808806d054e08226fdc3e71bf640d4210903a9bf7105c216904a9be736640ac4de987ce411420b90549b3310542e885c90c952be657c83e71b31377ea9092ea9b33366476c841f1db5366621584191dc52be62198af89a933524af34bc385a60e74a5e4907839e07443b64159920e26dc0ac8bc31a3b36646cd894f20c52f0e68e8ddf02b2415c5e189a29a3b26146f4851d1a3937a648389b693630e5c169834f1cb9241e4cc8ddf120e20c4489c79922c237ac2348bae920f05644c285670ba217241f385290b4213f42b885770ae615d448989b11166112c483844893630fa46934913922626c26efc1590bbd262e1f395348bbf0f9c81b4159930a177c0ac494f8b52169c8bf415982b2253c4c58dde916b0fa42c788b49bbf26dc28e89a2931705644a7898b09fa0e542b389af091a2354afa81371bb71e6c40884ae9317146c4db494f82b213f42b389991ac220c42cf8575115122d607b8474915335544e148a7872e0f622efcd4d133105660ac85b307ce112445381590c9222d43ef83950e8e1d342ef460987520f322efc5df0bae17242ed89c30c1223544b983a9069a0f320acc159136d229e0ac83e70892112c2e885c90c9a096404c82571152067c2eb85c90052005c2ed80251a3a054437383130cee0354453898b2d0e253a453cd4d07ce229c6bbc4672079229e1f38f0e82b3229c0ac8831116b35844cc48a787ce112c2b885770aea229c45a89130bbe00a400b83e9004a559423a4913aa4e05bc48948b58ae2229c2ba83e70892112c2e885c9116a241e04c864c916b0fac278870d1169229e2b985770ae2) (q (ReplayFast.packedGroup 6 0x1c5c2a685430e2611cc9c286250bfa1ac4b7c829b19ba361a4c5c7f10ca5261602091a323821e0c36f81e492fb011c8fa49738b861c424b6c3491c0d256e09b81a09237002414a8291015a46da487c2691c220ee41bf8e4f026601dc33380bb0521239600483b904d20b4c1599571033a5574b1f802b2ad259a2398c7310e2123561b98365061922d602b927127ba4eea459c23704ee25f2413c7130ea11fe600480cb2681043e7e78ea902ea3e0a062c009021e00ac062814e8f772a145e283491799172657a8a7c87f70fec2e447858012181467e40bb8012344c05d470180264a62304ccbd0e8632122edc00921b21aaa2e8c5d10bb63cf42318f348bb7119c234910a8ba344ec7a18465223517266448c8d0a062aea2dcc5b91d6608a480c45b9848608ac75344ed868a597a004c00911650fa62ad8e4723c6007a1f3d3951061082607a83bf236100a61c1802880d3457444685a31b1a5b52014c349079900967af82a923b9005e2b594ee8013005c4c2801704121eec29280091771007e1c38608802f08240128017003e35543ab401f804a005c6848752802f26dc4de802509da005c00483e92b9635c4360844720dd005e0128209136e13b403480290e26342400f9033002e33b200fcd091385005e2e885c9003e005c10e864d2b764a149de8d4719bd00a60148025041226dc2768069082a17442ed87110b72135c46a8701004a00241f39085208a415475e861b006a01846a987fd0efa0214043834d12e500a60128209136e13b4034841507ce00a42dc8827208a415475e803500c20024842841507ce11348318d010ff21e1411682391e42118c810900d1a8a41fa413c0690412105401485b911aa00944db870182961d5a2dcc025136e13b41f39023204a3aa4819803500c21d5c22690270d7240b42318784805326dc0048029003e0f9c390946d077a1cec2c48d7102e64f0445a88d5204640947548fcf2052209c38085210fea16e42508a1091ab009446a89730692256a45ac029003e05cc4878fdc89db3b0c4b643eb8a76150c2d84069804a00242768357131601a448d814b136d01a600483e92b960094276835713160f9c22588b505a60d1400485d10052007c2ed8173123634244cc80f9136e14843888e81043650ac822905520c63f7c1a1806911ca15643fc83eb07463b4a4c5c4ed0ba2172473d44ed916a54ec4c5821d0b9200a400f83e709da33b44db851b089a05cc6304ced882a009400483e712da421482290551a3a3af2276d53b131600940048029003e377c19481730642146c2768dd898c333b40348c609bbf377c1278e1c9bbf01a470e8c61843a105400483e704aa31848088ea72026407468ec0351a0131860048c611a3a3ab49968eb69a3b00240198d1b0eea45a496a92b1209d31860049007265a3ff24e1c0250eb125de1d88976935f0d3c8e8499b8766465a4ccc00908ed0566067828e804b22cc012800902b2033c926919e82b308240ac89b692ef0d3c9e049638b0e13ea4b0c3af1c6d243e46a890f02c226ba4a7cddf201925068468233046e087c86241599d060562495c0f9057522b63b4871c804b082401283e9001211cc2c389850a4a1eea3f7c2331dad175e2f787ee804b00241f484730b1e243c004847701be0fa4239858d0ae2009427e8209136e15644e195390b3e0ebc4189161128100961f3844b089248ec00485d70b9219fc9268477004a22b435f873d02b20e6caa1402580120fa423b95cb07ce112c20a8209136e00a400f8017004a03e404c93591ae25ac247fc08d04f23ffa454c37b1cd10826004891a83c741a47ff4009937a22a44db82090ad6524445489b7041215ac4a780090e7a16c2004c8a9136e08244cd800912ee15ac0cb894f22fe02341bd8369137a1a0c0f186b513320a4447f892b12c6538c478d18f23c9078e00488a9136e08242b58197129e45fc47885c90bb60f9c0f18e291c92398c20b8c6112c1266645489b7041215ac1b481b1116a02341bd89bd002e009435a829101ad002645489b70412266c4cc800898c314743734009915200244db494f915216044db47238abe123409c94d083c7078c6f94209937a22a44db82090e9a1c8c473c3b12cf11c8e10485d70b92005c01280db0cfe22cc4de88a9136e1d3447885d10b92045c05286c3088e253a104c9730e46082445489b711e2266468e42098e46082445947eb811a0a3a104c8a9136e39e43f589990412239c94847eb915226dc73c88f10ba2176c28e851b2be21c444cc89bd1316105445483e7208a41548458f970c3e00fc630907f0d6641dc226891f1eba042c9098f210fd6408222dc48d026e116c3e74ed983260d7a761cd091d01386e3a18e1a915322cc45a890f1d0622a42ba868307d2538c1d788950f5206f406f84750b0e35c42ac91dc90470e5c4114e87a17e08ac84f44ab8956547a742c0df2919177e07a85de9d071cfc4544e818e7e1d144bb49c38e7e270a73ec46508c63c6273dc64d1c3939e639e81589ceb0e64a424e6fa06e472482d4e69811a0a42729c74f28fd0e461c8827b03493896046837b06d20a42711c39b07a538761f3844c9c1f03d44474d7d8ab635f2703d44522be387a6ffc3872c8525b63a2896c92470e844914dfdabea04dc3c94dfb8e8a568a45cc3c11171375e8f183cc91ef) (ReplayFast.packedGroup 6 0x1042f58715234647043c181e509420b7c37786011c7247c471649bd8bd633c468293c924e60b7c42391a313fa1e0a432c9bd1b2918e6423863910ca39124dec23b27a2513c2f587150a76152430a93c924e60b7c4238845234647ec3c18d7f094231846b38bb90dde18044de4c619ade300609080471b092f56004837d06e202b40859167038526f66b18d690c2626f25ddcd9f0fe1181e30386011c4111e63f88bbb08f21fc431882cf011a2eec130971117ad2eee3f88d9f06e20b3c04687f10c620974b8883771776445c19c4bbb859e02341b48377061a2f044e187150a76152437486810c0e13325dcc68124da13325afce0305da39aa508ca111b152d3e600866f18d11fc63f88da295eb1c5c413c5f90ced1fc66da82cf06e20da41e987f1104d28461768dac938702344e18dbd1ba60bbc6a849c39c1a0bb41788d56931717e44c5499980ea0944991498b8d7219e24c2c7d50c0e0c343744933a4861bfcb7f48fd80be346a428c62b1b5511e667b843b087a39321fcd6d30fbd0b3e23c83f900964db416748078ace3b4a30bcdbb238a4f5a27cc97b1b56368c9a98d14859f11e41fc861709f20b3a3d8c24d014113e6025854306e238ac04e42cf859e185c23c83f9009613e42a685430e2611cc23a868301be4fbc3068c17291a2d7a30bd6f507f1121611b821f1bd90b3e1fc854d0a8647cc6da885108f20fe44bd804b0a9a150c30b821d049a2f3c04e88fd090a39cc2f882ce890b36d4428847907f225ec30b821d049a2f3c025809d11fa15342a185eb059f11d4901804b0216183420184c512661eb43d891690f96201c30682cf078a494c2c992cd1c7238b46948467090924ce9f681e11a7a0bc468748fd9bda378c2108de68c2f012c05043f988f221446da808d0c2e23f44998fff1b96373c6728dc5048601841fc802d169d24ce4999207046e26144238845238247ec3f2800100664ccc6784985846e18ea499ce511ce633ec71a85f1046a23fe2118cea91fb13e438b86030cf21ad460d461789f2023438b86170c06486c33c86b511fe3ffc6e58ce51b8a34646e8824311f923fe13b8d3319b637946944617811a185c47f89331b9e39cc6f28e38926723fc3068051011a09e46e58dc5048601845a748ff811a339413c8cfe8c2f23fc72a460d811a18344e18dce8c1b09e413b8d3689f302341bd8369051e486c454447990a2368c3068db5011a1c5c23c8fff1c2e17dc11b84f91cae185cb7b9329108e19fc30089851cb5185e0468fff046e385c020837b06d209d414787e50f6247043e58847265210d467a86171bce0a9c16444f99c2e1ad427c8cf5126609d433e4933886a1ad40468fff00821c5c38987e50f5a470442a867722d2211c14d86011b42396c9d38af489f324cc046837b06d237d223cc60d1b6a02341bd83691b1e11e427c86b51bea24ceb7a96eb008a4fba27ccdab12f618442168717046e1d9ca2188472382353c13a867f0c0213e49b592d289f317a44c544799b6a18346c7842d0bd2023438b837b06d211e4147867f0cfa180435a84f9048624cc30893291f96211c68c898b930a34f2499c08d1ba21d9c69d44f99316340a23cc0091b6a21443068d8f085a17a40468715126611e467282371316340c6e18d05130a13e24c5c08d19ca08dc2f487172652211c8e08d4f04ea19fc30089851a0911e63068d8f08f225ee0468d8288f336d44288933085a32a41218035085a17a438b86b51b564ca4423884d234647043bd87831a9e0794045808704ea04e402e867f0c0200240ea854d0a8611e405689851ace35ec02691669267023412f8d87085a17a4046837b06e208ac5ea86b505722eec1538dd11a0601041184617801201141bb854903aa093468380752dce0d0409594ba8c1b363c428808d131617bc4cc860d0c2e24cc4bd8fff11fe0104a98497b9266118c2168c9e926702341bd83690522372c728827908c6304420b8e348c2f0024046837b06d20a4438b87150c1e178430b8dcb1ca209e423189328c2f075430b96f71bce118c4bd499990a2262c046837b06d20a444cc8a110c26185cb7b8af508c6304413c8dd5064e36e257ace5f064e379a4ccc08d06f60da414888511b9626647284a11811a0dec1b482912dee17bc04689bd1ffe118c608827b1a32284410e8243045633946dc807514fb01140504a11811a18dc9f98847007e468c6a883f1060a27f62508680937b17bc0208279238d262e0468e551b9e39cc02085f7046e10b44c589bd26f2211c8d191c10f0607942508d78937b184c30b907d064e37c24c5c0091ce6023438b87150c1a39fc4c5860f0c2e17840ea8df0931702346e785f726f226144234851801236d4046871706f61c541b4898b03aa18a412785e10ca6228c94f85fd0d6e0a444de958310a2363c6d3808d1b0609e45d68c11046a118c2348cf5254234b2428c08d10a2385c6e08e2104f227f49508a1108ce34924fec08d1b8215342a18cef046a53544fe485180121c5438b81d50bc2178c1938a7d1caa396c72f86c51cae02347ff81cb07be196430c883b10a21eb49928de91a5a08d49508cf494fb10bc53e931719fd29f62318ce1142302349508c1d04f2270e13d8d18937b36d44c5824f0ca61adc96949b7846a34024ccc27908c630724c5cdb513161fc412c821d1b2a)))) (q (q (ReplayFast.packedGroup 6 0x359644687d305421c9a4c5c2a9054e3daa242c51d2621034e41480d3127a26543378da6818707540e980c3090a372a461c59f234253f2069c93d01a619bc4ca4407880e255a3f3c8c30fcd250e07a82b681a704cc069918a924f07540e98e868cf3429c13b8f3081a70e5c06989570ba608742e581d303aa47e432681d7127a077480286b305820ae44a544078dbe267a069c40712420e6c1cb80d30cf223ca069c5d903aa00540eb85dd03a6008cb4180a5124e592c4c580d3021640b4802901b20f60adc7ab82ed054a250a33cc39b072e0f1400a802704b248cc4ab893d03aa074c45788d1026a3e047bf8f8d04ee3bf49e3810b1e91101e1cd83970b96075400a80270bba074c490825f24661ba447983c511a2255c2ec85cb03aa074c94081351f023e3c02f86790d66101c7c849278bb202944c585dd03a63c6481690051a7e592c49382ed20f527860eb81d9073228dc4f0837e918708d410f8ece916f230c09e88b691d304d44744d6383aa007401381d92c1a05ca6afc3a101ad355e2ec85cb0742355633b8a369aa707540ec936292230e9c1d489109aa30ea43a08d47a60645cc01448e3826e04e44714ce58af605846724bcf979e351c7da842f1f59351e20e84231f5d2f3e74a8e93082e3a5a1c6c38d2d0926065e789809a8705fc7584d3f84f609dc8024d3d9ff2087c8074d3b8e8a25ba69cc8ad23791e161dc8269057a065c1d0837f05b20b6c3c280c901a200aa69bc69f0e7534d610791d0949b293450c4837857a20dc15b4d33857a588c49640198032003c06a4b2b965606ea696c55f0ee534a60b0850721253496341883c9a4303dc4164d1d877e03d40df4d1b8d0611da68cc3bf19d53456ad3847702b61a0c8ad4d13895e04b4a024d118bf64692687c5070b3d1da61cd856b1d3a1da40d7458f8b1e34268b295d9108534162b98bc09a07008400d814c99fb1c2438185bc99f7141c71f4769ac822f5495245558aea155439f8769260533de3a1802899b71d0c66d478584d21e1267ac26923621e1615b91890f0a0a3a678c269019203fca704cef8b061d2c1db873681cb039434544cb870e132c00f4ceda2ba168a57ac49325291cce2c4873291530ea41c185670e825a12437c08d1152360c57a886e99d71614954800923c133961d38ce1ac2606ea66ec79922c2579c8bd871a99b70ea418344e982c213a2351c6a90d4616f2499c42f1265082e019822300be34d41054c9d85060a241bf4c89a80e1b143d6886d0df931a611492b098c318542f4841b0c65305e01d83f698231084240920f26652fee01a842f00be2eda5eac0ad009a00223c6d16506c206c2327c6250c9d0b460ba8088823f047c168878d02c52f062aa859e8153579c0548dea8f4715fc9ab459d8aee1e8c2ce40098012459a5ddc00919392ee6004955a94ff002453f414d801205325d6c00929f52d7e00491fe960b0024ac34a118012558a4fec0092c39270e00496968d4f002435346ab80121aaa349c0090d2526f600495ec92f700249974931801249aa496c0092aa9073600481cc91670024aac48ad80125142432c009299d21460049540908700248ce4837801233f241ac00929991a56004869482db00240b647f1801246d2309c0092975183600492ba8c0f002491b45e18012488a2dec0090bc100ae004802a89f310bcb0044798bce16f499c440d80a64efa1a0c6132ddd0b3e0248d1084c334e49e641c39086070c3f882cf04c25c440468d9b1b0e360c6c58d430bd6019441a8db11b2a357c4288e1284c30b3c3f881c32e2218c4046834104c22f5a1bec5590aea22b21a0c2cf0fe2070cb888631011a0dec38a836906ee01c412e9323061a2f044e186e90c020a445d692a10c19070e42188b300ea210c4328db5059e1fc423c837106ee0d0431c821d038602346ca8d831b56366c6b785eb00d6497a0e1c3710a8601d4432854d06fa11d4206810b03851036004808d06f60da46da87130e2e2194af786b505221c549118843059e1fc43068c1109f234521a0c009011a1c5c1bd854d0e2a0da42a1871328320d04911862d2bde178cab586b5043a0a4423a89fd0c1a3044498892d182e13e468c8d291a6e34b469f885f0c2a19a442392df0dea103227cc08d09f238047ff8e2d1caa36ec30a91c5106d13e6046836906ee119423386071c12373c1878e7f05da2fea1a0c07503aa0d0410e84f9137a18ec423897b238227f41b4853b26a634848f68d0f008e300469281b1259127f602293f0937b023471e8dd11c1617ac9398847238236ec8f68d3b1aca01145ea44f99b5618ec6ca884523f64b946a143418c620d0402284f89087210c3f848658fe22194903886511671fc431882cf011a09945828bd690cb36d416787f106d20dc41e9925310ca22ca4c2d349067922ce10780a290cb164c14d808d1b2a360c6cd88b3123e34540858d42908736542108d9a8f071234377c55f29a11526025840288f311e4167808d0e2a0da41bb8985059e152231cc5bf067915265dd808d06ee0da41878c651422360a044c03300ba022223ccbbb0fe20b3c23c8e19011a371c0208e03047617ac38a8e31279249cc16f8b5f108e468c3c184a10dde180473391f11c9911e65dd84790fe20b3c4bd8d8f1b1617ac38a85430e26152411d944f10ca26f44218e410c72) (q (ReplayFast.packedGroup 6 0x79a1bdc36d06f5233604693da859f17fc16748c1811a373a102c20526e10a5e8e5829691770e7c53f48b78d262d7a459c1d52d5d22ae1de89c2913f0234aee489b8e8239da3aac2391389197e2fc8df885f7023417d44ef877a26f21bdc37b11650bae16d86d28543124c28c9258853b375c2cf427d86c238ba0a7c93d029e0a741cc8a3703ae074c14782a1019e17642e586771296075413e83b52d360bac35a896a85d740841528f5c8543075c0e98399051e02e451b866705d50a760a7893d03ae074c1508a370526454c1c083a112de255c05c88f30392252c1d2898d032602e40ea81d31bd61e5c3d0888b22de0b8c17687d3053a3fda150c14f127a25bc150836103ae074c14780b90cce22bc0eb81d302b20bae68588f28543199c17584ef1296075c0e98159054113be33382eb113e09f41d082a085d722ac0e981d702b2261c4798381073a255c17583a50ace5a1446642eb83a6075c0ac81c911e6251c5d788890ede2302150c3a511e60e1c0c9866703aa074c5d7884910fe22241a2876f1356579c4ab82e105d61f4c14e82a1213e1ad484c427d8cce04cc8c581d51b0e36d415386b51b29053e0a7896f127a07544cd88b71c4a0e642778986829f24f432f819f04fa00540eb81d30046053c1b095da829f197c13e81d503ae074c15c86a10ace053c3338baf11121dbc6f580b9051e0e744ab91991135053e0eb81d50572067c1e281c9002a009c0e9829322a602e40a789571bd61e84445916f0daa1d54941465f8bb2174c2e581d503ae17740ec88f3032e0e8451b867707720ae40e684ef8d6a36d213ec1d703a6056447981d3070e09f42778d5511be23ec0eb899e89df0e1c46f81d311f2242436c891116b909f646f827d124223e41a688ba84fb0d140e981d702b2237c2e581d5002a007401381d92d06197c04c81c3121e053c6a9926904fa49bc0b984ef245a1342487c34503b20e744874b5d96ba0f324f0c3c106fd263600a801d004e008c76989510ab626324aed6e50fbd23e60e981d702b253044f081d312ba23e46aace1f16bb55cc3ef4159874205624aec1d503a6089c11983471b7236dc159895c93c30ee40ea81d705720adc3418e84933f0ee4b60499d9cca34324c3c5d90b9635524b5d6d11eb20a9c7a649518aca3b4a493d021043e4032492c1d5124e240610f823721bd235e4f080d28db307540eb86d8916f0ecc4f048298a3647ba374c1c912dd1b761c3856503451b661e08b5c818728dc45180c2880f1b7436c85c085fb141471f427d84fa267c479427d9192072600a8027039209f428b815105fa22dc28b84070b9617743738f9285fb172c0e4827d0bba145c3738027002a05446c5882884fb072413e82fd25260bfe2e58015004e17740e981512ac10bf60e488f30b96005401385dd0dd2053c8b18407116e366cab7427d839223cc2e58015004e1774a5f8d9f11a2072413e86f30afe0bf450a81c90afe172c00a80270bba07640e981510dce0c541b0898685fb249447981c9297e0d141c38911079a1f7c3cc82fd11ae359c49b95e685fb23cc0e494bf068a24944808d6305fa0bfc8b1490191e60e1c4d285cb002a009c2ee81510dce24046c58950924b54540e4427d91e60724a5f892507520e9c13e896a930f1cdc3a389b892d7242c4dc89bf0e8e3812492c345070e0f346b387df0daa1e64af3812d22c636346c589251cb2234249bc6d512d524964c3885b126d09f649294bf039223cc2e58015004e17746cf870d068a0f143a889bf0752358c17e82ff04fa458c4ce4925a97e0d1447994ad1b42249417f8da2924b0d14a5f8da106a20724479892522c60bf46d1cd63137d24966d081c911e6005401389249b43072447985cb002a009c2ee8d9f8dd2053c8b18d8c924b05446c589250fba1f7c446879911ae3984a8a890a924b23cc00f8c2f058e2492254c741137d09f62b0838703a6359c1e68ed310921f7c3cc95e7025a12a46c590b904fa24f26cdc73d0e82479c4df499f933e5a1c4ab4829905223ca6cac1d703b236a46d5837e9b071d1ca9b4829927a005401189951052036c060940893570e746c141c991a223cc0e489ab1b360f0c4718015004e26e43a38d951c0a24f41ce814f12ae04d495f83291f05366e471834912ae0e7449e89b91b2b35e46c7c2c3129526ae4dc8d7911a2159c0eb81d31356242c4a594451ad61e944ab87991bd602e416191811279363620388b72add362e0ec81d3262534d61a88d349b0707640e98d23861e348c1864d6387520e1c0ec81d30ace1d046b3954b099522662c291e0839323cc1c385d30392177438889bf07521d0444c89ab0af2358c46889a51152007c4248d670fba17b444687272996196437b86f528b1358e0ea83451ac60cfa6bdc74701b935e62c194f29ae303dc43d4d6f8cce5a9a6a3c51b0b6534fe69f8f1904f609e478442f59a8e0d6c17a4d698ab237ea6b3d6030799238e0cc88e2934b0e1cafc95f691af235cafb89a497833434b1394e296bb1a7c15c496b825a458a4a8ce1f0fbe1e64afb8937074e2d74afb898691bf07540eb83bf12852306460951f11bd25262868bc091d3174c2e581d5002a00740e9809d0c96097a471c7130786462a464c745136522de47188b71191238e47188e912a124ee4a4893b058625aa069c3b101a5) (ReplayFast.packedGroup 6 0x421c0ed90310bfa101420a83251fba2f8411a817d00c24c2404441db8bea00cc67382ed047250d209fc0390c6201fc02c844f027e1314a14900a827f3794829405b99ea40c201cc0590faa421c0fe813f00723aec8e1900b0066501c8e0884703b500e611e805900aa01d401c900b0492028201cc2d120da04fc0fe80590faa421c2f382ed0a26128401c87b3238221ac423805b08f100e602c87d5210e0bb4a0381e100723c7c90d8d8c8a271d8402c42d1a826016211ed01f00b208f42629417048b24d4805423da0da016c02c87d5203e421c0fe85e724c6414a09fc1fd00b21f5484385e7206204fc80581d3282e08ec25084c504a6091c8368ebb203e10f4a1f8845109621348b4881f0ef64abc4cc8f5b1e3e2f5464e8be10a2504fe8188059126a407ca09823d049a3aec019813f20da0c947ee805d02fa4fac3388d8a827f08f4112824d027d08f611e8ebb0df607f45eb423d80b223ec112c935203d07f602c821d03fa40c411d900b047a089475d88fb203d08ee305940a83fb0874122823b045e3aec8058b5f203d04fe37d8eba810723e47ad405b886e418202cd05300b241d4830842100b241d409f900b00ae020c02d8f5b00e20b4422185b72406421c2f390530c2a07f431b45b7843a02820fec13f2016020c168844300b63d6c0388057108a0284041813f201607f482942d180b241d4041906120a641b42128615027e402c7ca82d107b6421c2f38633108a47ec99f8fdd064a48ac80f42d1a0ea41b421290310482061431d8845150a07f61248fe5203d020e8298ebb0106407c02c90751f2a00c421481fc8107016483a824301061dec42681dba8764182041c05920ea3e5483082430876020c0458fdd03020c94818413f80b63d6c02c90751f2a00f449a85eb046e407c09f8ebb03b641f430182d1108e47043f291ed04ea40c492d9061109e420a168c5b720e9076e75d8935203e41d411b803d03b6244c3da91c10ef6211c37d944305a218447ee8e2721051bee21d9060827f41d409f91c1108e16de11b85eb20c24f14829413f846e36ec3f293671e3d016e02c907500b6402c2f5823720a6418447c92b32789027e4898279125d016e02c90751f2a016c000803700623c7c75d809f0c16015c6d7824900ea36244d1905320fa18b484188532386218420a96f280b7182c02b805920ea36bc02d8ebb027e092403a89a320a618b403390832386105499986fb0fee3c7c9938d8910a641f209fc05920ea027e80f92af0f821fec04f405b80b241d47ca8243027e06040ba90311fba0c9480f92af0f821dec02d9060827f090c8e1841524b9027e82988f920c10166829906100b23d6c03385fd1f2a04fc31285b70efe027c80f893511de402a04fc5fd013d1dfe7ca80591eb6019c2db813f0c4a3aec08a8031084607f480f877f0f1240c46ca89ce8f13093ca01477f80b2045475d8f951a0241b22dbcdaf082a11142208ebb20da00c40fe8183203e02143bb8775238247ec208840f0b6e2f8403d8325131a40c4805823327d104fe02c8476813f0944a0040599f2a027c03b807100f23f7475d9053203e24d48058031023605d402c800f045222f48368441282e12843bf903104aa500cb31862505be420c09f878925611dfe42b9060813f027c805877f17ba41b23bfd053013e402c9168ebb1b5e263480f82291f2a060c018805f084e4b1a04fd061126a407c2fe809f20da11049788ebb17fa093c8188d950efe130c200477f9f2a3aec84393fb00c2414a04fcf95126a407c3bf88ff1b363aec128804b013d366e21c8d018306273a47fcf950efe00f420a84451d76414c11a818300c23404338908320fa1acc4e9477f807a17f447f906d1b3610542228ebb20a608d40c180611a0219c4841877f20f9366e47f906d1b363aec12880f92b05366e01e807f046a10e40c181170116486c3bb907d2382244a47fc44125e23aec08b8235243641f482985f104f223fa6cac187030241b49658f94926b24d48294d8d84f241f26c5cf1f243641f2681c42f1a0535562179060926b24d46aa8ebb084641826aac9351aaa410c6c3c41720c135569168d54926b361c75d893520c1361e01981fc9aab41d46aa9075084241826aac5eb043e498a49ac21f1aaa24d483a4d63a11e4f126aac21f26de3d6c0388d551e3e01147f2810b0f5a5044821844524364dfc83e82590be2244c13c9031007a07847ca82ed0faa421a6aac21f265a420c3b39043088a4f2c01c86251226503c83e90870d661a3a69bc23500663d6c05681d500f21fc49cc9043085e341e68090529a0723f467cd21f12d5213e308843b109e017467ac3251fb93186b8a8c6098033e546008846993b060c0be8f9517aa3f725dbc441088e410c75d84630bde00d40308bb698d30c0c9f24163823605dc0b14b5f80924fe218cc325063204aa5aec23719f129fe0cd86132ab927161d38028923b24747ff49c387720d8c16c82db0c2633d24dec3870fba1f7c8ae87990b4605e40d149af811a32724b6c38312d9256e2b0895a881b023420649ab833245da106c03f0419266602f95d2931b02348b64987811a4eda242c569090925ae02f8c688907011c24147a38a2e1e8a4a3c3992c9124f61e08d369233004c681490f876226ba484c447133123ee1268d0691f3108448c41e78bee))) (q (ReplayFast.packedGroup 6 0x16483a90530c2a017480f803920860924126900b2062022c68b93b31801022e7ee806b00b241d401c8f072085021602c9075010a022611b900a810b017480f8075009216da02fc2d929c9017602c907500b708ac829906100b241d401c90430bd2358a02cc059203e091402e805f00b63aec01c90430bfe0124829808520da111c0448f9501160f6c0508651210e01c431292e31eb61454841408b80b63aec042906d27ce016419f408980b63aec042906d27ce0164a06833e810b016c75d805f20a648ec0e9805d00b2407c01c904309fa022c7ca940d285e021484384d709ee17cc252922900e6048424187f50c26468c044408ba0c2016c75d905300ba016480f8039208648ac3fa91a325ce118c232907d2b9a3c7a044cc171e3d02168188059203e016c75d805f20a6188c91d82cf073a017401c90431b6250bc84384a50fe63f74970935b16d5017e02d8ebb00b2022c80f405d8072410c6c3905280b700e48218d5500b2407c114805b206200e48218059203e02140538f9501ce402c12a805d00be09842f7808881cf017c2fb822304c1029e02d903100b2407ca06824481134e8483e405d80b2407c1149083010a016c8188059203e017c02e900b281a3e5467c9330810b016c818906d00b2407c829808500ba402c2ff8255045225ac84186252742194483e8bb720c10216829805925ea407a02dc059203e016c04487c10ff60212044d05300b2407c11692cc810b48ac829405d80b2089202dc0391aaa410a02cc039208601641288ebb1aaa00e4821805904a23aec01a824f2062092c805821d00ba1ddc3bc91a323821f2c6c08bd11a9e501c250907d04ea421c4e6930d2116420c1e580590496402c10e80392086515c78f805b1f2a094475d9061014e0aa4166405d80b63e5401c904300b2094475d8035049e40c4125900b043a0754a0d8ce91eb63f745ea90610ece3c7a02dc039208601641288ebb049e40c4125900b20c210bc3aa405981123aec01c904300b23e5401f9061085e0174818823f027e4184044805d20623aec11f805b022a271a02ec0891d760c947ee805d0072410c217805b00b23e5401f80850eee468c971908701ce3c7c88f900b09f241f49d09083136e414a073c0392086119492183f320161284181868080b7022475d80591f2a06040ba805a8113022478f8daf119a402c83082770072410c0039052811301d40228bb11eb60114830808920a63f740318039208636bc466900b0bee01d402c8f95082e039c83684470141039e5f0878a811300e48218daf119a402c03a80591f2a0c948189053082e011401c90430142111c836823327a101660ea80391b5e36c402c84d701123aec4848075008e41b46e683b917c2048424192e1065600ac306916504de14fc29a854106fe02dc0d480c526e647a2044d0610072410c01a842f01123f7402e80e720165034a179031210e05ec2f980850eee468c1fa846308ca41f46a28f1e81cf08d483080891fba017401c9043085e00d40738f5b027f484c683908281cf00e4821842f006a021c69587770eea09d48d191fb09f241f4986908325ca414a053c039208600d42fb91f704ea13e483e930d210601347ad80ad1a6e036a044d0531b5e01ec206900b064a40c411f81210072410c830842f006a01844998f1f009a021c6c2877680b300e48218059281a402c0538dcd00ea414c75d841d046a0222053d0610072410c02c940d201617dc02083251fba18a40538ebb121223ec836841520a601ac20787f5234658041fb92ab20fa128484388a3060a0d5c6598152814f0164a06900b0072410c830842f00fe08d4044905280b300e4821903100b23aec05380e720c210bc11f81151409039e05380591d7640c4ac1823f20c200e4821842f1bdd029e829903100b23aec11f841501133aec0308039208600d4984808680b3075403a80471b9a0a6c02c91170242120c20a802b01d6414c0538f5b00ce022202cc0751b9a0a6c1dc8daf119a402c023903103aa00e48218fdd27c20cf416c802b014e016420a906120a601ac0448f5b015a3c7c119876681134bfc2074059808e075403a82d9005637346d788cd20162424836803920864e0c07589c320a6106427b8bd318c60774609403981123aec01c907500b24bc480f405980b200e483a80891d76111407391171fba24d4805940d040a40c2073c03920ea022475d808b84ae091201cd05320c2022c80580390ff6213442f403981ce022c80580891d7600e4830844320da1054829861500b235fc47c8fdd1eb6120c085813e81cf022c80580891d7600e4830844320da1054829861500b2039c42291fb1afe23e47ee8f5b126a407c0ea8bd5027f2d7478f40e7843a022c80585eb0072105493990528117016404580e7210d022e01c841520a618540448ebb088641b40458fdd1afe1fec426937c8117182c0448ebb00b201546d78db1024201cc045901f049207fc10094310c0e0be4198837e811700e402c81210116421c2f3841520a6498c10e822f047640c2045c4c90f6d02268298059027e41d4044900b281a40c46d7805503b63f744c3901f045a4b2c8368187084e2f6404541db80b204fc83a92cb20da0224805940d2062061c0ad905309ee2f84415901f049608fc5404089844a016409f9075259641b402a905301ce) (q (ReplayFast.packedGroup 6 0x1846308890d2d9622c21fec14f07fa54623b4c9a111a60f7c1f28561026e376cafb47558a6e4962396c5cb102e139a236c80108d91bee09b8ddb1cb11bbe09b88d28dd31d34b3c46e7867a23d2338c19507ca0f8c29987ab0375184630886708db31e943cc95f68d573454353c0df037a4d743d486f3112a587c349d2f92b95184635186110afa2702308c8d30d461a4c39e8611032a0f941f18567072a1f3c3b987970fba21fc3d295e72bea466438d812d0daa1a9c355816102ee387c4b2916312cd1aaeb1981bb074e25d2353c12d0d4e58cc188895e8d4f0f840bc90488d471d1c4dd46958ad616b2349c61123de15ac47a46718c2216ca326c0991bb9184630888d28c7715ec309c60d10361eac4b046118a36147430889ad0af626840ca83e507c634b2308c51b0c2215ec4d64611902e13f44d6860d87ca0f840b084e6896b162ca4b44b3896614ac25a460b8b1a567a2eed6150e8a1774b0a45e785020bea2eec73f1935176e134836305b20a448c4804f005517662b6813f09a5175e41287ba8ba74574446899c8b970f8c1f287728a5f143498186ef111214bc3ed894883b70dacaf140b785f24e2405b40e781ce076a2ded6ad18e916de11092d082a30134b4581508b1f16142a2c26123c114fe3a2956e8a4b08a411a909c8a2b0e840d845138782465a178c2f109f3489c0f244ef846e079200ac0150b1d132600a8a7e895300545ea4483802a34e223cc0150d450fd600a8cfc87e7005468c43f1802a33aa1e7c0150f090dbe00a8d08867b00543b44303802a239217fc01512350be600a87f8818b005406242d1802a176a004c01500110b3600a8bba855f00545dc4299802a22ea145c015116d09f600a8a1084c300544fe424d802a22aa125c0150d4d091600a86aa847b00543494239802a13ba117c01512f508b600a8930844b005449641ff802a22b20ecc01510c9075e00a885083ab005442141d3802a20d20e4c0150d2905b600a889c829f00540b6413f802a1fc2069c0150c25030e00a860c811700542de402b802a00aa02dc9af03fd008e02b8c68803b199cabd4015803a1cf401181d5002a074c02d8941003a17642e5808b12de034c51b86b90ced022e1b0836911ae25ba02dc05b003a1cf4011896e80b7007400a821d0ba6034c1cc80c3003a0f3c46b4023802a0b1c0a7401d803a239c069401d803a008c4dc805b12de0724013c56b2635008e00a821d0ba6172c0a78925058e0b0432686d91289007600a808b029e0b1c4b740159242089400a8023115e164c11681d703a6056446f8027003902163248e70804f363c4b74023936622bc00a827d124208941168015004615ac98d808b03ae074c0ac819703620eec0ea81d323164aa40e192a10c92097a011c921044a005411685850ad616c43a896c91242089400a822d0ad616142d8875111c60e7c474813f0109007649489390e8a053a00ac921044a008c1178015137222bc0e981d504be02640ec83bd003a0d0c38685251301007600e80272b5605ca00ac9210046075400e802703b2005412c83bd06720cec3868172802b2484112802303ae074c45781590bb2172c00a89b90c92101434e82390cfe1afa11cc1d503a61cf435c814f047209e47ff8ffb1d4a3fdc23185ef17f508e60ea81d3200a406c75a905b207a340c83c422f83ae074c4578159045a174c2e581d50ad6160c98d893b07820ae415b823904be192c2d88829045d08e62c1856b002a009c085883f0b624a4c117c72b1165008e4908225045e50ac1a88022845f2484112822d011608bc485896f122223444df8e61112e1f8c0148956845f0894490822d011625bc488814f07261bcc161822f079a0d146a9894a845f1f7c8b091e5132908b60698d5706a6034c1cc8a3703aa074caf24225924208940698275029e034c1cc873d2cdd0896479822d12de1ba41178225029e0b0c3a986d9129508960e98224845f08b437481d30eb20892116c96f0dd22322112d00d029e09dc13c8d0a840b15a42914201816603720fec36f0a8a1ce20edce7d1e1d053614c81aa827f005401386eb02a9039e7378e7d1aed029e480900c811712a44b740898ad214742d540238b96005400e85dd00461b9c0a682fe810b15ac00a8023035e357c94d408382b6583a02ec4930a2e13d202dcd3b119225a202cc1ed0d3500ee360865b0d8500e6198832b06fd001602c90750072410c002842d20c10016002803900ba0164226400580b241d4002805b203d001602c9075000a18548294005800a021401c904300b241d42f4863727e621148fd906108c63f2c83e8f1f20a623e47ad936b25420a2c80540058072410c01d80411e3e402c1248d8920fa00142319060800b021401c904300b241d42f4803b1e3e010480582491b1241f431b884523f6211c8d1803f1f2a50bc843800507be0fc4a0e86592106414c8309213010502160458ebb00b241d4044808520fa029c80f821d00b241d46d78db100921cb46ce828304820c7c81840a780b208ac83a4085843a016483a80392086090c115823704823aec80f900b2062021478f91a90bae3d6c9099082810b36bc6d892cf055e420c829906100b241d4308803918c2410a02ec05d1d760214045c059048641d2042d0530072410c02e8ebb00b221cc83a405d80ba02145eb405d810a) (ReplayFast.packedGroup 6 0x214642d8c22909f518cb2247f787521fda425d18f2605211e63886df198121162bb8b9a90870f0447b483b8ab2168440cc81923c920d63cc91589017479461246738d421afc33986c08d171b143459327101520ae1a48c70904317b4409c6e110d6204a40fc71523a5206e1d483a717390fce2b583f2880f1d0466840dd81ba101a054c0dd015104c606e8130801b0374006476581ba1d923adc0dd0eb5002e06e800a90170374405481781ba4b7a2e0c0dd0b81204e06e8820901b037441d475f81ba1d7a400c3a7074a2dba3e5c3a10f951ffe1d9839904d24ba49af46738cce04cc2fc8399128e09a44cd86730c52022c38a831e81cf039c737471f8abe1b7c38f47fb826e48523fcc56723311fde1d28c4c81f709a41d083bf03324ff4a9495f303920af4699810101f655c429d82988fe71a0483547f18e7e33423f2cc6f2a3e2ce23ebc56d0a291f5609692468f9b309442d8cb48f9715ac74e81af009a163a3e0c39f1d3a15aca0281470b1f0eec2c780ad25511ef60e985da8f6f0ec41a98e228f6b0e740f482d31a451ece290906e803b15641be801d23b91eae3a591ac8f130d14abb46ef85a60d44ac545cb8ace1e5c43f8391175d15063a68cb28a671e944488e612c660f96379815b12ed03762a086ef01b90f8e3cb882f10fe37acad485a087bf0ef4386852c81bb243406e839501ba0f7c2ad857707c60f940c987890f9a22245d780dd07be156c2bb83e307ca064c29987a1034a1e242e588310b42119c4cb45418a8227023d4c4fd27fd15062a083de8f171bcca7c478993761e241ef873f2bf627023c4c3df0e8a25c2236c46d0f391e16249920a8d4718ec8b24671877a1c1439d43e18e1a24f206ec0dd07c226d2296c58d0d4512d61d080cf03650ff64ae802887c323d41f085410f0a1e24469856d09fa144428389c1130625c44d686710926162448692c1111e12d429683fc8f131e142b6819709fa467c9c688d30a0e27044d68713092616242a880b1027e05c4a4b47858f0a234a338c7450ab20f941f181950aee0e9c3e786710fba05fc5d5454187c215044d6850711a515061f088d30a2215043c2c50d13411dfe44886938e4a1c9c37986830d2515064c1877f0e7e541225ac58b092605240e0852d029e12d20e0c58b092615b40cb81c122ca1e340a7837126550f862a083df0ab21cfc2ba83e507c20f8c6c887bc8ed3051c11643118daa0c42396c19724ae53fc22c813e8df71c3427d454193820f7c37d8541137657ec4b846fb921a1bbeb6488b08dcf0edc3a491aa8d471cdc39d869d0eb115062bb85590a8118ee07780e9005515063a2863a816f03bc1dd856d037e45940b2854105f202dc25640ef81de544231dc3e507c606543de461387360052308c3bb2b5d14061a28e22895b04fc97e436f87360ed41b7443f8e860f321efc9b501bb0f7c06e84a10dde184429185b287bf0f7c47a84ad0c261cb21efc72d0e96067c2b5833d271a04b44e0843f0e5a18ec06e855f0c220f7c1f283e31306243428081950c1910fe37789ac81bb03744b8843f134227043a585692631184e3a589c0887f1bbc4d6872d0d4612b431d8611130610fc486861311a51a8e25686e70e5918ee37785790afa23b419e8904895b1cb40c986ef0c22260c4d688d3095a15e431d890d2c82056c2b386a28ddf1cb437796c311611bbe3b486fb0dde1bec39687690f0a145c465813522aa254a37dc7690df615940c987850a2e0f941f1878912061e2c4d3857d0f9e1e5caf3478b8e5a1d2c8f347898ed21bec2b2878509fa0f7c1f284af10261e844698e590ed11bee3b487850a2e26242b083df09fa0f9437d88c68ed323d4396876929b51e1639685b30ed31d344dd472d81ba25c2351c3e507c21cb2272d1610f32579c49b916e80bb15fc02e40dd81ba265a1eec4dd1cc103764dd83dd01ba52b21eec3dd0ad203748f744ad935a10fe28488d287e70e843cf80c9035e03441f943dd887e1da41ee80dd26c10f761ee843f934218444c1850f11a50f764e080dd07ba240c21f94df11d510fe2be81950c2225fc1ef83e507c20f8c2b283870f9e1dcc45287970ffe21fc3d28a4b1a1a02e406f81110e8201fcad4843e87bb15744e083df07ca0f8c48681950afa1f3c3cb880d10fe12b425786d5025a0f742b58741260650144ac43dd81ba18441ef88f52caa48244ac9039052e24fa06ec3dd13821e1447a89bb0d4603742b286a30f1213f4486819307ca0f844d6857b0b96205c27286f31c951e261ee89c10a2e13f43b48785804e26ea1eec4fd07ba1d043c28517121a234c2c283a907ca0f844d68579077647840ad84e7102e206c3f1802912b250ac47a81930aca172a3c2c6110a460f743bfd515121918363eb84ae87bb1d042be819509fa18441ef83e507c20f8c1ee877f0f0a18343e7880d119612bc096929b285a40d23c2c3dd0f0a15942ae88ea8f0b0f742be819509fa0f941f187cf0f2e1f7440683df07ca23d44d086dd2412007cb2a84ad025a24fc1a289590daa0e74a5a477f87ba13f43bf87698ed223d23bfc3dd0afa06541d483e507c61dfc30687cf0fba00a44ac477f87ba18341ee857d13420f8c1f281950f9e20342b584fd07be344a1eec4fd0a2e234c1ee89ac8c1b15744d043dd8af618341ee94448ef7146c3bcc7510b65)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1cfc655492d864e546a494c3b1103d16762c9951b09e2056c27e859c924b1cfc45942db842e0b6c05d837e8f7b162439584fa879f1e1c10b83ce898f1a8426380ff249d131e1d9826907321a84927899b098e04141bf82db85b608643de492184523f3248dc2fb051d2446386890e921b17e4b2c46618b1256822cbc5970cc1242e99e95ca91fb50a491c48eda426328a37dc62d2a0d133624984cd0df60272266c04b008e133237dc073292d126624c88ec8cc3161c9a6847726ca13ec37d870f0cc123be225844f00a2191c204405f82d2017a472c58708ee11d497c845711c923b638382ea91cb18ac91a48cbacce0a52113c8ed047e089a412d67b00d11fb69448e8f1d52061475847818b864eb23bec19b237d1ccea3482928e4b0064ae34227844e3b22384cfb91dd605d47f746618cc21ac22d1c2950c0a0a3a2c5c4930b15131e2a695ca866b1d1451f406980d20a1639e859323ce17720f3c43d08623b6a0efc745192d01a60348a3e82131124025844e81671624a784069821201a40598db5290d02ce2c987530212164c059875880d3077c52f84fd00d2278cad581e70a32168ca8a80df0e49079e52f810903be56ac27e806913c60e742c9852705a65454a29859f10721f8c0f381e906a20c34263830e83cf5b7c506834d13a9077e08485932b36077c0f3828520de125c3998db3092649643878707066a232c0e987088e672bd40ef428582120a140f3470983ee190ca9141e783be124c2c9875911fa1fb20efc52f20de077c142810883bf14bc83785930eae1c34002852f11ca105403489e30212135c27b904902b6187c8fe88ef0fea47040ef95152db1077e16f8275043a07a480081e703c2077c81c85e3005a1022381c627089d09c61fa8732845b164c721416f8a4e415a084c7810e0608b428c816f021209c44f99505148109c62c98781045a1c0c28c816f0212124c92c87530b0e13c482a8415066e408419492c5104a40ca0b7c519092605bc92c422d947e01a4116951513c627e42bb859f106220e43f189e70cc628ca116c70909fa01a4a8a87030ab2514c48589f904e208b2384d5ab0f011aae27e96db116615dc1d386aa8e071a043be87810b2656ac3a941098d3a572c22c85470b0e453c23b92952b261c0c38483f500ee074c32193510211242ea29855913f629444f48a35149211fc2d08905906220e43f1866292072de45c088c914e923fe5cb8b7f119229ea3c0c781240223fa480c04b26d923fe24987ed0a3223f682a8415252a4964194833720664e3c8104781a4021e023f6ca4520c510d647e843508361fb221ad04b086a3ab247ed035207610a475548fba82e0a4a47cc3612771234e2c388d286eb0dd44f289d1026a28b247ac44f089617f420448f38e2609a44f048efa1260e9c1d58a1e91db3b5c11490c291d7295451988c913a923a614a829300a6181a472ca4520ad238e1d081ae91bf15dcb0848d3a6ca13ea468c1710df7162437d48c780fe0642456c8ad172922ee0b88169005521063ac91e680d301a43ebc59307bd15566358acd119232c20e0d21311ad059e62e86df191501a62aa806902ce156424b8e3b28a650ac2cf88390fc628fc4fc89d5138a28ca034c5550a320704a29942b147e27e44ea8a33074e00a43ee806914c507060e0855582ce065c2c9852f2b36298c2d182b30aa9168e2ac8e3b0a5e514c2cf89f9105e2234531915d11a61bccb1994e302b6168a3c0c6810efb42243b4ca550dbe28ca0b3c1670ed11c96a29859f105e45744fc8f5f1a1a29020b3c4fd02ce037c2c985590a4e124c3eb877d0e4a1bcc4b1477d94c6336c51f416782ce1da61d087690efa01dc0ea477d892649623b4c5930ea641bc297c8d114a9059e06f84fd0a321e043b4872502ce14bc2c58587117628fa0b3c0df09fa14643c087690e4a034406484150b261d4c1d084d70efa06bc0b385370a6a583a392c15b118e237a0b3c8d302ce1c923bec4a904fa41547ef807100f23af48108623245221043fe90330efa0c0447e900c8ed30e843b481aa8a5f275c52b8a35027214ba3b4c5190ed213f4096852f0aab28cc2aa8a548a5f275c52b852f14691da61d081ab0a321e0427e80df0a2a14dc29a87690e4a1bcc27d815b11bf512c4fc4725a8a6167c417872514c60ebc66d89f28ed305043b448d785a60d0a469ca6319b655b450f48d18a1a2752466c3a919ed1c968ae888d037a1c944fd48cb85a61c3c5d64297a7620a5a463c0c9118d232609c852e918f03440a748b784d222da45ed3651177496427d84fd0de6336a45bc3a11e012196064886491672b8c2868cc89163167c41c87e3115f2b8c0148c7a8f0b161c94b45a38d06541a2c5c3a10a6e126c28a81af01a20552116c5a10f0a20ba005c88d1cc245742d18d692d4e1b142f6800a844b29e40148b7c83830e8492890b1045a07020b3c58b077e45948f08167044922b636f8b7c87c316241f048ab8e7e298a452c73f174d228e14782930bf2519a44ec6df15a5070685881c0912b2b64a8f8c7090e7006c007815490d74b0c66545c190562b62098c1310b812196068802a8f1f0e1c1c18b16801b1e3c006486183320d440f482d31d962354a5795b904d605040154857a49a4a42331c3890cc6387a429c6a12d210cb6134871307821a7c8cb832d0c15) (ReplayFast.packedGroup 6 0xedc354462d8c5a55aa03ec11100fa034a40ec5930d9319843a7459d80165b0c005816f0926164c3a785890aae207425586610e5616743648353131b0e64a734989871e2ba2499d05d054e405240ec00b0b2620743a746c98a5220c43cc86c89223479454844ab953a2c3c2558c308d5324441a793c10d5255aa45fc933153d1f5e23f8ca887cb0f9454e459d875616723c8c2a520290f96294882f111a45745868b73095658cc73083e5186105be2c9816e8d4f13f445996db1a2a0ebc3534083911a45742c395092c6639842a380828d932d8c9048aee893f43541528f74829f127c3c8400b8d921d140a795150d92002c3eb88bf159a260465e8b910ab2009462143e782ee0f9a4c0c511193d053ea8a87d70d92002c0a7469b8d36479a430c39d10c1016e302805a92eb156c4de42f586920bd2339c74d0ce523462a388d08bd713fc68244ef8bd613ba2ebc3c50bad25be28187228f6301d43d843e98e860fa2398c62b0e6125a60ef8cd2891301c4244491b84d238422f9c3b91a6908362f9820c912f0d5434047d9a6be09a41d9955d0732246a355c3871acd19361d38b2a86fb0efc69943038e7e0df2118c39d0605089621d8230829f2e442ac86ab1979002e36487450aae002c23f86c90b26053c4b48225171a291c620898d058630541ef8cab0f52226c0128d612b465a9c27e849f165a1b54333896e844b26244b4814f0aae002c36495ab130208943558c5307120b0c4ba8c2f068a0d341a48bf10c9a31ea112c98d2b56155c5d38b750aea0b0c5b2899509fa5b6c3498891112e35843f18af10fb208924cac3890aea0a74723834d061126361d283a716e9262e1d283a9074e2dda4c4c00b08fe32a436489690aae164c5d183df0d56335a4c1c3a5074e2dca4b4c6c912d22606263897b92ce289a1fac3a5075228a20a7c00b08fe2b143648557029e2b841fa897b15c525fe446869287eb161c34e84772b96453c06f8a791ebe13f497c83f50c865814224497b94f21aae1d486aa92eb0e9c2bb8b2b053a056c15088b2917b056c15046ab82c65414355414f8aae002c23f86c90fae2b8c45e814f158922f626389c90586272a0a7c3a90b0e03dc23b8475117a1a0c22c814f23ba025427e844b00a204424b7c493019e15b4a4082928c9b192432648bf874a0ea462248af871200723d4c57711221e944188e6129c658cc686859f0de61a0c0ad80df0f511b26642800b0d9211fc63e4789a3ca2a2a364c5590b2654543eb85dd0d922e24a828c9a8d93540c2c985dd2b22167c4178b8919360a161d78284887f0e546ae8830850b161c8ae888d037a06ec06f815b08ee4d9434195b709f5058ea9c91dd023f037c68d40698e7a424ca9c803782b6037c2cb400b850a002a006d209181d002e3eb811f0f12135ca8a85590016003401b80692d76037c68d8e1a80d30e9c2ac85770b4220e43f18029106245846228c3505a620ecad18bab17ee1b541a2834d26aa2efa01bc55916da2ddc1d485750712168441d883110722d648b087e300d2033cb538029087e199c5b4834d2b322d2a005caa114e60ea42ba8e1b2d761684417883122ba45840dd8063001500362ac800d16ea15dc1d38036801b2a840068a72806f16844178831107245743cc87e303761b24587400d874e15dc54c88bf14ca155c2d096bb105e20c441c915d0f321f8c0dd85a51496007c08d806302c600dc05e800c8f13047c61e46c9870e16940bb8e1e823f156436483a52a2a047c2ba85a1105e0b0c16285d30aea16845b283098f122d5208fc6c9074a047c3eb95150b261d4c5d385770b4220bc41c915d0fc606ec16182c506122eac1a2817f02ee05ec4578c2f17e2450c7e18ef705a64d5404c93068613131c18446c98ab21b223ecc0cf0d191b264b795150fae540c2d0882f0ba6326a08fc5592a2a2af453c84d7074e15dc2d0882f22ba06ec41c87e310624584b5d80e3032a0e2438d8bab053e1f6436482e3023d1e463c88ac48f130e24418883922c21f8cb53871b044a1e241e64971868a1b5a4b7d515171125ae575919916f125a607b8e3a92cf0b0c50d4965a41246645fc495f826e31524acc0ed04f92096089811701e602820a3c39f028e06aa084d2ad0211131e0348825098e526216dc26905b5131e0348959104a131c4aec1331a6255724acc593104a254eb3b874e92970d3cb154947921a1b0a412c82512b201a452f894b2bfe22ac531894712a6125a4a3ca5f00d2252c4ac95ff11562094531855928a6124c1cc859f105e22344a389f9144e0ebca9c80df0762262c46283d4904b256441245bfa2c216fa4acc94b14be01a439e95150e92298c2ac895314be01a424b894b0e7a1d24a8a8a630762514c24983990b3e20bc44689470d0627e41d79539144e0f4c46296d092af298c4a9d50513f1252e03488e700d2455439e88ea928f4774a7183ad13dd251686d821f217524fe0738a4e8373037c0ad81b8918b161c193832509f520d68698ffe8df7416411590148d37161cad0862d2ad61ef22dfd49d1069091e2df86fb0435090e1cc94c4841718841054213848608a486f4211842609a41238211118a1a6c43282dd03a524f639f8ae292771cfc629493983a6389249bcc7b09562d1a49ac73f17e124ce2888c409263196c31286b30d610c563008314925f)) (q (ReplayFast.packedGroup 6 0xec42948823235624f45a38c7b050a466409a892502a61e5c3cd805f22ba1e540de81bb01be056c4698c2f07620e641ea8345032201fc193807c850b0eac2bb91990f2e45740dd815b05424864497847f1af909ce1cd80cf02b25b1cb5c42478e7e00720b1c2b104e50516afd8cbc803b0074527801d1886156400596c3003a2e4400e8acd003a058c2c3814509fa32f42868cb109260a8a0a2c1452492037c0ad8597003a310c00595fb003a058c65e41b98ab62cca0b1c00b003a2b34b618b910ab20eb40b181b922aa15520dcd5050ada070c4c0938d23ba1a0c39641638ab21ea408ed1610f322ccca8f95e722de31ac0968310803b155c00e8275048e0474512849f10fe22248ae87db02c654544fb411d848e00742ab800b023a272c42d91e50b0e57ec4ed888922c228a43ed87a90aea27bc4a4836f14a90476123801d04ea155c005811d2bf606e443f888922ba1f6c0b1951513f5091e1238c51003a091c00591e511121f6c43f915d2d86155c0b18ba2848f002c123859d048e002c00e96c304ea155c5ba84970f51091e005801d023a57ecb61855723ca21fc444915d0fb62e9c0b1c577075606f40dd859f01be091a08ec01d075a01a62ba839323ca19bc43f8303111a13f4349401d895601a46288069001616740058069003a5b0c5ba96c30aae0ebc3d48d61161e14641574069823a007400581632d8601a461596c30aae4b6406796cd2d7214dc089811701be03b4079804704fa0024142924914ee14be5c988c916f50a1627e925880d3335c5d183ab0fae2b842bb80690a1a2d0c2b88cc680d3155c03491e682c7047400e855700160eb4b618c2b0a320eb42ba8557050a167c4188d6102c62bba08ec01d023a002a294c74923cd146696c96cd0a7214a227bc5750e42146208ec4f7023a57ec61744f7823a155c1d682afad860abc27e84f716ca124c3c242af82c62d9208ec557023a5b0c15786e7019e5b34b5c8113022e22cc06f80712492256447f42af855e14ba2b8c2a11ac2056cae842af8b2a11fc1578d610f4a57ec5d38cab11660eac45e81ba8a5f155c1578d611062167c2bb95fb174d0abeafd8b46823b155c1d6811d25b2033cb6685392d72044c08b80470a5203a415745298aea1c8435391dd0d06572a08ec11d2d860a1627e83ad0aea0a145788d610efd0a162ba872108fe0a145968519aa0a1a9a142c5571ac21ea208ec5750aae167c4188d612d86155c2ba859f105e0a14578401d8016007408e44f795261434610411d898e12ac8f2883b111215c42bb87db0a5214bc4fc836f023912ae2638a1a893f479450c4497a2c212468f28bf48597125c4ab852e8373479450e41b5a3ca2d9a08eca1b10b6279a062d1e516c5007600e80c52a2a2e8a01bcc312a3e2c3200ec11d018a007427e8557006e1c348f388e5037213da01bc5570aee1684417915d18a6343401b9632803b04742ab80c5003a002c0da85890596056c0b881692896037c23a84590056025408a42cba3ce1c34330897709ee1ef425585190a6e126c1cd81b1271a21cc17c41b58762164c3a78c53235606d208ec11d0aae15dc2d0882f22ba0eac46f80df0376091e0ad82ca823b155c1d580c500d2418a062c01d00160314123811c818b002c00e82470aae031424883b12a2a2e9c2c48749093d124627e8575075a16844bf882e818b002c00e82470922418c3a480c4893f1c3439b449180160074a8a85750a5220bc44683ad0e4e1a0c2ab8e150de620c48b082470d36127c1d884908d37161c485459dabf6314a123c2470b3a314c3a490628b3b155c2bb85a107cb0a1441742cb89fa569a123c5570aee1684417915d075606ec0ad88df01be04540488099054a091c80a41b5836a0f9200ec01d20c5052e33a94a6823b5b0c5ba40c5ad862e9a00ec00b018a1d242ab9515003a13f445f92250aea0eb470a85a10de620bc08e8b8d0a2229e208ed15d2c66056c27b401d801654541d880c50e92155c08e801d1c46052c5d385932ada0eb48ee86f30d06161c24f951a82970ec471185930756051446f815b0b0e1a6a00ec11d00160314165814b22aa14a441891612a2a1d242ab91e516ca2e9ca8a859d0732164cab683ad23ba1bcc341858729fe546c24f801d0d72232c6e6935a8b3b0e544c4449f864a24ca0a5c11d001603143a4814b0b3a127a34dc92d0f21167629485d3105d0b2e294883122c2002ca8a83b106a60b2c248d1e5231a2d92165c00b06a614a441783b1018a1d24165859d07a50b2e1d89156823b002ca8a80c50e92047462985292a2a45545ba83b11c461a6c417888d22ba0f146868e6129c658cc06f80630c32044c08a80cb019e49fc3d88fff202a087c908411d8a5220c48b087990aae002c1e284d7161e2dd40c992090aee166c5d795e71bd611843b982cb09461b1c08e84910f8d1a6e3db8b750a521d241a988310f3220bc1d883d3161e0d8c1cc920928b62fda2cec36328b6127e49b8ae2818b031483142a38e1a13c2062c0c50b261d3c2c484fd029e1b24395935682df127c15482a71ed1031600585930e9e070c0b782a30cc21cac1cd81970d52415c293856d24a2495c9c681b108de234406242a38f6e002a0b7c00b2d8620742ce816f0926002c2c9874f0e56194c2ab86a909561a6c37d901516a60a8c15295388d53) (q (ReplayFast.packedGroup 6 0x10fc283859f105e20c4419915d22c21e5424b81b502c24ddc0c780df0b39125e2ab8496887f520c21f883122c20844405401dad960072188d6cd0ea61eca00ec5570016007418884bf9922010e1ac8b88803b003400596c30aae520c02185070b3e20cc3ca801d02ba155ca4185070b3e20c48b0849786b25712021d4830aae010c1df843f8aae164c2cf886b0da21464041c0f301050efe41891611015010ea4185932d9a21ac2cf88330f2a007606796b9025a0ec47118345118e045a006c0430016003459396c3168e520c2ab801d1676141c1ac859f10322b9a006c0430016003421f85572a26582c2cf88310f32466407a83bf0332147c13491b118ba4ff41ce9529039110feb61800c857f34742ef854303321ffa006c0430aae002ca4182bf2c16167c4188799087e1aa4006443f8f32155c64883590d9212fa15fc43f19f6125c41887990aae00744d882be892f33ec41887990aae0d6400e89b1092d10fe005801d0f990d661d78d2886232e2c61f80dd19250b9e5878b3b01ba2bc20afd6c3192105760ae8ba68087155c005804305ce0c440af42e78aae1f3467d88310f3212ac4d8851e8087002c02182e706235b0c59342e785ce5b0c64d42e78aea155c21f85a105ce20c41ac83ad0f3245840d18c3d233245bc0968311186510fe2ab96c32c1610fc2cf42e78aea0eec0cc85930b4220f441886830f324664b61875318ba55cc16989af0d7d010e2ab800b0086057e0af8b3d16220374579415f95e20ebc6948b3a8087002ca418043174e002ca4180430aae05766298cd101bb0eac69440438aae010c06e8cfb17350376418879923322e242b88b7c80871a6c2ab83af1a52064c6258c91135219dc6a683e3072a22443d288310a663984a719633037a167c63888950c321a140ae815f01c20aac0be81790f3a1e843e9956f11160b9c06e95a900861d9234dc557075e34a42d088310cef1e6444a8c910ae30d3ca4543e7a3ce0f843ac43e5870e156c2bb83a70d8e167c14e83e72125002e1f2800b19750f962b883e48cc32ccc8cc8c6a87cb002c52740b389161f3a02fc1ef04c9002e00591af00bd01a604c811680bf017c0348a788107024408a406980be020c4e980690d36002a041c0b300d301a402f893c80d301a402f89d315c615dc1f280828a1b2a4c9048a6e898f1d3c8d540838aee155c005859f09fa03e468a40698ae2017c4eb84c7075e01a4549405f81061cf400591ad00bd0b2e39f8cd680bf020c02f88aa854719bc5b140b387c2002a041c0832cee002a041c05f0166020c418916100be131cae2408380be131c041883122c21432041c083105d02cea2985570596167a02fc00b0b260a8c02f873d0cc202cc4b4466180be0a8c2c985dc82b309a40ac405f80be002c1578ba28b470ee40cb83a104d2033c8c485a3103e074c0e49584893f0ea45d340eb81d603c4015405f8ae2002c02f9677093d017e00582a30cc215c43d48577074e20bc8ae81bd01be1d5c41891610b261d648f3805f0a19196e1d08269019e42c40ac91890b46527c33b865b2d211ea62b886610546164c3ac91e7093e20bc64d805f00151e4604682da8f0b21fc8f2477f9ade248a3abc3b9032e0e8413480cf1246207c2d188368e5b4794601405f911a398437994e30d064574b19815b1a1a037c5e083b92cbe085c10796892a2e0d5c1b2827d00be0be40d985370a6a13ea363c3870d8e25d470f879702fe33b2364c79915d655fc4b546c78b4a0e1c4ba81851c3d1aa63cc8b29233246441ce8c5e8cc30a8c2b881df0cc11a6e35785288cc315c45d1800b2cee002c1dc86a90546164c2b885570eae127c41788311072457444687990fc61984169882f0cfa41fc34d834528b619bc616469b90721f8c34d866f17562c1a34dc8390fc620c43cc83952412387c60546618cc21a6c1078bc0893f127c66b46a980160a8c2c9959b0ae221043ab8db305661984134899e8d4f20c43cc90c0801b0034594469b857e2ca44e28b1a8d2703e48ba466186ae40cc2cbc7bb069649f2151c2a30ae2002c1d991ab0b2e002a2cec07f0229165e2c989528b2b45543db827384d209ca2b8c2af0015084613484f704e60ecc71191ab0736248c10886b5133514a607c84768a330e6c657925105f114368f28c2e89ef033c3ec44aba3324824601449f8aee155c2cf85a109ee1f5a24bd19924122d6a1f1c3950aae0f8a15fd1992412301215ec85b18550abe07c92208547002c157873d0e7e0a8c8f38cd685471cf4a4c82a2855f002c15783b301f2217435782bf057a0d941939230855f002c2c982af0e9e526433e907f0cde30aa157c00b003a0a8e1d980f90d42545c03ec113022a011406d401d876609a4a7a400b8016007403e95fb18a1007600e893b00fb156403e4145abf632ea03ec00b00fa0514123d5fb14bd051600e88ab00fb01f465d807d048e051400542a1872619bc90480c10f2e1e74aef87d30f8a51e2142d6c3174501f600e824700fa335c0c8c73d23cd01f6005801d00fa57ecb6188a480fb002c00e824700fa0eac2bb873d0b260ec42948823235624f463d8b470322482449287971afa457423f81bd037624bc06f815b08ee569c4698707047a190c36186030582553c04c893480fb002c00e824700f906465a3828518f501f61d585770e7a) (ReplayFast.packedGroup 6 0x1e6444a8b3a801b002c00681b303a200542ab8cd10ae6141c2cf882f22ba511453180fb00862e9a07dd6cb16ce0b0c5bb40158aae0e8410385730a0e167c417883122ba203c8b09445002a08244fd942b14ae0d7c50782c5145203ec530435f85a60d440f4830d09624d52104c31105b61dfc10442db819e0e84aeb8515035603bc29d81410c0e2daa104cb77058a2d5a00ac2070aae15cc283859f105e4574a22883122c2082416d89fb146a0e0c38e801514c10b6e2d1875701ea2e92104c2070aae15cc283859f105e4574a2288390fc6082451a83f5005108261048029074a5b3417a8c4884135b2c5bf420794b2082416d820718e60c445f482c5189a168c6674311819e0d440f4918311aa09ac13e808f042a52da16dc7f7103603d43ab4209ad96520a103c0290fc21f6c1c183490aae0a744a485111986007465241d183662d1c0d9800d0016074466885570ae6141c2cf88310f3206cc9048c2e80df15cc283859f106245846b488390fc61f6c41783a5079a06040bb806e83a3074466885570ae6141c2cf882f22ba5114103883122c20b4c1048af3162226ac1c4871d0cce3892104c3870aae15cc283859f10621e640d280b9105e4574a22820705a60e7410482db073a09a43f589aa85b7155c2b98507040e314a104d19116ed081e1d282c5168e167c418879905a60e741c385a5053a04b41a2830d03d22fc20e8c2070aae07442b985070b3e20c43cc82db06be20bc8ae944506fa0c44104437d95e646645bf435f946a547c4f443118d4231e4a8f8b4485b730d4a8f8b1083a3155c0e88c4d103646e466742078aae0e940e885730a0e22c2037c6e110ce20343b1875b06be102c103829f00dd0746639838d167906ce0d9800d03a20b6c18885570a0e336c3798a1b05860b1c51385f314190c4600682db0aae141c723883122c247940e882db0aae0d64b658b6485b707440d9800d00160c446258c25058e0b6c37988f119c50c461618c2485b717cc5f341d1801a0b6c0d985570016074452c845f0a0e391c418916119b61bcc1ac83a90aea14cc1be41d18366164c00683c505b6002c0e885070622117e16985570a0e391c418916119b61bdc37a83a90aea0e2426383031ad20a7416286670daa0d149b486d715f907460e885570fc21f6c22f41d18aae125c1a681d11062117e9d18e4685b706cc006800b05b6155c2838cdb0dee1bd41ac845f0a3e150c1bec2d30a0e391c4189161075247743418cdb0de60d641ce8575071235a414e86d5068a0d3428c9355123258e4187828113fe0df44f545438aae391c418916119b61bcc1d485750a670a6c169839d078a0e246b4871d053a1b5433383450a324d541878e2505022dacb6c451f85a6155c7238831075215d428f84c78aae391c41883a90aea0e24263829c8a3f0b4c1629161071235a438e829d0daa199c1a2935526d2276222fc55705b6141c66d86f70dea0d641e285930622117a28cc39d071235a438e829d0daa199c1a294b512320a54474836d26b601ec9e0445f85a6155c72388390fc620c422f8497098f0d141a69161073a09d42ab83891ad21c742df82c90daa19a433687c926aa236c40b445f8aae0b141698e471062458466d86f3073a0ea42ba83891ad21c7414e86d50cce0d149aa9639061e4da4572819907763d2c45783fd930e474216dca590aea155c22f82db092e1f7c3f087db0b4225241fe80cf0b461a3462342db8aae0d3416d449787525b5a22fc557058a0b6a1fecd6116750b6e16d81d1075215d41e288910e4e1a0c5f385930ea6585c36842db9c8e20c40e8d16105a60e745f381e906a20c3c36a8d68802b199c00a41b3801a155c00582db0a0e391c41c87e3119a28cc006855700160b6c2838e4710721f8c466883122c21cb4006800b05b6141c1e28593062206ca0e7c1cf03a23b6447041b38aae141c72388390fc623344188cdb0dee1bd42ba8b1912aa0e1c0d98d610b360c0c334866d10250b6e1d4855714b20b6c22f8c6f07fa35443378cbf2d9a308a00ec56d019e0e8400e445f878a164c3a985c118e20ea42ba8557070658943418de107f90b6e63888a9167504063be8154802b09a41dd83a1032e46241488e2501920b6c1bf82b70202176a006c00d147e003400a8a6282bb23742574015801a05740058a590aae0d641d889f922aa0e6c00a88ea8367203c3cc85070aae123409b895b2a3a117c257415d801a06cc0ae85070aea155c2cf88311ac2279a0d9c15d22aa141c2ba89e71afa28ca0aec00b14b1003600681b3092e3264b61800b0736164c729815c897f141cb3a415d8aae057224bc49700165b2c2ab84be892f06cc0068496808703d402144978b260ec426341bf98b655fc60541b3ad96003400581b3199e3264a4185570a0e167c4188799168a46648aa8c788367002ca41800d0aae06cc1ac8b870aae141c2cf88310f320d64577919922aa2dea0d9cc8f274606ca0dac851167106cea4185570b3e20bc4188799173222348ae96331cc2056c37989770fc9010e1dd9165037e14d407780b702ca0be441f810d008e06b200ed0b10366050c00e813f0c0e52e200ec0f301220442006c01d235e002c006801d036a324464d8557008506d60da80f50bbe347429a938d233e048417c843f80e604520dac3b31c460d1410885572906)))) (q (q (ReplayFast.packedGroup 6 0x1cf42c691ad0e6e31441eb86f307560d142748ce10faa331a097c0e9006e00342c9896900160034666873d0aae2e8c09787a510461e645a1919918ed04be39e8e37075646b462840e9806e03a207dc135131d03a6165800c806f00dca80800c81bb51fc0528365064e0ae205bc0ef016e03a40ea84ad027e0d8c06582f904c2528a062c8110326116a01bc00d001600da021c26f00f900de01b85930bba5b0c45540378fe200dc2c985dd0e7a5a6201bc8a50b26177439e88230b26177439e85570e7e2d1c63d9199026a0ec46b5879b12761e5445584bf29ea0d141b283d4802b15cc687400d80860f1400680c52d92164c00a80370eb246b451e4037802a010c1e2800d018a0f0c2c9852d0aae002cb648a590a0e15cc2cf88390fc620c48b082010e5a00a41d284912bd60cdc0e3401580860034062855700160054b648a590a0e15cc2cf88390fc646cc51383a5058a00a401b40c5802a010c006855701ba15cc283859f105e20c48ae9161288a57142ab85070ae6167c417915d288a2e8c1d085070ae6167c417915d288a065c062832d16e9037600a8043078a0034005859301ba03ec3ac91ad00de309207dc00b001a010c00a80dd184a2e6c037866f074e0f049fa88f70b81037652c80cf199a0ef405fc1d70c161a7435e870b0e0a243414540bd86a2578a037c2c3189500de50688611465005600a8043001a155c005806f017a2cec2b985070b3e20c48b080bf235e00da05fc2c3161502f603783c30f9a33ec41887990aae0af447b84aa80df155c0378b3b0ae6141c2cf882f106245748b0944502bd01be1f2806f0d4e33ea037c3e510b62d8201bd1e516050056005800d008600542ab806f0ae6141c2cf882f106220e48ae87e3288a00dc1ce855722c25a9c3338d690daa0f142c98759235a02f45b98b0d03660b4c0df40bd87120e9416283cd12e22fba01bc5570ae6141c2cf883110721f8c417915d288a1e6410491b3006e0e940148c7680df00340058043199a005600a818b0aae15cc283859f105e4574a2288310f3201bc8d981d080df155c2b985070b3e20e43f1806f161e0e940148b1880df155c2b985070b3e20c48b096a70cd2203c3cc882f032605742d28a4b233202fc05e812f08c21dcc2478c330ae6141c2cf883122c25a9c6b485ed0fb60e241d281cf00dd005634e8a592982062c2ab882b002a51b407b8dc9066e312c1d2816f27ea119c7698b3a802b20ac1c48801079a00543ef40c58ae6141c2cf882f22ba51141d282c50611010e021800d001603ec0e080fb018a010c005800d01ba141c2ab85730b3e20c48b0818b23ca302a06ecb83180e15dc06e91e481f74554062c043001a002c0da80c501f607060e085570ae6141c2cf883122c25b2450941c1ad92296207dc1c101f6010c0da80c5001a164c72184968383155c07d85730a0e167c4189161008606d4062800d14261a74294837c81f7010c0da80c50016324206ec8890fb603ea062c00d0016164c06285912bf60dbc33e92c30a42419cb648a4c818b0034123839b001a070406292310d5e03e442e83270575031637385570ae6141c2cf883122c2031406e84908383002c00688450dce4e8c2ab83bf0b3d06d6021800b036a155c0e085730a0e167c418879922c22594a6341c19642216c60341b58086155c005800d2bf606d428385730b3e20c48b08799168646645a78bae82bf47945734043801a1c4c2c9804302be0acc6d9895d0e260acc134894b099252a43ac415f8086155c005815f038232442b985070b3e20c451f855705b6033c34682070a0e0b9c24685730016164c29087591cda3d14696845d22850b9e0c5800c8383057c021800b1922070400642079702037461b41c18316155c28385730b3e20c4169839d092e06cc59381bfa2c21e64ad241b383d21c4c1ce8b6b04d60ef416981992afa07dc0fa81ff04c251b40e08dc883170ef447b415fa2aa010e00685570016010c0af818b036615cc283859f105e457451f85a30eae196c06f80f526ee240a0d9c00b14b2315c2d1865b1192321a0c5c7130b2a0f3c52c80df0ae6141c2cf882f22ba4ddc8d989f882bf010c00685570016062c0af85730a0e167c41887990816155c28385730b3e20c43cc882f22ba06cc06f80f526ee25aa0d9c79904d209d445c835f037e2c4a0c5c043001a0e64a60895d11e64d7c18e885c82bf530452c40438016062c021815f08be00341de850082bf0b9c64840438316010c1038345131a0032021c00d0016057c021418b801606cc0c58c9108bf117c51f44978aae2e1c06e8c3a88bf141c2c996cd02ce14843f9437d9712037461e418b8016003417382470aae141c2b9859f10661e5406786e7195e5ae409684bf0316056c960852e85cf164c52c80cf195e21ac2908681108e41aa0d9c00d0aae002c0d9815f0ae6141c2cf88310f320b9c1be840b93be4664515437d8aae15cc283859f10621e641be95fb14610df6a8f89e686bf547c59242e783665b0c103415d832612344ad813702b9081e2ab85730a0e167c418879918ba547c593415f82be29620d9c0430366081a104caef23322dea103c5570ae6141c2cf88310f320746578919916f906ce2ab85730a0e167c419879501ba12fc619813505cd010e021884501f7155c2cf960b2bf64e8a021c831002b) (ReplayFast.packedGroup 6 0x167608a84a9022d14ce2bb85330b3d15d65a7907e8aaf03e4a3e44ff8aee155c06088c288a7322c1f78c7c853b15d414e40e58b2a4792031c3a7032a17ac24684ff105e1f3c0128f5f23ba336c849845308aa018c30c80e48b370f743ee429d87520a721d5c3af075630fa059c0b305cd1656337887f07ba0c0a154d6bb0552386a2c8c79707bb457444683dd2c6515ce1de83428ae33fd48a084db22590b9613c90f684cf099c0c982e48ac735042f5454589fe1e0a2a1c85b172114663a990fc831700340c585190a865a542a24555800a3f5427190468a87062c00685930a86566c1598db32402210c3a945439296003228cc519002a00342c985dd108625a228cc5430029062e00685011086117c280800d1086062a183c7891569062e0058307023a062ca928acd10b650ac537418b8016062ca4183070ab2167c41887992856047428c43078a020034421811d001a0a6c0c5800b25860c1a2a2c74515790c1e2ac8a79290606542cf8ae310620ebc8b091dd060e1864549839306061c6c483866b0bda1a2a2a1c73d29ba003225fc00b097d14ceb2888308a5f108c898421384263b42294c2371769017e049805e83df07bcada451f9f2e060475e438b94e20e2c53445198a1a2b32288cfef09c6448a283c23720b111760f7963711a9062e8d7800c82bf09f40d5400da2aa11743a2845d023a003422d815f0b2629e40c5850715c61d4c2ac889b05b650acb53838b159a418c2338a4a8a0f0e9426b92c30ab20094571418b8316140608e8ae0801b002c280800d15b114060058cb489d3005456544c78ba60f8a054c3950aee54e4849859f234202a225fc01515ad12c6b6e868e8957005455c449788b2124607684748347002c00a8ad88153018c05481a2891f06140bf92148907173cb29415f82be5b2408e89d488bb047455e4335802a2af20afc45d066a057cb618abc88bf057c49e445d82be275219ad6cb0669116e08e8a9e88171cb46354335878a0cd400a89d487171d0c00a8a6e85cb159c1c580c10816479443f88890fa61dbc172437b86f60ae2205c66f01821ab48f243fd8e7a0ef4aba896886b70d6cb2643e9877615121f2c1e714450f5e10d807908ed079e1eb81e7038d0f5e215843708723b7a1ead0671d6a060c7c743cf9f163dec0be8e8e87873bb499a84251dc50efe04a809100550ede31c833887370e1c6fe42bb81f2092c15d4391aace21aa1bec8910f4a26721b9c6a112550dbe16382c31779043693f93b502190d7e97b834286b303cc015432d84da199218ec3bd23a24f04316873a84d709aca5c4315871e0e54533430f81a64f0c08b40dd87621d2434f80dd0e6908263a6967a827b082456f813d15c10be61a9930084df099c150413d8e9a208c1d891ab22e21a040a98a6f155e22747c9813d15a50826570820905f209ba184c569099d0be64ea82f184d20ee4a7a426f959a09bc55e42e9a38611a481b42e7872a3372155c5830e8e0ef4725873903b21c1438586910d862434045426f93aa2b7c570820904de2a7c1628a8484df09bc1558a7903a203342c742ab875252840ca856307121d0454f8a6f11360b6c38d871d1bd61b7433380b92b322abc0a2944d05d21f74a7187d322ba0aac68642db8ba61e5a137cd8315c5082656f8ae1041227541378acc857b13b443f426f957a09bc549428ba396475c361426f870a51d413783a90e82479443f888b0fc60f341a2965f14f109be6bc8ae282830e7ca02814105f206c2123c74115c5082654f8abd05862a4a103d58d299508060ff873a83ab159452541d181ee044a0e7c51b0895071e886913908663bb20e0ca69156e04f455141bf8bae2af208dc73306e60c52054c11b015106ce432879e828f42c409f94a5005505161d4944d29c6198c3d2931c823b047400a800d0e8a321208ec00d028a057a07dc0fb233102de2fa82f0802b047400a80b702be051c0068a4e828f4b04077888f02ca0be40a3863a816f00345278015023a02dc006855482df170c0d94015801a32ec006800b02de32d42ac8014836b06d458a8139165d06d609a813718cd06ce34b848282df57ec0af411d801a32ec0b7811d0402057a08ec5590016003408e8cb5002b0054417915d190a51145c8411d8ab200340058cb5002a0474418416f8ab2002c00681b31969057e0068cbb0ab205bc0068cbd036a057c006800b075215d41e281970b261d4c65a850706b2005466d91dd106220e4379868322c21f8c5c888cd071235a4b5383bb18d60a7436a8667073e0b4c1a286bb061e58e41fe93c0836b00340da8cbc8373224c3b5917c836b057c0da800d22aa32120dac00d001632d41ac8b9107763214309855482bf00340dc815f078a0034304800b001a057c5998cb5197a0e2400a88310f324664afb91610a0e0ea41f48cdb23ba0d3437a86f7037e0fa41a28bdf036a1c6c1699579183906fe4a683030e36196441041b59c8e0c0c41887990721057e00681b902bd04be097879682bf05bc006815f036632145998015136220c20d9c01510621e64330416f801a1cfc65e415f8016003465a415d809a5432074c3491a4d00de232845d0c190036074803703be0032097c81522f903163cb80c50f3503a607480372d86297a074c00d006e03a409781df174600340058ccd02c2141c2bb839b076e)) (q (ReplayFast.packedGroup 6 0x2b445d80bd0742033cb48858b2ce2545406a812504be4544ae3814708e213ec3bd86f30551049605483b9074209a40cb881f2d2207b412540d581520e841dc8269032e207cb48831500b2092a054c91b01f202a2062c5830b6608142d840a984ea246cb4880d507320e741468287041e072412f825b2d6e214c05483450172279c07596910d5e335a054cb27024a48f4026805103920da41b3846f041e0b7432580c50ea2121405481670d020a747e440c58b061a9412281ff018a15a4b1a40c58152059c34080c51f463f1474c8f9b1f8e17bc10542dda47a0134028820f0bf61abc09287510b0216c42b480a902ce03147df8fa31f8a3edc3f48f9a839302b4085967e81d70ea43a0880681ab246c056969104d20ee417f83590522016402781c901aa0b7407543598cce19d409980be85ff5a4448d820f04d203e405680192d1a48f4b3f82ff03d60d1e8ec85f904bd0cd6134969f231103160a981670d023eca01bc1371f1204dc2b08503091a15ec0ca80c5006e256a18ac5f923b10c1e38a871701150c0e0058b3e85fb19e413c827b1e490bc62b5940485c30b0c61941e781a6045a0e3c3e503ce28840e3842f22310b2e0058ca68553002c5178a3b14ba27d45298741053f212c730429d992e1d0466b428580162fb2135c3fd0bb908b60058c288423002c5cf41df801631d20e0d38123c20d84aa141bd8e8233220d6cc0b0cde320a0d1c00b189d062e0058cc4828b002c52d41318016334a092c00b147504760058cd481cb002c64a40e18742065c07040bf84d20ee440f81c9017d038667886a1017f09a41dc881f232e08643c881d3052100760928154802b07fc296400b801600544ea800b0039018e314833e8017002c22f402580e605ca005c00b14be57ec012400da4fe51740d6400b80161cf416591e7001a3332005c00b001a1fc4afd85930bba1d1439e800d23ce3242006c0e10596525405f800d01c2018c5708b4318a231dc2ad8d6b0509038e1b194d881c3047405f873d2bfe24f2054c1c10152257a05fc593004a1772054c13502722c7a031c06305961cf49d281df00c71cf42c980632d321772031c6e7004b164c1fe401d802a2b8401295fb003900960d1801d00c60ecc05483590b261d3c65980248153062c00a8aaf00c6005400e8359015208445668ae315260e3c07240a9803a018c1d98359004b00542bb8025159a2b8c134968907c629ba031c18b002a2abc054801d002a2a7c3db8a8500c60b0454940a986b2062c00a85d70aee2a7c5668ae3119e29bc18a83e322ba22341ee8d0d29c63984181853301c6038434386850dea19b40984063801a005400e96cd019e5ae40968aaf0a8a2b4a012c015159a2b8c5378a9309fe143200ec33500c60094116801c80c7009400a806315260b1c3498a8480c70074a6080258a02002c00a8ad9031600545578015004a2a4c1618a9e804b00741de8025019e02fa012c359002a007427b88cf14de2b142b180a8803b06f400a8abd002a2b340c5801500c62ab403180150bae00741ac8383097e0514488802510fd05161c18359002a3becb6787dd1c3e0d1c5414063802a175c00e818b06b2002c0a28aab0712018c01287851511051600a801d001605141358a8f0d260b1c540426b8016005413585a314d909ae1ac85772d9e0f8a0a2c01d00c60d641c180150bae2a4c012878480c70bc400e402587ba13b414e401d83160d640058015028a00945678adb15422afc55882c30ac60a7c54a8ad508fe00745634025802a175c0a283590756062c0128ab509562a8c2b1838f156e018c5458595060d018e2b68015156a42c400e84b51566050c23f826b05c1009600a85d7028a062c1ac800b00c62a645538acb0586158c0128a8d1592141400e8ac080c705141ac818b0016005422d806315560b0c44d829f151e4c0c23f8ad1003a2b0a031c359028a116c00a85d7031615dc16182fd15120aa4031847f1552007455242fd802a175c1ac845b0586009454981450316002c29f801d0da10b866928476837b0054571414586b20eac0c58577001600540a28acf15b62a8455f8a71156224141f182fd22ba0b1456381bd150e037c285414586b215dc00a8145156a2a5c2638a68828b0d640a285590316002c00a8a9b14da13a43c7858c828b15640c58359002a0b8454c8aa7028a29aa170c55903160d642bb801508b60b8453383e307ba0092170c35908b615642bb82a9071e0054170838a89ff164427f4359ad960d62170c3a5002a2b346b082e1284914fe00580150b264b0c29087530d0222748a54359802a29e2175d15d111a047e686811f29c50b8e175824c81530e9c2ad850505fa24140544145804a166c0a242e1870e064c17083590f2e21fcb2b85a485c30b84171853e8b9b1924b3245a1ad0e331a2c6c2a905b6226cad48a4a89ef1a742c681d70ce20cb435e864304990d661d68d6484d709ac1ac429f8ab20e9c2bb819507065aec2d0829f106220e43b691610fc6568c1718e1e8957002c25544e9801613a21c8c8a1072109ce27b8272829f053cad643ab874e0eaa0b7c5cd02dd175e2ac813c84d7031c1354025874a009227cc5f509f1174e1b4886e816f00f405b45c1854e2ea22dfc6e31ffd079e27e81e68aaf155c918459f8b3e09ec794459f95f242da2abc3650aad) (q (ReplayFast.packedGroup 6 0x77c15a87f90f2e4574108811d075e58cc686815b01be0d8c1af8131021a0d4c1a282b50ace45540ef828503260afc1168501054359341ae82a107050afe10c83b904d20e64264881f12720c7a07ac13d0ace22243b7919903bd010e07a852d057e010a22fc3531fd2596c977844709a2117c29f45e584263b1c4a7438f871e1d24098438f8e6a04c21adc73d23ce383c2b38353068a45540ef828504220cd4280835b2b1d062e15a813d071e062c8aa84810d02067c0a981371f2514b61dc80f527160c944a1438f827a455434082b5033e054c1c7852d026a3e4a296c6811f2604dc636438f871e526409e82b5033e04348aa8153072a0d4c1a284750b6607ec27e852d18da04dc6fe82351efd14b636f81350bca3dfa23acbe30dbe2f121c7c2b5071e1cf48aa81df2d0e062a1c7c2b505e71d348aa8c770a5a331a15ac4750bda1d3439e8cef021a0d4c1a29155168609cc74f8125017204b413fc38f18ee32ec5f78c2b0cde479415a8885110e1f443e282f306ba09fa1c7c38f0726300a2f6ccb30bda2d0a0fdc1fb24fe012408b45ed877253dc1ec4475855e04c21b1c21701e20d7a086c557021a029215acc7703ba30aa086c3b924620d8c19d82b5073211d408645eb997619bc5da44758772388c2c0811300fa02c423a42338bda08cc12090bc821b043442e9588821b48c41cc915507720d8c19d82b5041e043439e8e230d6e17aa2f6d0ff046e429a2f5c24b04a7282c9d7900284970a1c129885b04950d7e1dc835e8bcb30840ee8c6c8bbf1ae449f454598ee04d42a2430d86aa0c322edd0271daa408a246c13718fd0fe663e874119550e1612f832704c90dd6310848c865f1a040a983750ed23eaa147c5170f460cbca4b426184d61774b1640cd870a1d041fc83cc818f031c06682611a41046e1ce829302360a3a2ebc351178516f619b92130e7516de07294a1164d16961a68c968a5f10dc2108ef8886f0f0c21c8437083e3b9a21cc43b087214ba21ec713053a070a1e1c3c3266a10f421391248b4714dc9e9410f86ae165c087459b873a5522100c3bd040107ae0a981ea8b2b1c0408745919fb6164475a4593898651522c8c1751f1d163687390f708ca3cc205ec0bd2385061e0c38fd6879f0f3c2c6817503063f5a2c6ceb102f23a6a2bbcb27090a32422b1c5392725156e29c8fe08ab31b64a22453f825a3522059c56703261f7405987de802f04c429f8a5f168652845d18c2b002e51143d2916123ca32ea2a2cc7702722cd229fd6cb14bd081e1d482068a67124c24d81548a5b1cf4b43451f8ace0e32069c0d3121914568e588fa8a1b161437545058a0614120dcc5790372532a285d5e1037514161a4813919c9140611681dd03bd0cf62e1962082ef3fc487a81771f750a8e1518b8e859b2c243378b3084fb352c66f81751ad905ae3a6947e81fb54541da939d02ca05ac43d816502d604f419e82cd01fa5ae443292a104f913fe8168eb503023e3a13ec5210fda0d3c22d40fd82d60b3409e833d01fa09f422dc521072212043f94311877609849ce426b8536116c1a280e50692077c0a284ff04d60c4227fc0e5028a116c098822d0d2613a2276c22d01ca13a616181a286230b4c9aa839d03d20c4436a86cb1a3e0c0a263c5fd0c061b0a25fc6bd248a1b0a255c3632b9107c621781f0891b1b1464486fd000221dc3e185b6890f067cb4044858af605843fd400b80162dc21b7c00b06dd04f6005813c8903002c2de447f80163042238c00b2cb9117e0058c2688b7002cace43e580162e821f1c00b123d0f7600591a68717002c5f94383801632e21acc00b090d0d1e0058c8c866b002c665431580162bb217fc00b17090bbe0058aba85bb002c64042d180163162154c00b15b90a6e0058ade8513002c604428780162eca131c00b164509760058b4084a7002c57d424b80162f6a112c00b17d5082e0058480840b002c61c41eb86ae1eec0a6c5c91f050356007801b029a145204bd0b30c2a424202cc0d5082a0164b488853043a09d414d809703d60964129829323b2180c102841527bd081680190591e2e1d9c81d41eb812e083cb48805910a60cd41cc820b051209540f541ed889e02f422641eb8d5e1d4414e90771d7a418c790902120fe17940178224812f035410781ed03d6025c12d41ed841e0164b488853066a0d8c93480d507420e64134918303da243418a82d105261d4414e8257001604f493c851f206507b61dc820f06c60cec93483a1073209a48c1969104c6097404c81ed24f20b449378751053a40cc8448f9705de28c206ac05910a65a4419a80d51236083c1348105133e0274102825f0512470c073843514850356b48805910a60cd41cc820f03d60a4c8ec85f90d5e1d4414e80d484170d1c1494205ad221894486864a81ab41dc8319055084203520a3c8a9174d035680690771e42185c81040bd8a3a50a2054cebd02ea3e5a02cc91b015a02a40cb83a1017a0d6402c80be817b5a8c1dc80a9074209a40cb881f116e246c0569691041e087406a81470f6e1d4405e826100ee05cc16c824b06fe01643018e631c9238a46fb8417258902f610783b9017a002c05487b7028e033c06a8a59027a05141f98a3f040a28d477d89f0840b25b44fc41478e7a32dc14e41258ea251ec3a740d58772083c05488b71236) (ReplayFast.packedGroup 6 0x18c404b42e78ace0b9a1b7c741197909ce2be8567091e09cc26542c588560332143c36f07160b14143446d8a1e0332200c1cd0596146c28b840088bf01dc27d42c984f217c415282c90f921f1c23d91690b75114651f83491465113e066859706ae028c2ed443f8126023c015443980e64b740b944378fda04f21e1c0770c0d006e009801b0141060e38483c302f2060c75044358c520b2a205c5db01990f0e7dc8f7d02fa3a5a0e3c1c708a2033207dccbb168631dc2b283c301f50fe6663813716850fbe5c38161191d0f4e2d28bee87870d2464b43ad81322fba1c8c3ab2d890e3e233856e86fb039c65d437b88c632ea1b9c13719150d968158363a04a3d3c1f1902686bf2f3c06641a18aca11b40d0435d801e004c6b881728003082c23f8805000224521adc135026e2ffa19bccc90dbe31ea18ad199026a1e4a179ca630e8228fa040c0810199073622781cd019902de36280b685d3163479684631e5d0b2e22682c3886a033215fc3ef0199065626985d91a5d04be09795f482df1d1c2c182ab02de392ca9680b903b21c143488ed30d86022c1a2865e80bb0d443da4029875200a43ee888d069215f44b68e610c9a056c379805d14b1033615f8c15066e2e341798cab032a31f464f83a90586033215fc2f319560cdc5c6819518fa0afc1658c4105d20df2165c2f31956065463e82bf148e0cdc5c682cb29422cb41ad826923220d841ce968906290d6e44887a523750d2e1dc91b085d3327c52382cb29422cb42b382f31956065463e82bf0f3245846b0957303aa0ba4b534337ad96291a18ac7dd0cc631920caca4707620c545c6819505e632ac1658ca90e9a010c62083ad235659e44538b2d182a31941378c9e862b32a4165874d076a03f41048e33114e2cb464f8c150ad23194a3b8ca085e70b2c6c18ca885871d041a291e5058621fcb2f8c4085c30f3c09e42dd93d62824500850514050afe1e2872107f10af61d480cc856b1014b708402855303f4072429f8cea07dc3728978838b59548c9871e834b15ac94d81af2b8e01c40e24037834a1cf424094db155e054c6368b19026e31dc24081a50e321cf42d98c6b006e22b46bd8c1902ce0824b61899101b23bf201bcc6d026e00dc7c788470a3631948e588d8834b31dc24081a529262c642408c77034a1d34636829f155d069651996cb02ce31dc45681a5163228cc24094a118060b842408c77004e31eca508c03074e31ac20582bd01990a8641481c2853f054cb5441a59466059c1d38c6d09022abcafb89a50f2e0d140d282a11af2597c63d41a598da059c1c48481034a51d44568c771af2306463d96cf0f2e57d455741a598ee059c61983a518da120414f82a9034a22b2154c585077622648b28aaf01de05944d2863b03ce024c2cb41a59866064c2af83891b0631ec16d837d113615f4af381a5175e31ac25184611a590a7e0b3829f09010a8661981670586300a14fcd8318310a2663b86df198d09fe2be864c84e705e4326426384c60b7442d8288848b0f04122837a84bb02d425d4219843204f20fdc2590ca507361e18437087214bc772418b8126510207ac0e71a7e3072078cfd302ea3e1a021c3b301e2010c39e80a507b20c9c07a40dd82a612eca39404380861eac06e416b8b8e25ca07ac3652991037606e80f522aa03c40218273039a05aca3a86f3031609741a982f302a652640fd418b808603d42b3827301ba51d40c58ccd19ae2e8c1d7958f15c1062e0c5804281eb05ac06e804328ea03c43798af1168e3984448916126062cdc5a182f9260203d457f4273808605ac06e83b328ea03c4379915525261a0412e835302a609cc374874d03f707ec94142738b422d0a12ed30119ae2e8c14f8cc68433054c3f641cd89064c3a0b5c0431d3e02e4a3d812d0766388c1a287b704e615048aa827e81bb010ca3a915501ba2df2086c307039903d6078832706a6010c8aa83b30dd21d3408681fb252617942d9862b014e1c4422385c72721037607886f30432455402183b301ba0c9c07a8c7b26ba037c15b836502d631da07ac21901ea09d402191550e9635e433e8574843303c406e832700860ecc37991550e7a0f641b282b9056e1a0c06f825d043235e463b425d8afa0ebc93b87288433455463d40f5a2aa03d41348c0281eb03c406e8327043103760219155260231da021c0430552037415f82b522aa03d412e9499060611c42b3822d050a0474108850105360ebc150425da2aa077a07ac38305521cf402180dd01ea0894181811d2a1e0842021c2a901e20ecc021966d04b903d643f888d0e7a037407886f3076603d41b2825d023a3984108425d9a3a0cdc4a140f590fe223415480dd01e21bcc8aa83b307a6010c07a825d1cc20c52154c13101e20ecc711832706e508968f2822c81bb0d2c05280dd069603c4a4c83b323561c3438582bf22aa089414d835b060508961938303044a17949da80a70ca6111c154894508be0e421a5c0f10e560d2c193892a869703c43958556857f0d4c1d983d306ca267a15ac3b3068a0f4c1b2899f22aa077c14d834b050908661d994c881e303c415a418b8e9a45c2086c3b3043103c60c592b5021a0d4c07c8113022a29f4078843f06c508660b5874d0d7e0d942d986c10bf20ae428e82190ca10ad615a819f021a0a6c0219155071e))))) (q (q (q (ReplayFast.packedGroup 6 0x557408b81131d9655f4038811b03ee07d40f4820103fe181c18e847918d21274aa9411b85260e74aae811702260aaca6088a30e66046c3008047092223b408b811300e20ba40504347a3f22fba174d1f907590af690b94ed0595009e666802729263242037c10b1ee1009e56c856b25b23094013882b069a07bc5f3937b00dd009e013856b25b2309466882bd19690afe04c963c804f009c666429b9f123e341378e8e84c31064215912883df15ac0a041dd98ba30340068bcd0b2e0d5c0ee90a682df05bc8958ef30832444a0edceb5207a106482641bd9ffe55440208eda82df05bc883841f1dc105be215855682d3109475741518b1a0e3c17440a786b62c2a029c0a702de0afc1e2856900a616a48f3815101460d442a4827305de0a7412b864102d20c4c688826082a305440ed81bc82a30f141794053814e04f40b7856900a6472c14b87610a92132c1ea4053aa2a0a6c053816f057e0f142b485b30842014c051825106a2054435b84b103de16cc35b82d3270a1de4b14870d23d215ca0a8c0a306a24a1cadf961b0772117415c40538a6e029c2b4816f057e0f142d9829b027a108429a8053079e13d40a8870d0bbe1d42029c0a70ad205bc15f83c5053610840e98052866b036469f8a1a80a716cc09e87ed02a247a402983350d7234fc0738293142d0cd616987790ca612c438685f326aa28f215fc16f014e04f42b4829b057e455419a85a9068e472c3b0942d0a9218741ea834506a211fc2ed905708ce3c521a3d03908da28e219ad1e722aa0afc0b780a70ad20bcc0de42bfa2aa3214053856902de0afc51c42ff97e21d045e6429f86de32120edd06308563af20ded04520c6475c2a4907704de3af20b7c0a70ad205bc0b885a923ce455409e829b0a720bbc13981bd206a40dc20f8eab02d2076c7c2829f06e62c9a14fc36f01ce072490e41bd814e05bc2d4856902e209cc17791e722aa04f414d829f208e106475781691f120bfc1b782bf03790bfe1b985ba853f029c0b785a90ad205c413982ef23ce455409e829b08560dd475681691f0e076c826846306de12342dd41db82de029c2b4817105de16a44ee885682d3029c2b4829b0a6a14dcaca93231212581c1a8825702d213ec68881da84e74114831837520a905be053856902e205bc131d05720720dd48244261ac521b2c328836104a247420b7c0a70ad205c409e846d02de32c20b8d42d0a92045a0b7c0a72a2a15a409e846d172a1d540b481710b661cf48aa829b0aa614d4210847f166e0e9c1c3885b04e63084664816f00ba034c1de95ce84970ea41c3827283a714d429b8262814f0d1c14f82ff02620a6c41191e70d8600ec2ee8261066a1c3c383832703a6022c30280a704950cd629a853709e2149c25e82ee853f0bfc19a91e7104604c414d85350a6e177413083a50ca217fc1e08329064e13cc29384c1053d0f06130882323ce177417f8131053614d429b84f109f6149c2608325053f0a7c493824a874b0bfc19a8261026214f429d85390a6a14dc387862509e213ec35f852709721304190830b113e166a19ac29b066a0e943878629121d0e9616983350ca20e5c1a7854e85ff0bfc1a3c29b22aa0cd600a875285ff0d4413042ef882e0bbc81d837520950bbe214841d2069098641191e704c10a6e177856d0ad645541a2853705350bbe2b5915507be15ac8aa856d04d617740a785270a310b4694a832924b10a6e1ef85dd0ea6161c0a7852721fa098e92084f0802b0054131873d078204c2131c015028a0f9ca60813d235e0c0c131826b072a0844102ce0706690056135829b052a0c0c00a82050016159c0ef83fd071908162b382ff07be081214ad6cb02890816177820505a235ac1a3401582620054276426d89d208b200ac0e503460ff41818567074a0e741de88491da6199c05c8295029609b400a43c1878255d220bd047206e105c82c42b383365a82080c26907720acc08045118c361452123c247157905360a9814c89bb15c428884dd09b23fb22edcc7f178e2c741ca84a28b772c7c15f8b1c8b4b4ab49cb45a19d5a0e7c7554575846e17aa1b6d67907320db4465456fa22a44b420c8ef48a7f3acc29f8eac8aaf3ba41ba8ef28a7f1074757452fa082414420b90728a5b4dd420945158822483c1ac45098a12021a287d20f041514263ae87748a0b2f94580848517d11406754902902fa3f3a268c51b272d132e527866f1435132652789e714aa51dc50d44a388da02046fe44919d960d44aab4393872a0e4c585448fa6ea1042241c623082111fe2368c8a88f71b548b1847488e30db4b3588f888431084832903b058a4162216c04b056910862388421085a40d2238d049082e40e221dc57f0b4613ca219c581092110560b59390810f10540434431882a18ca217c4150c6d082e20a820a86b310541ac43f7882a0fda209c4150825104620a8410881f105420740cd88660332216c431019910ae21780cc885310b406644278a120332212c4290199108e21380cc88431094066441f8846033220ec4210199106e20f80cc883310740664417883603321cfc41901990dd620b80cc84df10ec0664193832609ba000c42100010886110837481ab0e8406a42e383fe0b8a147c57f051d0e2e21693a8861b0e5c18641f1a85a14520afc39f02bd00d601a81f0812f) (ReplayFast.packedGroup 6 0x1d3400542258e96002a10bc5b3001508462d8800a841f16b400542058b56002a0fec5a90015077e2b5800a83b30b1487041d783ae411c1cf903683af106c1629034837f4c7c37f81e0836711d487c41b186d60b2a0d5c00b009a12a40908439252620a42b591e883470c9480d419381ce06d2098cfa902a206d2086c6f1006d00762a884bb0039040600581c30e7a0faa064c597037d0166005856b074206bc005805902020e8413483b90efa06ca02cc00b032604c41ab83f301920404933805906ee0dc44c24101842e0162064c00b074215ac0d7800b00b20324007807b10e614cc28b88628193002c0d9800b0326016409894a10742065c00996470936048c0a18121021a0ee489983270202146c064410d801615fc31784fa820309a41dc881f0202043421e86751c49064e1078058830f47bc00540c9819204f20acd4ab0015053e948800a828b536c005413fa9be002a02cc00b074215ac02c81ae81a301043df40c9830e0eb202cc05900160324068879e819304c41ab800b074215ac0d880c9032e09a41dc881f05720adc004846f067e0ce41bb8101051e4cdc39884bb0b5d04c600583a104d2065ca3d8e9f0766526406480d10e7a24a409f968f0f0e00242378131266e0d0c16c822e827f002c2a083a104d21edc4278e9f01924d7ca3d8197042e0c7c09f8dad0ba611d2098c00b0ad6065c2bf858b0542154208fc6530006192a066c0cd1d62412420c9038823b1e049cd400b801604c2072c075215903563a0838904fd033e6c495450d8500567608229212d002e07291550016033c07281450086068c00a822d07621cf48d58303052a0f940ef81930705033e005829501ca051402181a307ca0054067830303be0e0c133822c819f03940a28043034600543db8285058208b2005c00b03ad00560678d93028a033c0a796cd0029033e067915501c9033e07280cf0e7a239a067c29501ca033c10883030ace04f408e81df23320bac3cb40cf87320ec40a282751c464b6406787b72d9a06ac08b80d5027a14dc99186810902116c1688f1d20be4144221800720810396072800b878a09ac1c48159001604f410283b680170e0c0ac83c5023e04741358389052a002c1e687df22c205140a781d90ada16240cb87130926154422c869d29fe04fc25a822483b30f1413581590712047c08e829500160f343ef8799028a0c0c4248deb0cce02e408b84bf245a039c1c1415982b21cf408f811d251e09b439e811f023a1a7408f811d03b21afa0acc3c5023e047400a811f023a1cf439a81450d3e1b0431386bf0bf253ac29a81fd048a144ca958159096a01e42064245845a0ab41638245041e0a1208fc3c50e420e242ee83a904d60f343ee915d111a047c1db43d5a3f2245c2f343cf87fe0dae025836a8797024c1b543c1ab0611da008c011001e011425643b7852a08421d6ce9b1a8614020c3c07f0a0205ec0c343a58a1e10421c7cf1d20be119482043738b3e174460e436f8006018e0e280630c95071632980032329069e52f81a713f20ebc0a2813d0e9a208c5278565033e28ccac7813514b251c452a87690d02054c0e284991f7e199c23186bf0d863ecc2fe823c834f051452f874d10460e545278565033e1614b2082092a2a02940ad82f91436296409e8345018228cc50684c9026a02240d3842701025c243cd436b80a2045a1b0c293143509ee13d8e8a86b7020475282371d650aa6036848e850f0b641db425d875e12120ebd5fb01c9053e0a781d70dce0abc27641d7abf600520e8d3990595053ead58521029e0ef4afd801509ee075caba83fb019e07c42e883dc829f0f1400a80cf2b56148427b81d703e2053c2e8838280170f8400541c1a546000c9c241498ad2147426284b709861dc2065c2950f8205240e080cf235e032c14382a88197032c2c741c1828a1f2c07e835a82930d8494d879f03a20704090856b027a03f491f825d28be05241ab83698b2e1da4817436183a205121add1af08f90bb66f29100838315ac2c281c084bb3a741b483610b0a15ac3c6929b03320fc412e883e849f1af41be41e1806608d4043400383c2093c00185f90bf60bb487d90f70e3243e2176c1e10006418c322824f03c202941e58c9683c3093c00185ff0bfa17e42fd86470bc60bb41ad905b04a23ffc10e81e10f5a45a4823821d259a40521adc21d06b60dcc0b787ad10b221b4823872106d60984395856f0c3e1be21b5c6590c361a220f0c27903c10bb6176824f0006409a176c645049e17fc2fd836b0bf617fc0018fff05da417a1b5cc7706d6455c3a842e985d240da130c2611de10b961b78ec883c30b940f095c321c50b960208d4f05ca501c1c3c27922910dce7ff81bd02de501c18ed0e321d6106476b40cd8b4203342119034849f087432385fd0006096412785ff1ffe06f42fc835b12261eb48b4831d21924b34881435b86b6443a1b7d0c908324332130c26122210d6e89384191ddd0c76323825900060ba67578419208d0aae31086190c3e433a0fac2a7013d000e2fc86450c8e32ec001846306ea4132001c6470bfa000c12c81e88007191c2fe800304a207a2001c645197617fc2fc85fd000617f42fc80e6800740f48088a5f04b6042c10e90351ff63d4431182a50b32000c04f41e99d56107c81a411b85a653041ce83bd0b06)) (q (ReplayFast.packedGroup 6 0x7f4116868105da08740f682bf010a0d1410a8325024a00ac0cd846f01e204b40a9801d004e36b40b38ce5115903c6078806100663ffc28a8615200500ce01989130f5e0782176c6812c9e484c1ab80c92bd211d487882ed215108ce09e81b100ce0a14a998233006a0bc41d980c920450bc608a811706ae08b41d886bf0d860fec1ec91ab242617340ab82f1073e1722178c6811f663e7411484748467045408b81d9045a1a0435f86c324260db42e683b103c60f648d584750b92055c7df41d986ae032481341819f12060481341b180ce0a1408b8115027a06c4021822d0d0259cc36196652b0611041b683b107b246ac0ab82331de60764770423388ea1c644a741d988c607640da8e90836306c409e82850d023ae40b38ea9069200da0d8c11501be045c14283570c9259cc35e873d04ce1a0c34081b107e63ae4456948d066d019e18682f1050a054c0338117009a04540a2822d061e1af4324835704650c3e14a828502a6077c6d286b708de007467f8e391ce63794460430d827a019c08b830d05e2019c187822d077259cc361811506da02b406d430f80ce13fc2c88357064a19240f68084861b019c13f954d0e021642119c0c92059019e142844708860c3c340830d0122026404a827f06aa44d47bb8067228a11d46d282890a2a1b0c307861f0c46099c116907d21ba0d5c0b589a304650d56340830d08ea090414486c3045a0d5c87b90ef07c63dba187c09902161a04187907108ea090411582890d7a1b0c909822d06ae431a187d149229a44841c58f46861b452489b914d07c63de2178c2850d020a2483d42c9999a331c4b7915518ed068e8268061006204b415a813d0592021c2c884ff0452068a164c2b5027a0184096877523f6164427f83250906406a15ad04d1d6a107c82d425b883a3e22126c29507c1092e64d89611711088646b835683af09b40eb83c502e107ee24990b483e3101c64841dd80ea3d8a0edc4630591071659d8c9104962e6a0c9caf71cb22f22098c625023d0496117825f1b7e099207bc19706ce0de433d82912911018e02691cd02a9002623b80ed0012018c07b82ef026604f40fe80bd06d60ad40a1810b01b6067c1dc82f1004e049400b8385035a077207bc0f702470dac84a40f780c60714092811f0c52194c07680f900120a54239854701ee07f4099873d02460b341be80b90216036c0f8804f1976096c1a28355035a260c4a8412380c60714092811f0c52194c0768009052a11cc2a3813d229e04cc0ed907d021648ec0fd843f0246049c12685230962135c189819302623e847cc82211f89093608f85cf0ca6000c0fe84d30caa09341868750828704cc0a182ee835f41c482d841d2099050e05e8d3f1855049614a81fd024a507c0d74063852a551ca0980090266018c085837c824707ec1b74063a82603b407981170952013401580db0286148c16581c512c5002607680f3026603ec0158009061e0d6c09994130596071408f86290246018ca0688830685018e165811f0b86018a1adc13301e603ec00480ed00560a54239854721490c3e0858293017a0df207dc013061d002607980ed03fa04cc004802b025212e407d8653212a175c0f8c65502de134c14440fb82b60ce427e8133059602f40f884c312f231dc09e829b01f60d6c09a824315f912e6085829327ce02f417744b58aa213ac09484ad9eca18ec012449ba5c2011c1b8c3bb02ca1a8a099c13309361ae417741338cce126c09986b906e20a540fe873d0386504c05e91cb0c06486c480844b05d6130c25b813d0aa2197433f829b0b36279c09a8a328937126c2258a5e89371e0408f82ee89234d0c41382ca886f0a242a28fbe86e3075c8e186032436240421b849106e20f44399867c86e3240424891cb04d60dc2248c6b9092110dea328901086d12460e382632395112e1b5936c84971cf4133824b19a1106e150826b09990dde926837684c709ac0c341d783ae098a1b9c29306e50e7e755901104463fea0ecc20b0c7a4c7a00ac015046a087c76640f5852603d2066c44b0199046e08d839f083607621cfd0e3073e43aa08dd0ed21e60dd4872400b8236002a013c027001507be0f7800a82930524005442d885a002a21dc43b0015123e8ea800a891b134400544338866002a240c5a5001511ee23d800a88ff1f2c00540298052002a184c30900151006200800a88fb492c00542b5856a002a06ec0dd001511b690e800a834b0694005445d90ae002a05ec0bd0015116ea69800a887b1f0400544398d2a002a214cd47001510962b1800a8847168c00544178ab6002a206c50d00150bc6178800a87ff360c00540c5818a002a0f6c1ed00150be617c800a839f073c00542098412002a1fec67300150fee374800a87e7163c00543f1a9d2002a1f5c4e500150f9e6bd800a87cb20a400543e1a2e2002a044c08900150f7ea49800a87bb0fac00543cd9cea002a1e2ca1500150ee6a3d800a876f38cc00543b3a602002a1d6d31b00150e0e74f800a86ef4c440054371a966002a19cd4a100150c0e943800a85d74a6c00542d190e2002a163d36100150b16949800a857316d400542b78dd6002a150c57f00150a562d3800a851f145c00542858a3a002a13fc51b001509b62c0800a84d715a400542678e8e002a122c583001508be2c2800a845b) (q (ReplayFast.packedGroup 6 0xc542518d3f17fd08167cd8fa31f8a3edc7d987e91f7d05be39e826d02de0a2c1358009040905be39e811b042a1a6405182cb0d664a7c15a871902dd085613686c106ee1afc23b8197249a00242fc8547042a0edc291939108be0ff493a4263abf6046e65d83ff053d011e2e3962e804f009c136843b14b2140c0c381df04c6140493d8fcf008e581c0b0802107d22e52013c43b04c6140408d927b1f9e009c28181612d962e52013c02706220084b034311812a3334013821707660c440e2411b8a02109c0eb83550a02152408d435586aa29620d2c1a5008e25f4b0d882c80b30a6402c4355851e106a11fd3a10882111c7628035047e40b2114c3210bcd068e22084470452404423181a3002a50347d043498a46075a19bc6b707c10af614982bc85fb0d2460c42bd85fa0af218ec73d042d07ee0fd9294861f2b945a8885b169103ce079846c85db0bb4186d399050a486a178c0db2912473a176c051022a02b403b84a903de036c2c9897885d302f416542e585ca005ca4d835128450b96a1682ca83a308b436181d1022d09be101801704dd0b5e18582ad0e210b26786902b204e0e2c81142bb874e127a137d429038d02ce23080b284c308b436041f58e822e9a0b4c3af0ed21aac4f34033826600ca03ac07502d101be03782e883db077c116845a83d31254366830880eb01d420f826f209507761ca8dfc82d3411c0b4905881af238c06b82ea8383009c52c4067884a019a0d3c3bb06e2478202ac05100aa0baa0cacfd31fb210747ea4045808a298a040c08105de4d1429f4081832a069c04089d4834f0654506419f83023aba0cbc26d08e506561779345001250b408b41778012148a07dca0d01430d3451f4045834e279a004c009050a0114142800901463abc05082850012028c03740b18bfe03d2022c04513a902861428009027a011414280090146337c00484b7098a0f8414a82850e7a070c07d80a1050a0f840048a4f014604cc15a80b108ce3a2207dc26b032e4bf4471855100a25822050c051014102c6142800901463aba050c4b704d64e1c2a840759d661074756404581022832004c285008a194c00482ee808b002414283e10266011408b8049904a012407a40458012011403a8067059501d614283e1049a01140e08472808b0f84116800900ea0a14099813d014202c40f6966506ae165c085804503ba3ffc87190f721863db46cc90ea81630a3c142826b075a028420a83e1038202c42a3800900ea04cc16b8177001e03ec022804f032a0ad41308fff0bf64a7c13c862905760b940f185c082ef50ac1f081c1016204cc06d81771ffe508495683c102160ad40de826105ca078c0fa4177816250ac06d827507c207042ff86510c524ab4085826105ca1ee475740a180120a14177400980ea0a141f08133020204f4126828f04d6128426184b7098a470c1b58fff212a101441280f70aa202c40cf8009045a0eb41ab859702d643e47d3891d2b7a0014362803d09f1002614283e102660dac41284c3098a470c080826b049a12dc20280f70aa202c40cf909500ea04f4004811508ee4d1417683570b2e0d8c0bb400987c20a140044075850a0f840998101049a09ac16481e9098612dc26291c306d6101407b85510162067c0508075001311bc00440a1845a02820cfd42b12f2036a050c13d06ae165c0cf4075827a0a141f081e9022a4d141b580a100ea10142e3828f08ee4cdc84a82ed07a61d44397822106c90bb62e285c3044a010c35841e985920a141f081e902160bbc956865283d30a14037c06f03d10b26142882506d6045c02483e1026603d215ec151183908ce33a8946842b197433f41ed86ae165c18e41e1a2d613ba0d4cbcb02c22d320cfd1c306d64254815841d214608dc7d293e321e1062e050946f008a03d2092c2672b61030e2a482ee80df10ac1ba8eac80cf042c23640338d66117200ec1df0421005e0068443088e026413f8285027a005c361873d04ce08b434083570192007401b90e921f24404878838b07c601bc799401d803a25bc6458cc9115225b459b80cb172900760138b3b19a222a46484017850a13f413f800d013204f400b82890d02110c0338cbb003a0ce40a985450065007665d83b105121a0463b8c1f027200748d58153006710dc2318fb2803b1cf4164401786ae032400b8cc70196121c5a14017998e325c63b81391746339401384871671003600e813d00ce09fc1428117022a005c019812502a6013406181df004e0ce4006828502a6032ca2f82890bd60a8c0b082351fcd04960198017003a04f4033827f050a06c45f7813d046a1a0409282892c9e4022019c01d027a019c13f82850316005c08a8117003a04f4033827f050a054c02680c3004e0ce4065945f05120a8c0b08ea2802f045c00e801700ce0074019813d04fe0a140c5c1b10a8a3a3a019c01d027a019c1428033031603c40cf844129da0ce4092419f83da00ca092c5450d0210dc14480351f6503c60a98339057900ce078821d022e00740198017850a054c19c827f004e067c0d4813d00ce005ca6281ac8067007409e8067050a04941428681201200cc0308fb68363067c01383b90672005c0d6412598ee151409c8339183d03c600e828505110076033827f050a13f40d88117022a04f4056823308820dac36186bd052a) (ReplayFast.packedGroup 6 0x52404b8f2302af08ac2174149846e217c2e48efe827736ec04b8430825f0d5c1d883d9073219f2054c0d3042e110c14284470122026427e809f0d86005c0f7801302a204f403f80a9025e04ec0a484670e32444c1ed82930aea3ffa0a4c1490602055c7d84149a15e0a4c11b8277176904ee1c58469027616fc14985291ffd04ee18081571f7904be097813b1e7e54f438c8fff07b63d0209dc2df06f63cec09d8f2b0602055c781413b8bd2217c11b93aa825f3cdc38c8f3907b60a4c2ba8f2681df0e6c1f740d380ce085c2238443013e03f482c80cfa076119478b40a987922d0c6fe8cc6813f085c8318067013e110c22390771e420e2c822409f87c21524139409d81523f7a044c4c32761019631180650749014eb5f937680271cf41f0808900a60d241ff83450e7a029412381f1013a0bfc064834d1916326c04f863f01a62e248d781b501de086c0098095291e079c067811681a7029412e8145164d027e0528c8b07fe326c169809d0d865b2c5c4825d0b6e2c9c2ea9436813b026432482cb013219240e680bd057d02261a28053027a1cf4052829d198e091400e8b43199a5b245d1855902c215ec2bb839507461e2c09740538e7a014c0c88345014a0a72029c3450e7a0294a8a82a1003a0644123831d04fe13f4044805305fe0d3464d8b2719162e242298561026e39643cb879b22ba204468684af0966037c29886d50e3212640d080b90182303423b82330479014e04483450e7a0294150801d0322091c18e827f09fa014c5938c8b08a6158409b8e590f36204425784b30a621b540b3871905a606849aa80c11819014e1a2873d014a0644123831d04fe0bf4029845a8127148c069807180e20bbc0bb8523027a13145a1809318ee04d47c6825b1f0d024e1a8814880e3297c17781770796148c09e8339285607049b681af035a0a8c4b68b4e8023027c52c813d012604ec04f8427013a0044291842104ae120403895c7030e49343598372802309ac0088133029d004604e80930276027c00882ef0e4a07d2008c09d0126027c0a280112c36081204ec093245a027c025961b03f210140b5800509c602740398194812701bc03a91d704d6053c03a85fd25da470c04f813301260d820dbd1c304be099436084c70bc20c9c1f6409f813e00f403a409f836e027c0e78419206d073e01e8eaf036f027c01e841f06ea3aaa04fc34903ae002400183cb0809024e15a85bf083e09e413d403d841248b41a481d700120824049936d069209ac0eb824d0012023c104816d096e1b0c39e81c30aa206dc30a809f098a130c049821d080a470c0e485e301563e24a97803d23ee35cc1c341b7a0b2027e0eb8209083a073c04f81b7061a044a0dbc34903ae002412480ab0986131410e84a10d861af4133868302264bb40b58005036e02dc7c6409f883a0d240eb8209098a002410e8901238602ac80c8f55035e3e34152803d013d08261a48209066e0bba104c1cf08ed081695682ee839f0d240eb800902160f840e782ef0d7207d612b80f4839f0d241f0810103ae09346ac826b096e15440e4c133245a11bc35e41b7a1021adc839414783ea0aec53c813f036e051c5be805d0a862d920dbcb5500120d344d28b94827f0c740db813f15e106de1f88b8914f20ffc15d81b7134a2e541358ba7003e1f7c21182e6836f0fc45c48a7903ae0d345aa8099140d038670f83a7036d018e0e4826d249a083c942821d291e072423b83c1249a306c157845d045a1ae4004806301ae08c419a40d7843a032419740638012041408380ff055e04f407082990192035c02a844f057a073c031859481af495406b92cb05790726a479285043a1adc9098204836b08bc0d3418d998e2d0c6ff8c9682af0fe4570413b82ee075c05140ad99162c9c4ad87971922457412540a78ea20a74109408585121f9a03cc15308ea17247c9405180f2053c0ef81c904d602b493283970732055c06c948901b6004c028804f010a04ec0b94085829e09ac34080a71d1e3e047bf8f9306be088c144808508e9029e0a7826b03be04f405381b50cde16440c6924c827710a40374079829e077c0e480ad00f20ec4b3c80d901b6010c02884350276086a0e8c26d092106364ee82ca82370c948fc40fd9976022608d873d031a022452783e103a1022600d864917be006c08d82150e7a0ed445380fd045e02240a9813d036a0634747801b0e7a0854117808902360ed44538681031a0294b5583250c92082476387e703c6190c31f83b70a6e085c194831b0da6022c32b8a4f0416003440289dd0a4a1b14155899319621b6c40b42158e7a051408d801b07e209fc39e83e104c605bc09e418d831a1cf4102c42508d9063600d826302361cf452783f107c2042c04a827f070604f40b7822f06e25aaa0b7cb33196232f45c8825d1969006e08d801b07660d4c08d40d38e7a0f8200dc73d07c20a2c037873d023604f40b783f107c20a2c291845b084a03cc177845d0d3219442ff929f0d6614dc1d988c50aa607b4150834509fa01fc991801b09f6056c8aa83b1036a0f64102818d070251ac086401b8e7a046c0b783e107e2148c22d934d08ba1a6409e828b084a03cc17786510036034c1589323021601fc2ff929f0d6614dc1d988c50aa614f40f683dd068a13f48aa8323036a0e04102847b021a)))) (q (q (ReplayFast.packedGroup 6 0xcc04c83f103b1008e0068eaf0066019c14a813d088e02540488099005a0a1413f81a700460d1401b9155076208b402192f3231a005c19e9596806f165c0f78fd520b209040d483c717c62d545f3848515fd008e0198285005a026409e803d0122411c01b8022807b00b40199027088e411c0198fd50a0e416437d806b1ffe185419383db0aaa001482f841322f24af201bc03d0066111c04c80370092005c1ab9661123901268138033088e0c042838ffe806f00f40198443088e0254048828500920b7c0f79607216a409c81b9059006e040a024c03301320a141ab945f036500f6019806701320a148aa822d0086005cb308049007a054c19c867c809300cc2238099106a1e04acb403d877200cc8aa813d01320a14024814c805b00cc016804b04fe019c14a849b027a024404c803d050a008a025c13d0b3a067a01ec02d001a00cc01e8fff123a111c3f7403d805a0034017803d20b20904813403d843a00cc13f8447044e01ec4c38dcd235e1c02016c033001a00bc823802d088e0c940258321007a015c0f1403d8066012c1908447005e00f402bc117009b0134b32403d8066111c1928ec900da188c2208edb1ffe06f408b803d0279012e0198447022e00cc12a821d088e0c94764813d0066111c22081bd1ffe01b43118edb007b04542548e9700621fd420840318bee468c8e086ed07ed00b60198285006200cc823802d027a3ffc142827f007a025422184ad02420c9441a804906ae40dc80a905905be01040f092cc80930d3c1dc85c908ea1a047df403d801a3aba016c033050a00b4018c0990596045c18682e4805b00cc046800d005e0c8401681170226019c04a8443052a07f418d805b096a11bc127402d80660c841428635259e0564016402f806606740cd83bf19e500b60198d89002e013c2f382fb015e036a011c03d1f110036823807f0096008c08b802d005e0034165402f80fe045403b8117064a00bc12a804f27b2599405d8228805f01fc80a862300c200ccaa881e30a1100b60168fd4804700b47ea804b00fe0734066813d208e0c9403f83210652008c0249551005e00c412a940d1d1a356c026964e80470c8419285fd043a078cb278057281a008c93880710a9604a402682fb07860442038c3090811012602490d119b2435a024c061009200ca026c5e72a89003601982852732003417482ec809704f40168fd500fe045408b84a9030100b6016813d02f6409a024d439259900b603f802d046a3ffca20803300920a1401682351ffe01fc09e81750095012601682351ffe056c03f8070805b056c03f8049005a5544018804d00e30734a0681830279013603f8033050a012e7c4830101e1012609e817d20ae01fc08b8175208e3e2405c8033050a09fc03080870eee47048d1804d0092005c0a981550cce4e6410181c10232365c81b8fff09c2137c2fb81bf03960fdc2ae875f08aa11aa024c03305be0c141808fff09de07942fb85f5228e1104889403d97c604e409b8bc503de2bfa01dc6c52d6500de17b8301025500ce0248037023e1e04098803d006611dc01d8257021603d2024c03305de00ec0258049007600f412b804b0d7200cc07a404b803600ea01ec0370ca600ec00d803d0093042c956403d806e194c01d801b0d7200cc024403b806601ba01bc2ef0067075c04991c3024600cc132803b006e05c41f083530ea100ce01d81d72826048c0198097009610b42a4808f0e7a07f425b816d038606d42a880710772090ca858142807700dc8e181d70112504c0918033007602a4025842d0a921cf40fe840502ee00f425084b7038605ac10e808f000a05b42a881c901563e1c05b90508077470c091803303ae00ec39e81fd0266070c1b58171022e045435e8405096e11bc07b85508077075c0448123051600ec0db8008806f048c09281d7006e024e0048170806f112c0eb9413027a05c404f8037051e06c415a4037a386075c0918171051e027c01b83cd0526031c049409f83ae05c41478123012e0894b648092806f075c8e19413027a048c13282b5059a0a6c09a8351169d00ce0eb82a1049a0d2200dc0a9012e00cc35f862500ce006c32885ff014a027c01b82ff07c20f3c21280130d42039469e80f30315006e03383e1012e027c05483cf0066006c009821d04b2095c12881510216409c7a78ff92046403c0ed902c8067025c05480670065029603380c5015202942fc80970d6609149a18270814b530c04b4037812e019c10b84fd013e004c03f80a507c2148c0f6845b027a15242a980c310ea096444b852f021a0c5401b40c3842e019c1f0852308b64d3403380a908ba193c1f0809f01fa152408580e681530f8403380c2812f0f8409e8067042e027c009807f0a460a8400e84fd16860774663406780ce025c07e809e812f085c142827f012a024427e809f002601fc09e809703de02a40da811301a6037c1ff809103de085c13f84fd013e004c03f80ef025e014c0f8412f828e2bc2077c21709fa027c009807f01de014c5c440ef87fe085c13f81f1013d034e6638b4301de0632054d155012f027c10b8443088e0264009809706ae0b2204bc113042e0a14340809501520264a4f813d01a6111c0528383025e054c1d886c100760fec909867f0bc6025c41a85c908ea3efa04bc359100a20248e0884d0276) (q (ReplayFast.packedGroup 6 0x9b415b808300460074389802f0016006c10b814f022a045c29e80ed04724a342e1803b002e000c220836b2852036c1c294330041000e019826d056e008c00e800b0036045c08a803b001a08e4b658051042e13f48d6802f027a0b2c00185ff11da00d400980fd17de34f40d180d2801700b45f7802704da008c00e802d077a573c2fe85ff0016045407c88ed023a078c1cf837b002900b6013800b022a03e408b8023003a00bc389803304da0adc04196cb000600c4380926702e604a417883bd0336049c2eb802d0d020cb417140318066009c00581170046007413682b711de0ef4001802f04da00cc22081d100620d449e0872b229e07fa013c00b022a03b408b8023003a00bc389803304da0adc01b8027007a04540768117005e010c1a88ddd00be036a021c03304da0adc0178117022a03b401380f90e2604f40a9803104de09f433e828d10fa0c7c132403d822a03e408b803304da0adc04196cb0e02499c0b9812905e20cac19885d70632066c0168017043100de011801d0016045407c88ed004316e45f7400b804600741de803d0046007401b8033013203e447680ed077e042c010822504da0adc0218357001619f41be8bef285247e2021c03301060a1a01ec023003a00dc01980990216111c222811d008e11f40588478806f008401980990046007411284770d5e1cbc39580e504420cfa010c0330132008c00e8225005e020cb65926702e60ef416c8021033600dc089847700fa1abc39580e506760d5c2f39313260a0f545f74037804600cc04196cb02e6066c00e83bd24ce025404c8225005e1c4c09e826d056e042c2de803703fa111c22184b508ae11bc100833306fa1814194867d1aea25042cd81ea806f00cc04c8023003a5b2c1de826d0b7a042c07c808302e6066c16c822508fa1cac19d834506ae002c33e816305f600dc22280f4806f008c00e8225005e0e4cb6583bd04da16f406f815b0e7a47e418780e11799008e019827f0876105c0118433012a22ea00ec13d006609b415b96cb006e006c00e8115022e03b4028829d007a010c025815d01b60d7404e404b806609b415b801b003a045c08a80ed004e03e40a7853d07ba109410b813d0096037400b809d051a21f401c404b86a23772013c03304be013c013826e80875b2c01b801b022a045c028829d042e00cc220800d03a200d675e9045006a41fa01ec033010600dc00d814f084a045407c96cb022e01445f7821d008200f40534041a15a493201bc7510066020cb65803702e6049c1d880430336010433e8781135e090c10d939b068d0106019826d056e5b2c01b91550d02020c0b9819b0762049c380802f027a005c107853b0082045c10c82f1064a0f441a9837f0502021403c404981ca065a020d6cb008645540198017082e010404c826d041e14ec041817303360ec409382b717de0124a1493b506fa0e64a0a40498236094a020c033013200f64408196806f00bc019826d056e00dc01e915502a6005c2118417214a10cc1df403f81ce05ba01ec033006e026433e878128c2010cacb871110aa11dc0859155073200cc04c84712cc212ac1a14037805e00cc13682b7022e00dc01dd39903a100de8aa8031806609b415b8153002e0b82017c033010609b40ef83390872050433e8016805b21f49a74027aa7e036a011c03d039a03342fe802306d60ae2011c11500460f94019402380ee073406685fd00661c0c18380270e0205cc93382b911ea04a40f484cf01164a7412284570045009e0668033081a0dac47a40238e0205cc15c82b2801b04f40119047006600bc0ad806b001a11240e68099005a05fc26d802702f23e2482c840f04761fd47ff91c11b763c4c16a8186805b008c82b400d8046415c823802f00d6056c09e8023001a00cc0bf84db004e05e47578f89081e00b4222940d0fea40dc7ff91a3006e17dc02083f7202a1294aaf905e805f012c7ea8023208e0c9401d90d1005e44e4115805a805f00ec0118033001a3bac04a809900ae12b40908fb9208e0c94868806d0c4610443fe87c30fea468c09e802f088a0c84885803f009a042c0248fff043e00c2024d10b07b60124167889f227e1744106404d82263dcc02681f31ecd00ee01182d1208e00ec0118033001a3abc04c8329000a136402b8325202a04b4211802f0216016c37d821f088a3ffc190848f206e0124167889f094e039c656405b8c460aa401940578066074c1f2403b801a00ec08a811709523a5a01dc033007604840d592a7077d00ee016803301320c948238f9f0c4601b420887f510d2015c10f822b1ffe3eec2ff83db088a0b3c97d8fbf1f5e0b7c01d8fc080af00cc82383251f3e188c154404b9faa409c01190570046085c09e800d030a3abc7c4802d00660254025840d058e47a2025c033012a024493382a1087249e40fd91550e1a1d42024d23b24e2033201bc049208e01b4019821f006d01260198445013204f401190470a06136c02484dd1fd64bec10f85f901a209e47f940498a06135c0198095012202640da9267004a087c094848f17c500f62119294806f188c296402d8066019c04a809100460fc409e9047084600b40f79057006e06d409f803d24b23f540b081c4807b409c82b842306524a5400284d9038900de0198095030a05fc0da8f891faa4b8416291e8805b) (ReplayFast.packedGroup 6 0x3e00080030d420014130801701b204f400d8015250a49c400782c880370004003813d00061a8400282610026005c00d810500125ad426a83130baa1af200dc0090031005e00080030026041407f81070d4200141308007002e006c0af82eb09aa51740a286bd000204f4004813304fe4a1416e8a5880370004009800509125a94165401783be000c009810501fe1a84002826105320d5a009d2210005002e09982b4800b000c35084770002001c0018005020a03fc3508a1b149e002c1ab845d0002000c0fe86b90532036469f88b501cd002e0008005027a001c0078a4f0016002400680170d72004a00bd1d70815004e0008007001e002c2208151141a5514031400d80061a8422e400b80020c5a002c22d00061a8435f800b0009001e00186a108f9000e00183e70002001c17980010006032c1ff8044800f000c065800d07fe001a006c003002618440064013827a003c00183ff0196000451f89e714c60fd44d2801f109203ac52a87df04d60fac52c8a4f0af202ca007c00101f50036000800909fa000c09e80cb141a00340008a3f13ce37fc52a400d80020282001c01300061a741ef800780020112001c007000604f400d80090042005c00c839d0026003400740198002035c0f540178042006c0048013001a001c0018357073a003e007821b002e000434e826d0d6e24c410891eb2699003e000869d001e00640a58a4f08120b2c49880e68043000400d84fd00261a7409e80070006077c4718145025a1adc010834500ea09fc52c83910039008600981450d6a1adc00381df11c60e8400d8009027a000c01082cb017a23f4148402180021a041b4401b8026000c10b86b70399005e2dc80148027004c23e401580022832009c001141a000c009800d07ae16e2009c001002a09fc52c84fd002e0ffc006813d000e09b41e0847724ea3afc03b801b247a0e84506801d02c22484009401d800227e200dc015249a110400085df029d005e116845c802b003400a92db000601ba00ac0070006005416180810012098409e9413052e043a00ac00304da071c00a83c5080500560008ebf0605003600185c30d32005400681cd080205da00ac0010d32170c00184770c7e58c475f840900120732006c00104da189c239847724ea151c75f845f212a05dc066400b8d3208b418586be800f000450d8a0d0582289a002c26d055a17e49a1808a80070004ae080a3000a000c0068a59000e11dc072869908da116409e83ff00fe002cb3f928b002a0584b6c401580020e8427e96d90027000452c813d075615ec009800114b215ec0dd87a70f2a06240c7812d019252d4987833e802704f41a2850a80170004ae080a3000e110c0008477269a002c0a7400d80025704136934d045a0842005ca4f0d6a039a003c0012b820b42002c0012c8e028c03980250136123413f8108800709fcad3400184da000c1ff800b000214e4a6a80050e7a03f400d82cb001a493449880071d6a118c7554007800a1cf410b803304da000c000853929aa006c08a800b05960ffc92689312d96045c028864905fe00340418dcd01fa068c11f40058002002c00180050036418c16580350d664932002c001001600cc0fe84490006000435b924c8003000c136820f0066000415783ff2d960adc09e83e504221cf41168447022e02e404186b9002e07bc0568005027a05bc4c5834d12a22cec00a8af0800b00cc041826d041e000c00082110d72005c0f78447022e02e408a80df055e192411683e507fe04f415b96cb17be2d541d585051a1a1e943cc819303aa2bfa000c0050066000404a801c800b09b424b4001800609b41088033003a0264157800508ee1ad40728033001a002c0008f5520e240ec80c904b08c60192000c00700023d4c850901280030f8c00084631ead001e81a83e31ea10016001803304da004c00e800d06b2200c8b4880523460abc04c83e500160ffc15b846f02161af401180212dba1754987959704ea00141558027000e40d481f9011054e4c2a003c00b001a00cc1ac88052346009c404884d000e17a40ab8f0a804f40ec0038f168047000c009846f0d7a00740858033001a0d64404884d055e02642a680830056066c1f2800b07fe008c16b94d706160014acb91f917be0d04067402380061af4019800d06b22024426800b04ea008c81a903b207e144442f806d00d63fec8088fd11b3a0a0c01c4023806600341ac88052346020cb6580071e363c5c7888511257201ac77e92671e09001e0038fe320950086006800b004209d48209051000e3c72010c00300660abc04c800b29ae0c2cacb91f9071e2f7a00ec00b089a00ca009c013032d00561c48e06802709b400194d50066020c0158211041e0f9400583ff027a0adcb6586b5002e07bc58282cb0132012400980db007d004e35a819b045a09b4712839d0aa242d4094849d0d9e50f411e81f711060882005c003006609b415b808306d650a4a2a84090bfa19ec30186bd0016083c2218017022a045c0f780ed08de00ac06d8e25267625e2005c00306d600cc13682b70812131c29c81fd001610ec21988ba8017000c1b5803304da0adc20484c703fa002c04c88ef00d1002e019800307fe0dac13682b708125b2c26381fd027e077c2fe860326a250a409e8083008247e45f88be717c6097457f40038066))) (q (ReplayFast.packedGroup 4 0x28fa004c00100060be451f826d0002000c00281df075a001c108873d071227544fc800914aa157c17a8a3306a21bbc1698a271136568c36a935512cd0026000942b005228ca003c00114c5001600083ff14c6000400182f9147e09b4000800305f254541ff82f3077647840ad8a59000a002400083a90006275452a89e703721bcc00340098002001400182f92a2a0ffc1798a59058e10f427e813d14aa1c8c519400584da00041d4951514b215e400182f907fe0bcc1dd887923c205940ad95d9033209ac1e282b7042213f4080801113aa0014a6586f3000e279c23f81a50996002a003c0010ace0e34519805d0be625ea002c26d000209ac4488893111a1e648b087950ed6139c245852b0aa2568c05a86d5005600144f395e701d2172c0968a330bae286a002c0550bb1000e00186a1000a0d2c0008003000a09a41fe813d000e002407f81050026005400686b9202e003a00ac00303be0162009c0010006041407f800512ba0ff409e80070d421b049a881fd0cea01640048003017e0e74007c35700310016000813d000e13f400186a1000a098400980df020e003c1a2801500fe028c13f8a5900a627b200ac0010006001c002800f0026041c00b8015003629642dc800101b204f41928a1b149e27e44f3816101823c1200dc27f00e9) (q (ReplayFast.packedGroup 2 0x279c3778e5905b6289a007c0010afa0e2470f820701aa05a43ef86f302b60d4416980e31cba279a006c00100060be41ff82f314b200140048007001a04f2005c26d0002001400182f9001209ac1e2828f04220eb452c873d000e002c4ea800d80020ea44f389f90a3e38dc519915d00ba172c50d400b8002) (ReplayFast.packedGroup 1 0xc0008a5e8007000400182f9147e00044ea800100060be4002800d2b56001c179800b00120074007845114aa)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35812 : (runProg 6 (evenMask 217) (s35812,get4 s35812 0) p35812).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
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
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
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
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1413 := (m.sepC 27 (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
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
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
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
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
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
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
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
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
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
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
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
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3963 := (m.poolC true [59] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4109 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4125 := (m.poolC true [13, 19] [16] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4137 := (m.poolC true [13, 25] [16] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4433 := (m.poolC true [25, 37] [16] 0 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4457 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4609 := (m.poolC true [37, 59] [16] 0 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4681 := (m.poolC true [42, 59] [16] 0 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6293 := (m.poolC false [15, 17] [12] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [12] 0 0 (by decide))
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
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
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
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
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
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6649 := (m.poolC false [43, 63] [12] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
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
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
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
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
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
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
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
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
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
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h8 h16 h24 h56 h60 h62 h76 h80 h88 h91 h99 h102 h103 h104 h124 h126
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u27 := (R u91 Z1360 91)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have good : Claims4 f s35812 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3675,(R (R Z7404 u16 16) u80 80),(R u1 Z3 1)⟩,⟨Z933,(R Z4786 u8 8),Z933,Z933⟩,⟨(R Z1759 u102 102),(R Z5439 u56 56),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u113 Z2553 113),(R Z6504 u104 104),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z161,Z3874,(R (R Z7483 u16 16) u80 80),Z161⟩,⟨Z1127,(R Z4946 u76 76),Z1127,Z1127⟩,⟨(R (R Z2051 u39 39) u56 56),(R Z5720 u102 102),(R (R Z2051 u39 39) u56 56),(R (R Z2051 u39 39) u56 56)⟩,⟨(R (R Z2786 u102 102) u126 126),Z6696,(R (R Z2786 u102 102) u126 126),(R (R Z2786 u102 102) u126 126)⟩⟩,⟨⟨Z343,Z4226,Z7720,Z343⟩,⟨Z1347,Z5087,Z1347,Z1347⟩,⟨Z2244,Z6014,Z2244,Z2244⟩,⟨(R Z3025 u27 27),(R Z6909 u104 104),(R Z3025 u27 27),(R Z3025 u27 27)⟩⟩,⟨⟨Z579,(R (R Z4578 u60 60) u124 124),Z579,Z579⟩,⟨Z1500,Z5261,Z1500,Z1500⟩,⟨(R u109 (R u103 Z2410 103) 109),(R (R Z6294 u16 16) u80 80),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3375,(R (R Z7189 u16 16) u80 80),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3733,(R (R Z7422 u16 16) u80 80),(R u65 Z28 65)⟩,⟨Z991,(R Z4816 u8 8),Z991,Z991⟩,⟨Z1824,(R (R Z5491 u60 60) u124 124),Z1824,Z1824⟩,⟨(R u49 Z2590 49),Z6552,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R Z191 u76 76),(R Z4008 u8 8),Z7512,(R Z191 u76 76)⟩,⟨(R u24 Z1152 24),(R Z4978 u76 76),(R u24 Z1152 24),(R u24 Z1152 24)⟩,⟨Z2136,(R (R Z5771 u60 60) u124 124),Z2136,Z2136⟩,⟨(R u103 Z2823 103),(R Z6771 u104 104),(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4302 u60 60) u124 124),Z7760,(R u65 Z434 65)⟩,⟨(R u91 Z1392 91),Z5142,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R (R Z2291 u76 76) u124 124),Z6060,(R (R Z2291 u76 76) u124 124),(R (R Z2291 u76 76) u124 124)⟩,⟨Z3211,(R (R Z6945 u16 16) u80 80),Z3211,Z3211⟩⟩,⟨⟨(R Z693 u16 16),(R (R Z4663 u60 60) u124 124),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u93 Z1534 93),Z5306,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R Z2459 u16 16),(R (R Z6326 u16 16) u80 80),(R Z2459 u16 16),(R Z2459 u16 16)⟩,⟨Z3458,Z7222,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3771,(R (R Z7450 u16 16) u80 80),(R u1 Z45 1)⟩,⟨(R u24 Z1007 24),(R Z4858 u8 8),(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨Z1858,(R (R Z5548 u60 60) u124 124),Z1858,Z1858⟩,⟨Z2661,(R Z6592 u99 99),Z2661,Z2661⟩⟩,⟨⟨Z267,(R Z4066 u76 76),Z7578,Z267⟩,⟨(R u24 Z1202 24),(R (R Z5012 u76 76) u102 102),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z2175,(R (R Z5840 u60 60) u124 124),Z2175,Z2175⟩,⟨(R (R Z2891 u88 88) u104 104),Z6801,(R (R Z2891 u88 88) u104 104),(R (R Z2891 u88 88) u104 104)⟩⟩,⟨⟨Z491,Z4368,(R Z7801 u104 104),Z491⟩,⟨(R u91 Z1411 91),Z5186,(R u91 Z1411 91),(R u91 Z1411 91)⟩,⟨(R u109 Z2319 109),Z6098,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u62 Z3268 62),(R Z7013 u104 104),(R u62 Z3268 62),(R u62 Z3268 62)⟩⟩,⟨⟨(R Z772 u80 80),(R (R Z4727 u60 60) u124 124),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u93 Z1594 93),Z5342,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2505 49),Z6364,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3505,(R Z7270 u104 104),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3824,(R (R (R Z7466 u16 16) u80 80) u104 104),(R u1 Z92 1)⟩,⟨Z1039,(R (R Z4900 u8 8) u56 56),Z1039,Z1039⟩,⟨Z1934,(R Z5608 u102 102),Z1934,Z1934⟩,⟨(R u113 Z2719 113),(R Z6626 u104 104),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z314,Z4137,(R Z7688 u99 99),Z314⟩,⟨Z1310,(R (R (R (R Z5051 u56 56) u60 60) u76 76) u124 124),Z1310,Z1310⟩,⟨Z2207,(R (R Z5972 u16 16) u80 80),Z2207,Z2207⟩,⟨(R Z2970 u60 60),Z6845,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z519,Z4516,Z519,Z519⟩,⟨(R u93 Z1484 93),Z5216,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2336 45),Z6212,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3320,Z7084,Z3320,Z3320⟩⟩,⟨⟨Z905,(R Z4758 u8 8),Z905,Z905⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5399 u56 56),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2521 113),(R Z6414 u99 99),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3618,Z7310,Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3694,(R (R Z7408 u16 16) u80 80),(R u1 Z11 1)⟩,⟨Z959,(R Z4792 u8 8),Z959,Z959⟩,⟨(R Z1763 u102 102),Z5459,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u113 Z2557 113),Z6516,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z165,Z3878,(R (R Z7487 u16 16) u80 80),Z165⟩,⟨Z1139,(R Z4953 u76 76),Z1139,Z1139⟩,⟨(R (R Z2056 u8 8) u56 56),Z5733,(R (R Z2056 u8 8) u56 56),(R (R Z2056 u8 8) u56 56)⟩,⟨(R (R Z2808 u39 39) u56 56),(R (R Z6716 u16 16) u80 80),(R (R Z2808 u39 39) u56 56),(R (R Z2808 u39 39) u56 56)⟩⟩,⟨⟨Z347,(R Z4238 u56 56),(R Z7740 u99 99),Z347⟩,⟨Z1352,(R Z5098 u56 56),Z1352,Z1352⟩,⟨Z2251,Z6028,Z2251,Z2251⟩,⟨Z3042,(R (R Z6932 u16 16) u80 80),Z3042,Z3042⟩⟩,⟨⟨(R Z587 u16 16),(R Z4595 u102 102),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u62 (R u29 Z1504 29) 62),(R (R Z5265 u60 60) u124 124),(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R u109 Z2420 109),(R (R Z6306 u16 16) u80 80),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3417,(R (R (R Z7194 u16 16) u80 80) u104 104),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3739,(R (R Z7437 u16 16) u80 80),(R u65 Z32 65)⟩,⟨(R u24 Z995 24),(R Z4825 u8 8),(R u24 Z995 24),(R u24 Z995 24)⟩,⟨Z1828,(R (R Z5500 u60 60) u124 124),Z1828,Z1828⟩,⟨(R u113 Z2605 113),Z6568,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u1 Z195 1),(R Z4032 u8 8),Z7519,(R u1 Z195 1)⟩,⟨(R u24 Z1158 24),(R Z4984 u76 76),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z2152,(R (R (R Z5783 u56 56) u60 60) u124 124),Z2152,Z2152⟩,⟨(R u103 Z2830 103),(R (R Z6782 u16 16) u80 80),(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨(R u65 Z447 65),Z4326,(R (R Z7772 u99 99) u104 104),(R u65 Z447 65)⟩,⟨(R u91 Z1396 91),Z5147,(R u91 Z1396 91),(R u91 Z1396 91)⟩,⟨(R u45 Z2297 45),(R Z6068 u99 99),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R Z3237 u61 61),Z6952,(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩,⟨⟨Z714,(R (R Z4681 u60 60) u124 124),Z714,Z714⟩,⟨(R u29 Z1557 29),Z5313,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨Z2473,(R (R Z6334 u16 16) u80 80),Z2473,Z2473⟩,⟨Z3465,Z7243,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3795,(R (R (R Z7454 u16 16) u80 80) u99 99),(R u65 Z64 65)⟩,⟨Z1018,(R Z4867 u8 8),Z1018,Z1018⟩,⟨(R (R Z1865 u99 99) u104 104),Z5571,(R (R Z1865 u99 99) u104 104),(R (R Z1865 u99 99) u104 104)⟩,⟨Z2673,(R Z6600 u99 99),Z2673,Z2673⟩⟩,⟨⟨Z281,(R Z4094 u76 76),(R Z7589 u104 104),Z281⟩,⟨(R (R u24 (R Z1224 u8 8) 24) u56 56),(R (R Z5022 u76 76) u102 102),(R (R u24 (R Z1224 u8 8) 24) u56 56),(R (R u24 (R Z1224 u8 8) 24) u56 56)⟩,⟨Z2182,(R (R Z5851 u60 60) u124 124),Z2182,Z2182⟩,⟨(R u49 Z2902 49),(R Z6810 u104 104),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z503,(R Z4406 u56 56),(R Z7809 u104 104),Z503⟩,⟨Z1425,Z5193,Z1425,Z1425⟩,⟨(R u109 Z2323 109),Z6148,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3299,(R (R Z7038 u16 16) u80 80),Z3299,Z3299⟩⟩,⟨⟨Z830,(R (R Z4736 u8 8) u76 76),Z830,Z830⟩,⟨(R u24 Z1621 24),Z5366,(R u24 Z1621 24),(R u24 Z1621 24)⟩,⟨(R u113 Z2509 113),Z6378,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3546,Z7291,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3843,(R (R Z7470 u16 16) u80 80),(R u1 Z102 1)⟩,⟨(R u93 Z1070 93),(R Z4910 u76 76),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1943,(R (R Z5621 u56 56) u102 102),Z1943,Z1943⟩,⟨(R u62 Z2742 62),Z6640,(R u62 Z2742 62),(R u62 Z2742 62)⟩⟩,⟨⟨Z328,Z4162,Z7694,Z328⟩,⟨Z1317,Z5060,Z1317,Z1317⟩,⟨Z2212,Z5980,Z2212,Z2212⟩,⟨(R (R Z2994 u124 124) u126 126),(R Z6853 u99 99),(R (R Z2994 u124 124) u126 126),(R (R Z2994 u124 124) u126 126)⟩⟩,⟨⟨(R u91 Z554 91),Z4534,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u93 Z1488 93),Z5222,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2356 109),Z6228,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3331,(R Z7099 u104 104),Z3331,Z3331⟩⟩,⟨⟨Z920,(R Z4767 u8 8),Z920,Z920⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5407,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2525 49),Z6424,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3633,(R Z7323 u99 99),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3710,(R (R Z7413 u16 16) u80 80),(R u65 Z20 65)⟩,⟨Z968,(R Z4799 u8 8),Z968,Z968⟩,⟨(R Z1788 u39 39),(R Z5464 u102 102),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u49 Z2576 49),(R Z6534 u99 99),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z174,Z3882,(R Z7492 u99 99),Z174⟩,⟨(R Z1143 u88 88),(R (R Z4962 u56 56) u76 76),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2107,(R (R Z5740 u60 60) u124 124),Z2107,Z2107⟩,⟨Z2815,Z6750,Z2815,Z2815⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z4250,(R Z7744 u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨Z1356,Z5114,Z1356,Z1356⟩,⟨Z2260,Z6040,Z2260,Z2260⟩,⟨(R Z3046 u124 124),(R (R (R Z6937 u16 16) u80 80) u99 99),(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨(R Z591 u16 16),(R (R Z4608 u56 56) u102 102),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u29 Z1508 29),(R (R (R Z5282 u60 60) u102 102) u124 124),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2424 109),(R (R (R Z6313 u16 16) u80 80) u99 99),(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3430,(R (R Z7198 u16 16) u80 80),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3759,(R (R Z7442 u16 16) u80 80),(R u1 Z37 1)⟩,⟨Z999,(R (R Z4834 u8 8) u56 56),Z999,Z999⟩,⟨Z1832,(R Z5517 u56 56),Z1832,Z1832⟩,⟨Z2628,(R Z6576 u99 99),Z2628,Z2628⟩⟩,⟨⟨(R u65 Z227 65),(R (R (R Z4039 u8 8) u60 60) u124 124),(R Z7532 u99 99),(R u65 Z227 65)⟩,⟨Z1190,(R Z4990 u76 76),Z1190,Z1190⟩,⟨Z2159,(R (R (R Z5799 u60 60) u102 102) u124 124),Z2159,Z2159⟩,⟨Z2835,(R (R Z6786 u16 16) u80 80),Z2835,Z2835⟩⟩,⟨⟨Z465,Z4331,(R Z7776 u99 99),Z465⟩,⟨(R u91 Z1403 91),(R (R Z5161 u56 56) u102 102),(R u91 Z1403 91),(R u91 Z1403 91)⟩,⟨(R u45 Z2306 45),Z6078,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3254,Z6987,Z3254,Z3254⟩⟩,⟨⟨(R Z721 u80 80),Z4692,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u93 (R u91 Z1580 91) 93),Z5320,(R u93 (R u91 Z1580 91) 93),(R u93 (R u91 Z1580 91) 93)⟩,⟨(R (R Z2485 u80 80) u104 104),(R (R Z6344 u16 16) u80 80),(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,⟨Z3491,Z7252,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3810,(R (R (R Z7458 u16 16) u80 80) u99 99),(R u65 Z68 65)⟩,⟨Z1025,(R (R Z4875 u8 8) u102 102),Z1025,Z1025⟩,⟨(R Z1870 u104 104),(R (R (R Z5581 u56 56) u60 60) u124 124),(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨(R Z2678 u124 124),(R Z6608 u104 104),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z290,(R (R (R Z4110 u60 60) u76 76) u124 124),(R Z7605 u104 104),Z290⟩,⟨(R Z1278 u27 27),(R Z5036 u76 76),(R Z1278 u27 27),(R Z1278 u27 27)⟩,⟨Z2186,(R (R Z5861 u60 60) u124 124),Z2186,Z2186⟩,⟨(R u113 Z2934 113),Z6817,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z507 u76 76),Z4442,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R u91 Z1441 91),(R Z5199 u102 102),(R u91 Z1441 91),(R u91 Z1441 91)⟩,⟨(R u109 Z2328 109),Z6180,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R (R Z3312 u124 124) u126 126),(R (R Z7072 u16 16) u80 80),(R (R Z3312 u124 124) u126 126),(R (R Z3312 u124 124) u126 126)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4744 u8 8) u76 76),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1645,Z5375,Z1645,Z1645⟩,⟨(R u113 Z2513 113),Z6388,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3566,(R (R Z7297 u16 16) u80 80),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3854,(R (R Z7474 u16 16) u80 80),(R u65 Z115 65)⟩,⟨(R u93 Z1083 93),(R Z4920 u76 76),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u103 Z2023 103),(R (R Z5640 u60 60) u124 124),(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R Z2757 u56 56),Z6654,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z332,(R Z4176 u56 56),(R Z7702 u99 99),Z332⟩,⟨Z1327,(R (R Z5070 u60 60) u124 124),Z1327,Z1327⟩,⟨(R Z2236 u99 99),(R Z5996 u99 99),(R Z2236 u99 99),(R Z2236 u99 99)⟩,⟨(R (R Z2998 u124 124) u126 126),(R Z6859 u104 104),(R (R Z2998 u124 124) u126 126),(R (R Z2998 u124 124) u126 126)⟩⟩,⟨⟨(R u91 Z558 91),(R (R Z4543 u60 60) u124 124),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u93 Z1492 93),Z5230,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨Z2382,Z6256,Z2382,Z2382⟩,⟨Z3339,Z7125,Z3339,Z3339⟩⟩,⟨⟨Z924,(R Z4771 u8 8),Z924,Z924⟩,⟨Z1733,(R (R Z5416 u60 60) u124 124),Z1733,Z1733⟩,⟨(R u49 Z2529 49),Z6432,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3641,(R Z7371 u104 104),Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3719,(R (R Z7417 u16 16) u80 80),(R u65 Z24 65)⟩,⟨(R u91 Z980 91),(R (R Z4809 u8 8) u56 56),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1820,(R Z5474 u102 102),Z1820,Z1820⟩,⟨(R u49 Z2586 49),Z6544,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z186,(R (R Z3963 u60 60) u124 124),Z7497,Z186⟩,⟨(R Z1147 u88 88),(R (R Z4970 u76 76) u102 102),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u109 Z2121 109),(R Z5749 u56 56),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u103 Z2819 103),Z6761,(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨Z406,Z4276,Z7748,Z406⟩,⟨(R u91 Z1388 91),(R (R Z5124 u60 60) u124 124),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2270,Z6048,Z2270,Z2270⟩,⟨(R u62 Z3169 62),(R (R Z6941 u16 16) u80 80),(R u62 Z3169 62),(R u62 Z3169 62)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R (R Z4612 u60 60) u102 102) u124 124),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1528 93),(R Z5299 u56 56),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨Z2452,(R (R (R Z6318 u16 16) u80 80) u104 104),Z2452,Z2452⟩,⟨Z3452,Z7210,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3764,(R (R Z7446 u16 16) u80 80),(R u1 Z41 1)⟩,⟨Z1003,(R Z4852 u8 8),Z1003,Z1003⟩,⟨Z1836,Z5537,Z1836,Z1836⟩,⟨(R Z2652 u60 60),(R Z6584 u99 99),(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨Z247,(R Z4052 u76 76),Z7549,Z247⟩,⟨(R Z1196 u88 88),(R Z5006 u76 76),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2165,(R (R (R Z5808 u60 60) u102 102) u124 124),Z2165,Z2165⟩,⟨Z2877,(R (R Z6790 u16 16) u80 80),Z2877,Z2877⟩⟩,⟨⟨Z475,Z4350,(R Z7797 u104 104),Z475⟩,⟨(R u91 Z1407 91),(R Z5179 u56 56),(R u91 Z1407 91),(R u91 Z1407 91)⟩,⟨(R u109 Z2315 109),Z6086,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3261,Z6998,Z3261,Z3261⟩⟩,⟨⟨(R Z746 u16 16),(R (R (R Z4710 u56 56) u60 60) u124 124),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u93 (R u91 Z1590 91) 93),Z5329,(R u93 (R u91 Z1590 91) 93),(R u93 (R u91 Z1590 91) 93)⟩,⟨(R u49 Z2492 49),Z6352,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3498,(R Z7265 u104 104),Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z88,Z3818,(R (R (R Z7462 u16 16) u80 80) u104 104),Z88⟩,⟨Z1035,(R (R (R Z4891 u8 8) u60 60) u124 124),Z1035,Z1035⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5603,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u49 Z2682 49),(R Z6618 u104 104),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z297 u102 102),Z4124,Z7612,(R Z297 u102 102)⟩,⟨(R u93 (R u91 Z1292 91) 93),(R (R (R Z5044 u60 60) u76 76) u124 124),(R u93 (R u91 Z1292 91) 93),(R u93 (R u91 Z1292 91) 93)⟩,⟨Z2197,Z5954,Z2197,Z2197⟩,⟨(R u62 Z2953 62),(R Z6839 u99 99),(R u62 Z2953 62),(R u62 Z2953 62)⟩⟩,⟨⟨(R Z511 u76 76),(R (R Z4459 u60 60) u124 124),(R Z511 u76 76),(R Z511 u76 76)⟩,⟨(R u29 Z1468 29),Z5208,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u62 (R u45 Z2332 45) 62),(R Z6198 u99 99),(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,⟨(R (R Z3316 u124 124) u126 126),(R (R Z7078 u16 16) u80 80),(R (R Z3316 u124 124) u126 126),(R (R Z3316 u124 124) u126 126)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4752 u8 8),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R Z1656 u80 80) u88 88),(R Z5383 u102 102),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u113 Z2517 113),Z6406,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3596,(R (R Z7301 u16 16) u80 80),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3861,(R (R Z7479 u16 16) u80 80),(R u65 Z126 65)⟩,⟨(R u24 Z1108 24),(R (R (R Z4934 u60 60) u76 76) u124 124),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R (R u103 Z2027 103) u104 104),(R Z5649 u56 56),(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨(R Z2782 u126 126),Z6664,(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨(R u103 Z336 103),Z4186,(R Z7709 u104 104),(R u103 Z336 103)⟩,⟨Z1341,Z5081,Z1341,Z1341⟩,⟨(R Z2240 u99 99),Z6006,(R Z2240 u99 99),(R Z2240 u99 99)⟩,⟨(R (R Z3021 u27 27) u60 60),Z6863,(R (R Z3021 u27 27) u60 60),(R (R Z3021 u27 27) u60 60)⟩⟩,⟨⟨Z569,(R Z4553 u102 102),Z569,Z569⟩,⟨(R u93 Z1496 93),Z5236,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2394 45),Z6270,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3353,Z7164,Z3353,Z3353⟩⟩,⟨⟨Z929,(R (R (R Z4781 u8 8) u60 60) u124 124),Z929,Z929⟩,⟨Z1737,Z5432,Z1737,Z1737⟩,⟨(R u113 Z2549 113),Z6494,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3647,(R (R Z7400 u16 16) u80 80),Z3647,Z3647⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3689,(R (R Z7405 u16 16) u80 80),(R u1 Z4 1)⟩,⟨Z934,(R Z4788 u8 8),Z934,Z934⟩,⟨(R Z1760 u102 102),(R (R Z5440 u60 60) u124 124),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u113 Z2554 113),Z6508,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R Z162 u8 8),Z3875,(R (R Z7484 u16 16) u80 80),(R Z162 u8 8)⟩,⟨Z1128,(R (R Z4948 u56 56) u76 76),Z1128,Z1128⟩,⟨(R (R (R Z2053 u8 8) u39 39) u56 56),(R (R Z5721 u56 56) u102 102),(R (R (R Z2053 u8 8) u39 39) u56 56),(R (R (R Z2053 u8 8) u39 39) u56 56)⟩,⟨Z2787,Z6706,Z2787,Z2787⟩⟩,⟨⟨(R u103 Z344 103),Z4227,(R (R Z7733 u99 99) u104 104),(R u103 Z344 103)⟩,⟨Z1348,Z5088,Z1348,Z1348⟩,⟨Z2246,Z6016,Z2246,Z2246⟩,⟨Z3037,Z6912,Z3037,Z3037⟩⟩,⟨⟨Z580,(R (R Z4579 u60 60) u124 124),Z580,Z580⟩,⟨(R u29 Z1501 29),Z5262,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2411 109),(R (R Z6296 u16 16) u80 80),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3382,(R (R Z7191 u16 16) u80 80),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3735,(R (R Z7434 u16 16) u80 80),(R u65 Z29 65)⟩,⟨Z992,(R (R Z4817 u8 8) u102 102),Z992,Z992⟩,⟨Z1825,(R Z5495 u56 56),Z1825,Z1825⟩,⟨(R u49 Z2591 49),Z6560,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R Z192 u76 76),(R (R Z4016 u8 8) u102 102),(R Z7513 u99 99),(R Z192 u76 76)⟩,⟨(R u24 Z1153 24),(R Z4980 u76 76),(R u24 Z1153 24),(R u24 Z1153 24)⟩,⟨Z2146,(R (R Z5776 u60 60) u124 124),Z2146,Z2146⟩,⟨(R u103 Z2827 103),Z6776,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4304 u60 60) u124 124),(R (R Z7769 u99 99) u104 104),(R u65 Z440 65)⟩,⟨(R u91 Z1393 91),Z5143,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R (R Z2292 u76 76) u124 124),Z6062,(R (R Z2292 u76 76) u124 124),(R (R Z2292 u76 76) u124 124)⟩,⟨(R Z3232 u61 61),Z6946,(R Z3232 u61 61),(R Z3232 u61 61)⟩⟩,⟨⟨(R Z694 u16 16),(R (R Z4664 u60 60) u124 124),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1553,(R (R (R Z5307 u56 56) u60 60) u124 124),Z1553,Z1553⟩,⟨(R Z2460 u16 16),(R (R Z6328 u16 16) u80 80),(R Z2460 u16 16),(R Z2460 u16 16)⟩,⟨Z3460,Z7224,Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z61,Z3774,(R (R Z7451 u16 16) u80 80),Z61⟩,⟨(R u24 Z1008 24),(R (R Z4859 u8 8) u102 102),(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨Z1859,(R (R (R Z5556 u60 60) u102 102) u124 124),Z1859,Z1859⟩,⟨Z2666,(R Z6594 u99 99),Z2666,Z2666⟩⟩,⟨⟨(R Z270 u8 8),(R Z4070 u76 76),(R Z7580 u104 104),(R Z270 u8 8)⟩,⟨(R u24 Z1203 24),(R Z5015 u76 76),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z2176,Z5842,Z2176,Z2176⟩,⟨(R (R Z2892 u88 88) u104 104),Z6803,(R (R Z2892 u88 88) u104 104),(R (R Z2892 u88 88) u104 104)⟩⟩,⟨⟨Z492,Z4370,(R Z7802 u104 104),Z492⟩,⟨(R u91 Z1412 91),(R (R (R Z5187 u56 56) u60 60) u124 124),(R u91 Z1412 91),(R u91 Z1412 91)⟩,⟨(R u109 Z2320 109),(R (R Z6112 u16 16) u80 80),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3274,Z7017,Z3274,Z3274⟩⟩,⟨⟨(R Z773 u80 80),(R (R Z4728 u60 60) u124 124),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u93 Z1595 93),Z5345,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2506 113),(R Z6366 u99 99),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3506,(R Z7271 u104 104),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3825,(R (R (R Z7467 u16 16) u80 80) u104 104),(R u1 Z99 1)⟩,⟨(R Z1040 u88 88),(R (R (R Z4902 u8 8) u60 60) u124 124),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1936,Z5611,Z1936,Z1936⟩,⟨(R u113 Z2720 113),(R Z6628 u104 104),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z317,Z4138,(R Z7689 u104 104),Z317⟩,⟨Z1311,(R (R (R Z5055 u60 60) u76 76) u124 124),Z1311,Z1311⟩,⟨Z2209,Z5974,Z2209,Z2209⟩,⟨Z2982,(R (R Z6848 u99 99) u104 104),Z2982,Z2982⟩⟩,⟨⟨(R Z536 u27 27),(R Z4520 u102 102),(R Z536 u27 27),(R Z536 u27 27)⟩,⟨(R u93 Z1485 93),(R Z5218 u56 56),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u62 (R u45 Z2337 45) 62),Z6216,(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,⟨Z3323,Z7085,Z3323,Z3323⟩⟩,⟨⟨Z906,(R (R Z4759 u8 8) u102 102),Z906,Z906⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5400 u60 60) u124 124),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2522,(R Z6416 u99 99),Z2522,Z2522⟩,⟨Z3619,(R Z7311 u99 99),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3697,(R (R Z7409 u16 16) u80 80),(R u1 Z15 1)⟩,⟨(R Z960 u27 27),(R (R Z4795 u8 8) u56 56),(R Z960 u27 27),(R Z960 u27 27)⟩,⟨Z1785,(R Z5460 u56 56),Z1785,Z1785⟩,⟨(R u113 Z2558 113),Z6520,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R Z166 u8 8),Z3879,(R (R Z7488 u16 16) u80 80),(R Z166 u8 8)⟩,⟨Z1140,(R Z4955 u76 76),Z1140,Z1140⟩,⟨Z2083,(R (R Z5735 u60 60) u124 124),Z2083,Z2083⟩,⟨(R (R Z2810 u39 39) u56 56),Z6717,(R (R Z2810 u39 39) u56 56),(R (R Z2810 u39 39) u56 56)⟩⟩,⟨⟨Z380,(R (R Z4242 u60 60) u124 124),(R Z7741 u104 104),Z380⟩,⟨Z1353,(R (R Z5099 u60 60) u124 124),Z1353,Z1353⟩,⟨Z2253,Z6032,Z2253,Z2253⟩,⟨(R u91 Z3043 91),(R (R Z6933 u16 16) u80 80),(R u91 Z3043 91),(R u91 Z3043 91)⟩⟩,⟨⟨(R Z588 u16 16),(R Z4596 u102 102),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u29 Z1505 29),Z5267,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2421 109),(R (R Z6308 u16 16) u80 80),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3422,(R (R Z7195 u16 16) u80 80),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3741,(R (R Z7438 u16 16) u80 80),(R u65 Z34 65)⟩,⟨(R u24 Z996 24),(R Z4827 u8 8),(R u24 Z996 24),(R u24 Z996 24)⟩,⟨Z1829,(R (R (R Z5503 u56 56) u60 60) u124 124),Z1829,Z1829⟩,⟨(R u113 Z2612 113),(R (R Z6570 u99 99) u104 104),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u1 Z207 1),(R (R Z4034 u8 8) u56 56),(R Z7522 u99 99),(R u1 Z207 1)⟩,⟨Z1164,(R Z4985 u76 76),Z1164,Z1164⟩,⟨Z2156,(R (R Z5787 u60 60) u124 124),Z2156,Z2156⟩,⟨Z2831,(R (R Z6783 u16 16) u80 80),Z2831,Z2831⟩⟩,⟨⟨Z455,Z4328,(R (R Z7773 u99 99) u104 104),Z455⟩,⟨(R u91 Z1400 91),(R Z5148 u102 102),(R u91 Z1400 91),(R u91 Z1400 91)⟩,⟨(R u45 Z2298 45),(R Z6070 u104 104),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3242,Z6954,Z3242,Z3242⟩⟩,⟨⟨(R Z718 u80 80),(R (R Z4682 u60 60) u124 124),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u29 Z1567 29),Z5316,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R Z2482 u104 104),(R (R Z6336 u16 16) u80 80),(R Z2482 u104 104),(R Z2482 u104 104)⟩,⟨Z3467,Z7245,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3797,(R (R (R Z7455 u16 16) u80 80) u99 99),(R u65 Z65 65)⟩,⟨Z1019,(R (R Z4869 u8 8) u102 102),Z1019,Z1019⟩,⟨(R (R Z1866 u99 99) u104 104),(R (R Z5574 u60 60) u124 124),(R (R Z1866 u99 99) u104 104),(R (R Z1866 u99 99) u104 104)⟩,⟨(R Z2675 u124 124),(R Z6602 u104 104),(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨Z284,(R Z4095 u76 76),Z7590,Z284⟩,⟨(R (R u24 (R Z1225 u8 8) 24) u56 56),(R (R Z5023 u76 76) u102 102),(R (R u24 (R Z1225 u8 8) 24) u56 56),(R (R u24 (R Z1225 u8 8) 24) u56 56)⟩,⟨Z2183,(R (R Z5854 u60 60) u124 124),Z2183,Z2183⟩,⟨(R u49 Z2907 49),Z6811,(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨Z504,(R (R Z4410 u60 60) u124 124),Z7831,Z504⟩,⟨Z1427,Z5194,Z1427,Z1427⟩,⟨(R u109 Z2324 109),(R (R Z6174 u16 16) u80 80),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3300,(R (R Z7068 u16 16) u80 80),Z3300,Z3300⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4737 u8 8) u76 76),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u24 Z1624 24),Z5367,(R u24 Z1624 24),(R u24 Z1624 24)⟩,⟨(R u113 Z2510 113),Z6380,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3547,(R (R Z7293 u16 16) u80 80),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3847,(R (R Z7471 u16 16) u80 80),(R u1 Z103 1)⟩,⟨(R u93 Z1076 93),(R (R Z4912 u76 76) u102 102),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1948,(R (R (R Z5622 u60 60) u102 102) u124 124),Z1948,Z1948⟩,⟨(R u62 Z2743 62),Z6644,(R u62 Z2743 62),(R u62 Z2743 62)⟩⟩,⟨⟨Z329,Z4163,(R (R Z7697 u99 99) u104 104),Z329⟩,⟨Z1321,Z5062,Z1321,Z1321⟩,⟨Z2219,Z5988,Z2219,Z2219⟩,⟨(R (R Z2995 u124 124) u126 126),(R Z6856 u104 104),(R (R Z2995 u124 124) u126 126),(R (R Z2995 u124 124) u126 126)⟩⟩,⟨⟨(R u91 Z555 91),(R Z4538 u56 56),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u93 Z1489 93),Z5224,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2359 109),Z6232,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3333,Z7106,Z3333,Z3333⟩⟩,⟨⟨Z921,(R Z4768 u8 8),Z921,Z921⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5408 u56 56),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2526 49),Z6426,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3635,(R Z7354 u104 104),Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3715,(R (R (R Z7414 u16 16) u80 80) u99 99),(R u65 Z21 65)⟩,⟨Z969,(R Z4802 u8 8),Z969,Z969⟩,⟨Z1789,Z5467,Z1789,Z1789⟩,⟨(R u49 Z2577 49),(R Z6536 u99 99),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z179,Z3883,Z7494,Z179⟩,⟨(R Z1144 u88 88),(R (R (R Z4963 u60 60) u76 76) u124 124),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u109 Z2110 109),Z5742,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u103 Z2816 103),Z6754,(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),Z4252,(R Z7745 u104 104),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨Z1357,Z5116,Z1357,Z1357⟩,⟨(R Z2266 u60 60),(R (R Z6042 u16 16) u80 80),(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R (R (R Z6938 u16 16) u80 80) u104 104),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R (R Z4609 u60 60) u102 102) u124 124),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u62 (R u29 Z1509 29) 62),(R Z5294 u56 56),(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨Z2435,(R (R (R Z6314 u16 16) u80 80) u99 99),Z2435,Z2435⟩,⟨Z3433,(R (R Z7199 u16 16) u80 80),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3760,(R (R Z7443 u16 16) u80 80),(R u1 Z38 1)⟩,⟨(R u24 Z1000 24),(R (R (R Z4835 u8 8) u60 60) u124 124),(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨Z1833,(R (R Z5518 u60 60) u124 124),Z1833,Z1833⟩,⟨(R (R Z2649 u56 56) u60 60),(R Z6578 u99 99),(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩⟩,⟨⟨(R u65 Z232 65),(R (R (R Z4040 u8 8) u60 60) u124 124),(R Z7533 u99 99),(R u65 Z232 65)⟩,⟨Z1192,(R Z5002 u76 76),Z1192,Z1192⟩,⟨Z2160,(R Z5801 u102 102),Z2160,Z2160⟩,⟨Z2867,(R (R Z6787 u16 16) u80 80),Z2867,Z2867⟩⟩,⟨⟨Z466,(R Z4334 u102 102),(R Z7781 u99 99),Z466⟩,⟨(R u91 Z1404 91),(R (R (R Z5162 u60 60) u102 102) u124 124),(R u91 Z1404 91),(R u91 Z1404 91)⟩,⟨(R (R u45 Z2312 45) u61 61),Z6080,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨Z3258,Z6989,Z3258,Z3258⟩⟩,⟨⟨Z722,(R (R Z4698 u60 60) u124 124),Z722,Z722⟩,⟨(R u93 Z1581 93),Z5322,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R (R Z2486 u80 80) u104 104),(R (R Z6346 u16 16) u80 80),(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩,⟨Z3493,Z7254,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3811,(R (R (R Z7459 u16 16) u80 80) u99 99),(R u65 Z69 65)⟩,⟨Z1029,(R Z4884 u8 8),Z1029,Z1029⟩,⟨(R u45 Z1879 45),(R (R Z5585 u60 60) u124 124),(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R Z2679 u124 124),(R Z6610 u104 104),(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨Z294,(R (R (R Z4111 u60 60) u76 76) u124 124),(R Z7606 u104 104),Z294⟩,⟨(R u93 (R u91 Z1281 91) 93),(R (R (R Z5039 u60 60) u76 76) u124 124),(R u93 (R u91 Z1281 91) 93),(R u93 (R u91 Z1281 91) 93)⟩,⟨Z2187,(R (R (R Z5863 u56 56) u60 60) u124 124),Z2187,Z2187⟩,⟨Z2942,Z6829,Z2942,Z2942⟩⟩,⟨⟨(R Z508 u76 76),Z4443,(R Z508 u76 76),(R Z508 u76 76)⟩,⟨(R u91 Z1444 91),(R Z5204 u56 56),(R u91 Z1444 91),(R u91 Z1444 91)⟩,⟨Z2329,Z6182,Z2329,Z2329⟩,⟨(R (R Z3313 u124 124) u126 126),(R (R (R Z7073 u16 16) u80 80) u99 99),(R (R Z3313 u124 124) u126 126),(R (R Z3313 u124 124) u126 126)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R (R Z4747 u8 8) u56 56) u76 76),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R Z1653 u80 80) u88 88),Z5376,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u113 Z2514 113),Z6392,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3589,(R (R (R Z7298 u16 16) u80 80) u99 99),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3855,(R (R Z7476 u16 16) u80 80),(R u65 Z116 65)⟩,⟨Z1091,(R Z4923 u76 76),Z1091,Z1091⟩,⟨(R (R u103 (R Z2024 u99 99) 103) u104 104),Z5642,(R (R u103 (R Z2024 u99 99) 103) u104 104),(R (R u103 (R Z2024 u99 99) 103) u104 104)⟩,⟨Z2764,Z6656,Z2764,Z2764⟩⟩,⟨⟨(R u103 Z333 103),(R (R Z4178 u60 60) u124 124),(R Z7705 u104 104),(R u103 Z333 103)⟩,⟨Z1328,Z5072,Z1328,Z1328⟩,⟨(R Z2237 u99 99),(R Z5998 u104 104),(R Z2237 u99 99),(R Z2237 u99 99)⟩,⟨Z2999,(R Z6860 u104 104),Z2999,Z2999⟩⟩,⟨⟨(R Z560 u76 76),(R (R Z4544 u60 60) u124 124),(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u93 Z1493 93),(R Z5231 u56 56),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2383 45),(R Z6258 u99 99),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3340,(R Z7145 u104 104),Z3340,Z3340⟩⟩,⟨⟨Z925,(R Z4773 u8 8),Z925,Z925⟩,⟨Z1734,Z5426,Z1734,Z1734⟩,⟨(R u49 Z2530 49),Z6436,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3642,(R Z7372 u104 104),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3724,(R (R Z7418 u16 16) u80 80),(R u65 Z25 65)⟩,⟨Z985,(R (R (R Z4810 u8 8) u60 60) u124 124),Z985,Z985⟩,⟨Z1821,(R (R Z5477 u56 56) u102 102),Z1821,Z1821⟩,⟨(R u49 Z2587 49),Z6546,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R Z188 u76 76),(R (R Z3974 u8 8) u76 76),Z7498,(R Z188 u76 76)⟩,⟨Z1148,(R Z4973 u76 76),Z1148,Z1148⟩,⟨(R u109 Z2122 109),(R (R Z5751 u60 60) u124 124),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2820,(R (R Z6764 u16 16) u80 80),Z2820,Z2820⟩⟩,⟨⟨(R u1 Z408 1),(R Z4280 u102 102),Z7749,(R u1 Z408 1)⟩,⟨(R u91 Z1389 91),Z5126,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2273,Z6050,Z2273,Z2273⟩,⟨(R u62 (R Z3181 u61 61) 62),(R (R Z6942 u16 16) u80 80),(R u62 (R Z3181 u61 61) 62),(R u62 (R Z3181 u61 61) 62)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4620 u102 102),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1529 93),(R (R Z5300 u60 60) u124 124),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨Z2456,(R (R (R Z6320 u16 16) u80 80) u104 104),Z2456,Z2456⟩,⟨Z3454,Z7212,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3765,(R (R Z7447 u16 16) u80 80),(R u1 Z42 1)⟩,⟨Z1004,(R Z4854 u8 8),Z1004,Z1004⟩,⟨Z1837,(R Z5538 u56 56),Z1837,Z1837⟩,⟨(R (R Z2653 u56 56) u60 60),(R Z6586 u99 99),(R (R Z2653 u56 56) u60 60),(R (R Z2653 u56 56) u60 60)⟩⟩,⟨⟨Z255,(R Z4054 u76 76),Z7551,Z255⟩,⟨(R Z1197 u88 88),(R Z5007 u76 76),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2166,(R (R (R (R Z5811 u56 56) u60 60) u102 102) u124 124),Z2166,Z2166⟩,⟨(R Z2888 u88 88),(R (R Z6791 u16 16) u80 80),(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨Z476,(R Z4354 u56 56),(R Z7798 u104 104),Z476⟩,⟨(R u91 Z1408 91),(R (R Z5180 u60 60) u124 124),(R u91 Z1408 91),(R u91 Z1408 91)⟩,⟨(R u109 Z2316 109),Z6088,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3263,(R Z7004 u99 99),Z3263,Z3263⟩⟩,⟨⟨(R Z747 u16 16),(R (R (R Z4711 u56 56) u60 60) u124 124),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 (R u91 Z1591 91) 93),Z5330,(R u93 (R u91 Z1591 91) 93),(R u93 (R u91 Z1591 91) 93)⟩,⟨(R u49 Z2495 49),Z6358,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3500,(R Z7266 u104 104),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3820,(R (R (R Z7463 u16 16) u80 80) u104 104),(R u1 Z89 1)⟩,⟨(R Z1036 u88 88),(R (R (R Z4895 u8 8) u60 60) u124 124),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1925,(R Z5604 u56 56),Z1925,Z1925⟩,⟨(R u113 Z2708 113),(R Z6620 u104 104),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z298 u102 102),Z4125,Z7617,(R Z298 u102 102)⟩,⟨(R u93 (R u91 Z1293 91) 93),(R Z5046 u76 76),(R u93 (R u91 Z1293 91) 93),(R u93 (R u91 Z1293 91) 93)⟩,⟨Z2198,Z5956,Z2198,Z2198⟩,⟨(R u62 Z2963 62),(R Z6840 u104 104),(R u62 Z2963 62),(R u62 Z2963 62)⟩⟩,⟨⟨Z512,(R (R Z4460 u60 60) u124 124),Z512,Z512⟩,⟨(R u29 Z1473 29),Z5209,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2333 45),(R Z6202 u104 104),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3317,(R (R Z7080 u16 16) u80 80),Z3317,Z3317⟩⟩,⟨⟨Z883,(R Z4754 u8 8),Z883,Z883⟩,⟨(R (R Z1657 u80 80) u88 88),(R Z5385 u102 102),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u113 Z2518 113),Z6408,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3613,(R (R Z7302 u16 16) u80 80),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3866,(R (R Z7480 u16 16) u80 80),(R u65 Z128 65)⟩,⟨(R u24 Z1111 24),(R Z4936 u76 76),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R (R u103 (R Z2028 u99 99) 103) u104 104),(R (R Z5651 u60 60) u124 124),(R (R u103 (R Z2028 u99 99) 103) u104 104),(R (R u103 (R Z2028 u99 99) 103) u104 104)⟩,⟨(R Z2783 u102 102),Z6672,(R Z2783 u102 102),(R Z2783 u102 102)⟩⟩,⟨⟨Z340,Z4190,(R Z7711 u104 104),Z340⟩,⟨Z1344,Z5083,Z1344,Z1344⟩,⟨(R Z2241 u99 99),Z6008,(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨(R (R Z3022 u27 27) u60 60),Z6873,(R (R Z3022 u27 27) u60 60),(R (R Z3022 u27 27) u60 60)⟩⟩,⟨⟨Z573,(R Z4554 u102 102),Z573,Z573⟩,⟨(R u93 Z1497 93),(R Z5243 u56 56),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2395 45),Z6284,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3357,(R (R Z7173 u16 16) u80 80),Z3357,Z3357⟩⟩,⟨⟨Z930,(R Z4783 u8 8),Z930,Z930⟩,⟨Z1752,Z5433,Z1752,Z1752⟩,⟨(R u113 Z2550 113),Z6496,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3649,(R (R Z7401 u16 16) u80 80),Z3649,Z3649⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3690,(R (R Z7406 u16 16) u80 80),(R u1 Z6 1)⟩,⟨Z936,(R Z4789 u8 8),Z936,Z936⟩,⟨(R Z1761 u102 102),Z5442,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u113 Z2555 113),Z6510,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R Z163 u8 8),Z3876,(R (R Z7485 u16 16) u80 80),(R Z163 u8 8)⟩,⟨Z1131,(R (R (R Z4949 u60 60) u76 76) u124 124),Z1131,Z1131⟩,⟨(R (R (R Z2054 u8 8) u39 39) u56 56),(R (R (R Z5722 u60 60) u102 102) u124 124),(R (R (R Z2054 u8 8) u39 39) u56 56),(R (R (R Z2054 u8 8) u39 39) u56 56)⟩,⟨Z2802,Z6708,Z2802,Z2802⟩⟩,⟨⟨(R u103 Z345 103),Z4231,(R Z7734 u99 99),(R u103 Z345 103)⟩,⟨Z1349,Z5089,Z1349,Z1349⟩,⟨Z2247,Z6020,Z2247,Z2247⟩,⟨(R u91 Z3038 91),(R (R Z6917 u16 16) u80 80),(R u91 Z3038 91),(R u91 Z3038 91)⟩⟩,⟨⟨Z581,(R (R Z4580 u60 60) u124 124),Z581,Z581⟩,⟨(R u29 Z1502 29),Z5263,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2412 109),(R (R Z6298 u16 16) u80 80),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3385,(R (R Z7192 u16 16) u80 80),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3737,(R (R (R Z7435 u16 16) u80 80) u99 99),(R u65 Z30 65)⟩,⟨Z993,(R (R Z4822 u8 8) u56 56),Z993,Z993⟩,⟨Z1826,(R (R Z5496 u60 60) u124 124),Z1826,Z1826⟩,⟨(R u113 Z2602 113),Z6564,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R Z193 u76 76),(R Z4023 u8 8),Z7516,(R Z193 u76 76)⟩,⟨(R u24 Z1154 24),(R Z4981 u76 76),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z2150,Z5778,Z2150,Z2150⟩,⟨Z2828,(R (R Z6779 u16 16) u80 80),Z2828,Z2828⟩⟩,⟨⟨(R u65 Z441 65),Z4310,(R (R Z7770 u99 99) u104 104),(R u65 Z441 65)⟩,⟨(R u91 Z1394 91),(R Z5144 u56 56),(R u91 Z1394 91),(R u91 Z1394 91)⟩,⟨(R (R Z2293 u76 76) u124 124),Z6064,(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,⟨(R Z3234 u61 61),Z6948,(R Z3234 u61 61),(R Z3234 u61 61)⟩⟩,⟨⟨(R Z695 u16 16),Z4670,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u29 Z1555 29),(R Z5309 u56 56),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R Z2461 u16 16),(R (R Z6330 u16 16) u80 80),(R Z2461 u16 16),(R Z2461 u16 16)⟩,⟨Z3462,(R Z7239 u99 99),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3793,(R (R Z7452 u16 16) u80 80),(R u65 Z62 65)⟩,⟨Z1009,(R (R Z4864 u8 8) u56 56),Z1009,Z1009⟩,⟨Z1860,(R Z5558 u102 102),Z1860,Z1860⟩,⟨Z2667,(R Z6596 u99 99),Z2667,Z2667⟩⟩,⟨⟨Z275,(R Z4078 u76 76),Z7582,Z275⟩,⟨(R u24 Z1206 24),(R (R (R Z5018 u60 60) u76 76) u124 124),(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨Z2177,(R (R Z5844 u60 60) u124 124),Z2177,Z2177⟩,⟨(R u49 Z2895 49),Z6808,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z495,Z4378,(R Z7803 u104 104),Z495⟩,⟨Z1413,(R Z5189 u56 56),Z1413,Z1413⟩,⟨(R u109 Z2321 109),Z6126,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u62 Z3280 62),Z7021,(R u62 Z3280 62),(R u62 Z3280 62)⟩⟩,⟨⟨(R Z774 u80 80),(R (R Z4733 u8 8) u76 76),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1606,(R (R Z5349 u60 60) u124 124),Z1606,Z1606⟩,⟨(R u113 Z2507 113),(R Z6368 u99 99),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3531,Z7284,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3830,(R (R Z7468 u16 16) u80 80),(R u1 Z100 1)⟩,⟨(R Z1041 u88 88),(R Z4907 u76 76),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1937,(R (R Z5614 u60 60) u124 124),Z1937,Z1937⟩,⟨Z2731,Z6630,Z2731,Z2731⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),Z4148,Z7690,(R (R Z323 u8 8) u39 39)⟩,⟨Z1315,Z5057,Z1315,Z1315⟩,⟨Z2210,Z5976,Z2210,Z2210⟩,⟨Z2992,(R Z6849 u99 99),Z2992,Z2992⟩⟩,⟨⟨(R u91 Z550 91),Z4527,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u93 Z1486 93),(R (R Z5219 u60 60) u124 124),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2338 45),Z6220,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3327,(R Z7086 u99 99),Z3327,Z3327⟩⟩,⟨⟨Z907,(R Z4761 u8 8),Z907,Z907⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5402,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2523 49),(R Z6418 u104 104),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3620,Z7314,Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3707,(R (R Z7410 u16 16) u80 80),(R u1 Z18 1)⟩,⟨(R Z962 u27 27),(R (R (R Z4796 u8 8) u60 60) u124 124),(R Z962 u27 27),(R Z962 u27 27)⟩,⟨(R Z1786 u39 39),(R (R Z5461 u60 60) u124 124),(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨Z2574,Z6524,Z2574,Z2574⟩⟩,⟨⟨(R Z167 u8 8),Z3880,Z7490,(R Z167 u8 8)⟩,⟨Z1141,(R (R Z4957 u76 76) u102 102),Z1141,Z1141⟩,⟨(R u45 Z2084 45),Z5738,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R (R Z2811 u39 39) u56 56),(R Z6723 u104 104),(R (R Z2811 u39 39) u56 56),(R (R Z2811 u39 39) u56 56)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),(R (R Z4243 u60 60) u124 124),(R Z7742 u104 104),(R (R Z400 u80 80) u88 88)⟩,⟨Z1354,(R Z5111 u56 56),Z1354,Z1354⟩,⟨Z2255,Z6034,Z2255,Z2255⟩,⟨(R u91 Z3044 91),(R (R Z6935 u16 16) u80 80),(R u91 Z3044 91),(R u91 Z3044 91)⟩⟩,⟨⟨Z589,(R Z4602 u102 102),Z589,Z589⟩,⟨(R u29 Z1506 29),(R (R Z5274 u60 60) u124 124),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 (R u103 Z2422 103) 109),(R (R Z6310 u16 16) u80 80),(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨Z3424,(R (R Z7196 u16 16) u80 80),Z3424,Z3424⟩⟩⟩,⟨⟨⟨Z35,Z3756,(R (R Z7439 u16 16) u80 80),Z35⟩,⟨Z997,(R Z4831 u8 8),Z997,Z997⟩,⟨Z1830,(R Z5505 u56 56),Z1830,Z1830⟩,⟨(R u113 Z2614 113),(R (R Z6572 u99 99) u104 104),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4036 u8 8) u56 56),Z7524,(R u65 Z221 65)⟩,⟨Z1186,(R (R Z4987 u56 56) u76 76),Z1186,Z1186⟩,⟨Z2157,(R Z5796 u102 102),Z2157,Z2157⟩,⟨(R u103 Z2832 103),(R (R (R Z6784 u16 16) u80 80) u99 99),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z459,Z4329,(R (R Z7774 u99 99) u104 104),Z459⟩,⟨(R u91 Z1401 91),(R (R Z5154 u60 60) u124 124),(R u91 Z1401 91),(R u91 Z1401 91)⟩,⟨(R u45 Z2299 45),(R Z6072 u104 104),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3244,Z6982,Z3244,Z3244⟩⟩,⟨⟨(R Z719 u80 80),(R (R Z4683 u60 60) u124 124),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u29 Z1568 29),Z5317,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R (R Z2483 u80 80) u104 104),(R (R Z6340 u16 16) u80 80),(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩,⟨Z3488,(R Z7248 u99 99),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3799,(R (R (R Z7456 u16 16) u80 80) u99 99),(R u65 Z66 65)⟩,⟨Z1023,(R (R (R Z4872 u8 8) u56 56) u102 102),Z1023,Z1023⟩,⟨(R (R Z1867 u99 99) u104 104),Z5576,(R (R Z1867 u99 99) u104 104),(R (R Z1867 u99 99) u104 104)⟩,⟨(R Z2676 u124 124),(R Z6604 u104 104),(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨Z285,(R (R Z4106 u56 56) u76 76),(R (R Z7597 u99 99) u104 104),Z285⟩,⟨(R (R u24 (R Z1226 u8 8) 24) u56 56),(R (R (R (R Z5026 u60 60) u76 76) u102 102) u124 124),(R (R u24 (R Z1226 u8 8) 24) u56 56),(R (R u24 (R Z1226 u8 8) 24) u56 56)⟩,⟨Z2184,(R (R (R Z5857 u56 56) u60 60) u124 124),Z2184,Z2184⟩,⟨(R u113 Z2921 113),Z6813,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z505,(R Z4433 u102 102),Z7834,Z505⟩,⟨Z1430,Z5197,Z1430,Z1430⟩,⟨(R u109 Z2325 109),(R (R Z6176 u16 16) u80 80),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3310,(R (R Z7069 u16 16) u80 80),Z3310,Z3310⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4738 u8 8) u76 76),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1629 u16 16),(R (R Z5370 u60 60) u124 124),(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨(R u113 Z2511 113),Z6382,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3553,(R (R Z7294 u16 16) u80 80),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3850,(R (R Z7472 u16 16) u80 80),(R u1 Z104 1)⟩,⟨(R u93 Z1077 93),(R Z4915 u76 76),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1949,(R (R Z5635 u60 60) u124 124),Z1949,Z1949⟩,⟨(R u62 Z2751 62),Z6649,(R u62 Z2751 62),(R u62 Z2751 62)⟩⟩,⟨⟨(R u103 Z330 103),Z4167,(R Z7698 u99 99),(R u103 Z330 103)⟩,⟨Z1322,Z5068,Z1322,Z1322⟩,⟨Z2222,Z5990,Z2222,Z2222⟩,⟨(R Z2996 u124 124),(R Z6857 u104 104),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z556,(R Z4540 u56 56),Z556,Z556⟩,⟨(R u93 Z1490 93),(R Z5226 u102 102),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2362 109),(R (R Z6234 u16 16) u80 80),(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3334,(R Z7120 u104 104),Z3334,Z3334⟩⟩,⟨⟨Z922,(R Z4769 u8 8),Z922,Z922⟩,⟨Z1712,(R (R Z5409 u60 60) u124 124),Z1712,Z1712⟩,⟨(R u49 Z2527 49),Z6428,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3637,(R (R Z7362 u99 99) u104 104),Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3716,(R (R (R Z7415 u16 16) u80 80) u104 104),(R u65 Z22 65)⟩,⟨(R u91 Z970 91),(R Z4803 u8 8),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1818,(R (R Z5470 u60 60) u124 124),Z1818,Z1818⟩,⟨(R u49 Z2578 49),(R Z6538 u104 104),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z180,Z3885,Z7495,Z180⟩,⟨(R Z1145 u88 88),(R Z4965 u76 76),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u109 Z2115 109),(R (R Z5744 u60 60) u124 124),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2817,(R Z6755 u99 99),Z2817,Z2817⟩⟩,⟨⟨(R (R (R Z404 u80 80) u88 88) u104 104),Z4254,(R Z7746 u104 104),(R (R (R Z404 u80 80) u88 88) u104 104)⟩,⟨Z1358,(R Z5118 u102 102),Z1358,Z1358⟩,⟨(R Z2267 u60 60),(R (R Z6044 u16 16) u80 80),(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z6939 u16 16) u80 80),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R (R Z4610 u60 60) u102 102) u124 124),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u62 (R u29 Z1510 29) 62),(R (R Z5295 u60 60) u124 124),(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨Z2440,(R (R (R Z6316 u16 16) u80 80) u99 99),Z2440,Z2440⟩,⟨Z3434,(R (R Z7200 u16 16) u80 80),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3762,(R (R (R Z7444 u16 16) u80 80) u99 99),(R u1 Z39 1)⟩,⟨(R u24 Z1001 24),(R Z4837 u8 8),(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨Z1834,Z5520,Z1834,Z1834⟩,⟨(R (R Z2650 u56 56) u60 60),(R Z6580 u99 99),(R (R Z2650 u56 56) u60 60),(R (R Z2650 u56 56) u60 60)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4048 u8 8),Z7546,(R u65 Z233 65)⟩,⟨Z1193,(R (R Z5003 u76 76) u102 102),Z1193,Z1193⟩,⟨Z2162,(R (R (R Z5804 u60 60) u102 102) u124 124),Z2162,Z2162⟩,⟨Z2868,(R (R Z6788 u16 16) u80 80),Z2868,Z2868⟩⟩,⟨⟨Z471,(R Z4336 u102 102),(R Z7782 u99 99),Z471⟩,⟨(R u91 Z1405 91),(R Z5174 u56 56),(R u91 Z1405 91),(R u91 Z1405 91)⟩,⟨(R u109 Z2313 109),Z6082,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3259,Z6994,Z3259,Z3259⟩⟩,⟨⟨Z724,(R (R Z4699 u60 60) u124 124),Z724,Z724⟩,⟨(R u93 Z1582 93),(R Z5323 u56 56),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R (R Z2487 u80 80) u104 104),(R (R Z6348 u16 16) u80 80),(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩,⟨Z3495,(R (R Z7257 u99 99) u104 104),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3813,(R (R (R Z7460 u16 16) u80 80) u99 99),(R u65 Z70 65)⟩,⟨Z1030,(R (R (R Z4886 u8 8) u60 60) u124 124),Z1030,Z1030⟩,⟨(R u45 Z1880 45),Z5601,(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R Z2680 u124 124),(R Z6612 u104 104),(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨(R Z295 u102 102),(R (R (R Z4112 u60 60) u76 76) u124 124),(R Z7608 u104 104),(R Z295 u102 102)⟩,⟨(R u93 Z1286 93),(R Z5041 u76 76),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2188,(R (R Z5867 u60 60) u124 124),Z2188,Z2188⟩,⟨Z2946,(R Z6830 u99 99),Z2946,Z2946⟩⟩,⟨⟨(R Z509 u76 76),(R (R Z4457 u60 60) u124 124),(R Z509 u76 76),(R Z509 u76 76)⟩,⟨Z1450,(R (R Z5205 u60 60) u124 124),Z1450,Z1450⟩,⟨(R u45 Z2330 45),Z6184,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R Z3314 u126 126),(R (R Z7076 u16 16) u80 80),(R Z3314 u126 126),(R Z3314 u126 126)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R (R (R Z4748 u8 8) u60 60) u76 76) u124 124),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1654 u88 88),(R Z5378 u56 56),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2515 113),Z6396,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3591,(R (R (R Z7299 u16 16) u80 80) u104 104),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3856,(R (R Z7477 u16 16) u80 80),(R u65 Z117 65)⟩,⟨Z1095,(R Z4926 u76 76),Z1095,Z1095⟩,⟨(R (R u103 (R Z2025 u99 99) 103) u104 104),(R (R Z5644 u60 60) u124 124),(R (R u103 (R Z2025 u99 99) 103) u104 104),(R (R u103 (R Z2025 u99 99) 103) u104 104)⟩,⟨Z2773,Z6660,Z2773,Z2773⟩⟩,⟨⟨Z334,(R (R Z4179 u60 60) u124 124),(R Z7706 u104 104),Z334⟩,⟨Z1330,Z5075,Z1330,Z1330⟩,⟨Z2238,(R Z6000 u104 104),Z2238,Z2238⟩,⟨Z3011,(R Z6861 u104 104),Z3011,Z3011⟩⟩,⟨⟨Z567,Z4551,Z567,Z567⟩,⟨(R u93 Z1494 93),(R (R Z5232 u60 60) u124 124),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2385 45),(R Z6262 u104 104),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3351,(R Z7148 u104 104),Z3351,Z3351⟩⟩,⟨⟨Z926,(R Z4779 u8 8),Z926,Z926⟩,⟨Z1735,(R (R Z5428 u60 60) u124 124),Z1735,Z1735⟩,⟨(R u49 Z2531 49),Z6438,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3644,(R Z7375 u104 104),Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3725,(R (R Z7419 u16 16) u80 80),(R u65 Z26 65)⟩,⟨Z989,(R Z4812 u8 8),Z989,Z989⟩,⟨Z1822,(R (R (R Z5478 u60 60) u102 102) u124 124),Z1822,Z1822⟩,⟨(R u49 Z2588 49),Z6548,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R Z189 u76 76),(R Z3990 u8 8),Z7499,(R Z189 u76 76)⟩,⟨(R u24 Z1149 24),(R (R Z4975 u56 56) u76 76),(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨(R u109 Z2128 109),(R (R Z5757 u56 56) u102 102),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u103 Z2821 103),Z6766,(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨(R u1 Z415 1),Z4288,Z7750,(R u1 Z415 1)⟩,⟨(R u91 Z1390 91),(R Z5139 u102 102),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2279,Z6052,Z2279,Z2279⟩,⟨(R u62 (R Z3182 u61 61) 62),(R (R Z6943 u16 16) u80 80),(R u62 (R Z3182 u61 61) 62),(R u62 (R Z3182 u61 61) 62)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4658 u56 56),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1531 93),Z5302,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R Z2457 u16 16),(R (R Z6322 u16 16) u80 80),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3455,Z7217,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3767,(R (R Z7448 u16 16) u80 80),(R u1 Z43 1)⟩,⟨Z1005,(R (R Z4855 u8 8) u56 56),Z1005,Z1005⟩,⟨Z1838,(R (R Z5539 u60 60) u124 124),Z1838,Z1838⟩,⟨(R (R Z2654 u56 56) u60 60),(R Z6588 u99 99),(R (R Z2654 u56 56) u60 60),(R (R Z2654 u56 56) u60 60)⟩⟩,⟨⟨Z256,(R Z4060 u76 76),Z7552,Z256⟩,⟨(R Z1198 u88 88),(R (R (R Z5009 u60 60) u76 76) u124 124),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2173,(R (R (R Z5815 u60 60) u102 102) u124 124),Z2173,Z2173⟩,⟨(R (R Z2889 u88 88) u104 104),(R (R Z6792 u16 16) u80 80),(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨Z478,(R (R Z4358 u60 60) u124 124),(R Z7799 u104 104),Z478⟩,⟨(R u91 Z1409 91),Z5182,(R u91 Z1409 91),(R u91 Z1409 91)⟩,⟨(R u109 Z2317 109),Z6092,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3264,(R Z7009 u104 104),Z3264,Z3264⟩⟩,⟨⟨(R Z748 u16 16),(R (R (R Z4712 u56 56) u60 60) u124 124),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 (R u91 Z1592 91) 93),Z5335,(R u93 (R u91 Z1592 91) 93),(R u93 (R u91 Z1592 91) 93)⟩,⟨(R u49 Z2496 49),Z6360,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3501,(R Z7267 u104 104),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3821,(R (R (R Z7464 u16 16) u80 80) u104 104),(R u1 Z90 1)⟩,⟨(R Z1037 u88 88),(R Z4897 u8 8),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1928,(R (R Z5605 u60 60) u124 124),Z1928,Z1928⟩,⟨(R u113 Z2713 113),(R Z6622 u104 104),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R Z299 u102 102),Z4128,Z7618,(R Z299 u102 102)⟩,⟨(R u93 Z1299 93),(R (R Z5047 u56 56) u76 76),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2199,Z5958,Z2199,Z2199⟩,⟨(R u62 Z2964 62),Z6841,(R u62 Z2964 62),(R u62 Z2964 62)⟩⟩,⟨⟨Z513,Z4466,Z513,Z513⟩,⟨(R u29 Z1477 29),Z5211,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2334 45),(R Z6204 u104 104),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3318,(R (R Z7081 u16 16) u80 80),Z3318,Z3318⟩⟩,⟨⟨Z894,(R Z4755 u8 8),Z894,Z894⟩,⟨(R (R Z1658 u80 80) u88 88),(R (R Z5386 u56 56) u102 102),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u113 Z2519 113),Z6410,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3614,(R (R Z7305 u16 16) u80 80),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R Z139 u99 99),Z3868,(R (R Z7481 u16 16) u80 80),(R Z139 u99 99)⟩,⟨Z1114,(R Z4939 u76 76),Z1114,Z1114⟩,⟨(R u103 (R Z2029 u99 99) 103),(R (R Z5714 u60 60) u124 124),(R u103 (R Z2029 u99 99) 103),(R u103 (R Z2029 u99 99) 103)⟩,⟨(R (R Z2784 u102 102) u126 126),Z6676,(R (R Z2784 u102 102) u126 126),(R (R Z2784 u102 102) u126 126)⟩⟩,⟨⟨(R u103 Z341 103),Z4192,Z7717,(R u103 Z341 103)⟩,⟨Z1345,(R Z5084 u56 56),Z1345,Z1345⟩,⟨Z2242,Z6010,Z2242,Z2242⟩,⟨(R (R Z3023 u27 27) u60 60),(R (R Z6902 u16 16) u80 80),(R (R Z3023 u27 27) u60 60),(R (R Z3023 u27 27) u60 60)⟩⟩,⟨⟨Z574,(R Z4556 u102 102),Z574,Z574⟩,⟨(R u93 Z1498 93),(R (R Z5244 u60 60) u124 124),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2398 45),Z6292,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3359,(R Z7180 u104 104),Z3359,Z3359⟩⟩,⟨⟨Z931,(R Z4784 u8 8),Z931,Z931⟩,⟨Z1753,(R Z5434 u102 102),Z1753,Z1753⟩,⟨(R u113 Z2551 113),(R Z6498 u99 99),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3651,(R (R (R Z7402 u16 16) u80 80) u99 99),Z3651,Z3651⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3691,(R (R Z7407 u16 16) u80 80),(R u1 Z8 1)⟩,⟨Z955,(R (R Z4790 u8 8) u102 102),Z955,Z955⟩,⟨Z1762,Z5458,Z1762,Z1762⟩,⟨(R u113 Z2556 113),Z6512,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R Z164 u8 8),Z3877,(R (R Z7486 u16 16) u80 80),(R Z164 u8 8)⟩,⟨Z1138,(R Z4951 u76 76),Z1138,Z1138⟩,⟨(R (R (R Z2055 u8 8) u39 39) u56 56),Z5732,(R (R (R Z2055 u8 8) u39 39) u56 56),(R (R (R Z2055 u8 8) u39 39) u56 56)⟩,⟨Z2805,Z6712,Z2805,Z2805⟩⟩,⟨⟨(R u103 Z346 103),Z4232,(R Z7738 u99 99),(R u103 Z346 103)⟩,⟨Z1350,Z5091,Z1350,Z1350⟩,⟨Z2249,Z6024,Z2249,Z2249⟩,⟨(R u91 Z3041 91),Z6918,(R u91 Z3041 91),(R u91 Z3041 91)⟩⟩,⟨⟨Z585,(R Z4594 u102 102),Z585,Z585⟩,⟨(R u29 Z1503 29),(R Z5264 u56 56),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R (R Z6300 u16 16) u80 80),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3390,(R (R (R Z7193 u16 16) u80 80) u99 99),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3738,(R (R (R Z7436 u16 16) u80 80) u104 104),(R u65 Z31 65)⟩,⟨(R u24 Z994 24),(R (R (R Z4823 u8 8) u60 60) u124 124),(R u24 Z994 24),(R u24 Z994 24)⟩,⟨Z1827,(R Z5499 u56 56),Z1827,Z1827⟩,⟨(R u113 Z2603 113),Z6566,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z194,(R Z4028 u8 8),Z7517,Z194⟩,⟨(R u24 Z1155 24),(R (R Z4982 u76 76) u102 102),(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z2151,(R (R Z5780 u60 60) u124 124),Z2151,Z2151⟩,⟨(R u103 Z2829 103),(R (R Z6780 u16 16) u80 80),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R u65 Z446 65),Z4318,(R (R Z7771 u99 99) u104 104),(R u65 Z446 65)⟩,⟨(R u91 Z1395 91),(R (R Z5145 u60 60) u124 124),(R u91 Z1395 91),(R u91 Z1395 91)⟩,⟨(R (R Z2294 u76 76) u124 124),(R Z6066 u99 99),(R (R Z2294 u76 76) u124 124),(R (R Z2294 u76 76) u124 124)⟩,⟨(R Z3235 u61 61),Z6949,(R Z3235 u61 61),(R Z3235 u61 61)⟩⟩,⟨⟨Z696,Z4671,Z696,Z696⟩,⟨(R u29 Z1556 29),(R (R Z5311 u60 60) u124 124),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨Z2467,(R (R Z6332 u16 16) u80 80),Z2467,Z2467⟩,⟨Z3463,(R Z7240 u104 104),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3794,(R (R (R (R Z7453 u16 16) u80 80) u99 99) u104 104),(R u65 Z63 65)⟩,⟨Z1017,(R (R (R Z4865 u8 8) u60 60) u124 124),Z1017,Z1017⟩,⟨Z1864,Z5566,Z1864,Z1864⟩,⟨Z2670,(R Z6598 u99 99),Z2670,Z2670⟩⟩,⟨⟨Z276,(R (R Z4087 u76 76) u102 102),Z7583,Z276⟩,⟨(R u24 Z1212 24),(R Z5020 u76 76),(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨Z2178,(R (R (R Z5847 u56 56) u60 60) u124 124),Z2178,Z2178⟩,⟨(R u49 Z2901 49),(R Z6809 u99 99),(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨Z502,Z4402,(R Z7805 u104 104),Z502⟩,⟨Z1424,(R (R Z5191 u60 60) u124 124),Z1424,Z1424⟩,⟨(R u109 Z2322 109),(R Z6134 u99 99),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3298,Z7028,Z3298,Z3298⟩⟩,⟨⟨Z776,(R (R Z4735 u8 8) u76 76),Z776,Z776⟩,⟨(R u24 Z1611 24),(R Z5364 u102 102),(R u24 Z1611 24),(R u24 Z1611 24)⟩,⟨(R u113 Z2508 113),Z6376,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3545,Z7290,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3842,(R (R Z7469 u16 16) u80 80),(R u1 Z101 1)⟩,⟨(R u29 Z1044 29),(R Z4908 u76 76),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1940,(R Z5618 u102 102),Z1940,Z1940⟩,⟨Z2734,Z6636,Z2734,Z2734⟩⟩,⟨⟨(R (R Z325 u8 8) u39 39),Z4152,Z7692,(R (R Z325 u8 8) u39 39)⟩,⟨Z1316,Z5058,Z1316,Z1316⟩,⟨Z2211,Z5978,Z2211,Z2211⟩,⟨(R (R Z2993 u124 124) u126 126),(R Z6850 u99 99),(R (R Z2993 u124 124) u126 126),(R (R Z2993 u124 124) u126 126)⟩⟩,⟨⟨Z551,Z4531,Z551,Z551⟩,⟨(R u93 Z1487 93),Z5221,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u62 (R u45 Z2339 45) 62),Z6224,(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩,⟨Z3328,Z7089,Z3328,Z3328⟩⟩,⟨⟨Z908,(R (R (R Z4765 u8 8) u60 60) u124 124),Z908,Z908⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5405 u60 60) u124 124),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2524 49),(R Z6420 u104 104),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3632,Z7317,Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3708,(R (R Z7412 u16 16) u80 80),(R u65 Z19 65)⟩,⟨(R u91 Z967 91),(R Z4798 u8 8),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R Z1787 u39 39),Z5463,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2575,Z6532,Z2575,Z2575⟩⟩,⟨⟨Z173,Z3881,Z7491,Z173⟩,⟨(R Z1142 u88 88),(R Z4960 u76 76),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u45 Z2095 45),(R Z5739 u56 56),(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨(R (R Z2812 u39 39) u56 56),(R (R Z6749 u16 16) u80 80),(R (R Z2812 u39 39) u56 56),(R (R Z2812 u39 39) u56 56)⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),(R (R Z4244 u60 60) u124 124),(R Z7743 u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨Z1355,(R (R Z5112 u60 60) u124 124),Z1355,Z1355⟩,⟨Z2257,Z6036,Z2257,Z2257⟩,⟨(R u91 Z3045 91),(R (R Z6936 u16 16) u80 80),(R u91 Z3045 91),(R u91 Z3045 91)⟩⟩,⟨⟨(R Z590 u16 16),(R Z4604 u102 102),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u62 (R u29 Z1507 29) 62),(R (R Z5281 u56 56) u102 102),(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u109 (R u103 Z2423 103) 109),(R (R Z6312 u16 16) u80 80),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3427,(R (R Z7197 u16 16) u80 80),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3758,(R (R Z7441 u16 16) u80 80),(R u1 Z36 1)⟩,⟨Z998,(R Z4833 u8 8),Z998,Z998⟩,⟨Z1831,(R (R Z5507 u60 60) u124 124),Z1831,Z1831⟩,⟨(R u113 Z2616 113),(R Z6574 u99 99),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u65 Z226 65),(R (R (R Z4038 u8 8) u60 60) u124 124),Z7526,(R u65 Z226 65)⟩,⟨Z1187,(R (R (R Z4988 u60 60) u76 76) u124 124),Z1187,Z1187⟩,⟨Z2158,(R (R Z5798 u56 56) u102 102),Z2158,Z2158⟩,⟨(R u103 Z2833 103),(R (R (R Z6785 u16 16) u80 80) u104 104),(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨Z460,Z4330,(R (R Z7775 u99 99) u104 104),Z460⟩,⟨(R u91 Z1402 91),(R Z5158 u102 102),(R u91 Z1402 91),(R u91 Z1402 91)⟩,⟨(R u45 Z2302 45),Z6074,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3246,(R Z6984 u104 104),Z3246,Z3246⟩⟩,⟨⟨(R Z720 u80 80),(R (R Z4684 u60 60) u124 124),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u29 Z1569 29),(R Z5318 u102 102),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R Z2484 u80 80),(R (R Z6342 u16 16) u80 80),(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3489,(R Z7249 u104 104),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3800,(R (R (R Z7457 u16 16) u80 80) u99 99),(R u65 Z67 65)⟩,⟨Z1024,(R (R (R (R Z4873 u8 8) u60 60) u102 102) u124 124),Z1024,Z1024⟩,⟨(R (R Z1869 u99 99) u104 104),(R (R Z5578 u60 60) u124 124),(R (R Z1869 u99 99) u104 104),(R (R Z1869 u99 99) u104 104)⟩,⟨Z2677,(R Z6606 u104 104),Z2677,Z2677⟩⟩,⟨⟨Z287,(R (R (R Z4109 u60 60) u76 76) u124 124),(R Z7601 u99 99),Z287⟩,⟨(R (R u24 (R Z1227 u8 8) 24) u56 56),(R (R Z5028 u76 76) u102 102),(R (R u24 (R Z1227 u8 8) 24) u56 56),(R (R u24 (R Z1227 u8 8) 24) u56 56)⟩,⟨Z2185,(R Z5859 u56 56),Z2185,Z2185⟩,⟨(R u113 Z2933 113),Z6815,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R Z506 u76 76),(R Z4436 u102 102),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u91 Z1440 91),Z5198,(R u91 Z1440 91),(R u91 Z1440 91)⟩,⟨(R u109 Z2326 109),Z6178,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R (R Z3311 u124 124) u126 126),(R (R Z7071 u16 16) u80 80),(R (R Z3311 u124 124) u126 126),(R (R Z3311 u124 124) u126 126)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4741 u8 8) u76 76),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1639,(R Z5373 u102 102),Z1639,Z1639⟩,⟨(R u113 Z2512 113),Z6384,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3555,(R (R Z7296 u16 16) u80 80),Z3555,Z3555⟩⟩⟩,⟨⟨⟨Z113,Z3852,(R (R Z7473 u16 16) u80 80),Z113⟩,⟨(R u93 Z1082 93),(R (R (R Z4918 u60 60) u76 76) u124 124),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u103 Z2019 103),(R Z5639 u56 56),(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R u62 Z2754 62),Z6652,(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨Z331,Z4168,(R Z7700 u99 99),Z331⟩,⟨Z1323,(R Z5069 u56 56),Z1323,Z1323⟩,⟨Z2225,Z5992,Z2225,Z2225⟩,⟨(R Z2997 u126 126),(R Z6858 u104 104),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨(R u91 Z557 91),(R (R Z4542 u60 60) u124 124),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u93 Z1491 93),Z5229,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R (R Z2381 u102 102) u126 126),(R (R Z6236 u16 16) u80 80),(R (R Z2381 u102 102) u126 126),(R (R Z2381 u102 102) u126 126)⟩,⟨Z3337,Z7123,Z3337,Z3337⟩⟩,⟨⟨Z923,(R Z4770 u8 8),Z923,Z923⟩,⟨Z1723,(R (R (R Z5412 u56 56) u60 60) u124 124),Z1723,Z1723⟩,⟨(R u49 Z2528 49),Z6430,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3639,(R Z7370 u104 104),Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3718,(R (R Z7416 u16 16) u80 80),(R u65 Z23 65)⟩,⟨(R u91 Z979 91),(R (R Z4804 u8 8) u102 102),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1819,Z5472,Z1819,Z1819⟩,⟨(R u49 Z2579 49),(R Z6540 u104 104),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z183,Z3886,Z7496,Z183⟩,⟨Z1146,(R Z4968 u76 76),Z1146,Z1146⟩,⟨(R u109 Z2116 109),(R (R (R Z5747 u56 56) u60 60) u124 124),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2818,(R Z6756 u104 104),Z2818,Z2818⟩⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),Z4256,(R Z7747 u104 104),(R (R (R Z405 u80 80) u88 88) u104 104)⟩,⟨Z1359,Z5121,Z1359,Z1359⟩,⟨Z2269,Z6046,Z2269,Z2269⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z6940 u16 16) u80 80),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R (R Z4611 u60 60) u102 102) u124 124),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1527 93),Z5297,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨Z2446,(R (R (R Z6317 u16 16) u80 80) u104 104),Z2446,Z2446⟩,⟨Z3451,(R (R Z7201 u16 16) u80 80),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3763,(R (R (R Z7445 u16 16) u80 80) u104 104),(R u1 Z40 1)⟩,⟨(R u24 Z1002 24),(R Z4849 u8 8),(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨Z1835,Z5535,Z1835,Z1835⟩,⟨(R Z2651 u56 56),(R Z6582 u99 99),(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨Z244,(R Z4050 u76 76),Z7547,Z244⟩,⟨(R Z1195 u88 88),(R Z5005 u76 76),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2164,(R (R Z5807 u56 56) u102 102),Z2164,Z2164⟩,⟨Z2871,(R (R Z6789 u16 16) u80 80),Z2871,Z2871⟩⟩,⟨⟨Z472,Z4342,(R Z7788 u99 99),Z472⟩,⟨(R u91 Z1406 91),(R (R Z5175 u60 60) u124 124),(R u91 Z1406 91),(R u91 Z1406 91)⟩,⟨(R u109 Z2314 109),Z6084,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3260,Z6996,Z3260,Z3260⟩⟩,⟨⟨(R Z745 u16 16),(R (R Z4700 u60 60) u124 124),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u93 Z1583 93),(R (R Z5324 u60 60) u124 124),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2490 49),Z6350,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3496,(R Z7262 u99 99),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3816,(R (R (R Z7461 u16 16) u80 80) u104 104),(R u65 Z71 65)⟩,⟨Z1031,(R Z4888 u8 8),Z1031,Z1031⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5602,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2681,(R Z6616 u104 104),Z2681,Z2681⟩⟩,⟨⟨(R Z296 u102 102),(R Z4118 u76 76),(R Z7610 u104 104),(R Z296 u102 102)⟩,⟨(R u93 Z1287 93),(R (R Z5043 u56 56) u76 76),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2189,(R (R (R Z5870 u56 56) u60 60) u124 124),Z2189,Z2189⟩,⟨(R u62 Z2952 62),(R Z6831 u104 104),(R u62 Z2952 62),(R u62 Z2952 62)⟩⟩,⟨⟨Z510,(R (R Z4458 u60 60) u124 124),Z510,Z510⟩,⟨(R (R Z1465 u76 76) u124 124),Z5207,(R (R Z1465 u76 76) u124 124),(R (R Z1465 u76 76) u124 124)⟩,⟨(R u45 Z2331 45),Z6192,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R Z3315 u124 124),(R (R Z7077 u16 16) u80 80),(R Z3315 u124 124),(R Z3315 u124 124)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4750 u8 8) u76 76),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1655 u80 80),(R (R Z5379 u60 60) u124 124),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2516 113),Z6400,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3595,(R (R Z7300 u16 16) u80 80),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3857,(R (R Z7478 u16 16) u80 80),(R u65 Z125 65)⟩,⟨(R u24 Z1107 24),(R (R Z4933 u56 56) u76 76),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R (R u103 (R Z2026 u99 99) 103) u104 104),(R (R (R Z5647 u56 56) u60 60) u124 124),(R (R u103 (R Z2026 u99 99) 103) u104 104),(R (R u103 (R Z2026 u99 99) 103) u104 104)⟩,⟨(R (R Z2781 u102 102) u126 126),Z6662,(R (R Z2781 u102 102) u126 126),(R (R Z2781 u102 102) u126 126)⟩⟩,⟨⟨(R u103 Z335 103),(R (R Z4180 u60 60) u124 124),(R Z7707 u104 104),(R u103 Z335 103)⟩,⟨Z1335,Z5077,Z1335,Z1335⟩,⟨(R Z2239 u99 99),Z6004,(R Z2239 u99 99),(R Z2239 u99 99)⟩,⟨Z3016,(R Z6862 u104 104),Z3016,Z3016⟩⟩,⟨⟨Z568,Z4552,Z568,Z568⟩,⟨(R u93 Z1495 93),Z5234,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2386 45),(R Z6264 u104 104),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3352,Z7158,Z3352,Z3352⟩⟩,⟨⟨Z927,(R (R Z4780 u8 8) u56 56),Z927,Z927⟩,⟨Z1736,Z5430,Z1736,Z1736⟩,⟨(R u49 Z2532 49),Z6448,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3645,(R (R Z7398 u16 16) u80 80),Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3729,(R (R Z7421 u16 16) u80 80),(R u65 Z27 65)⟩,⟨(R u24 Z990 24),(R Z4815 u8 8),(R u24 Z990 24),(R u24 Z990 24)⟩,⟨Z1823,(R Z5490 u56 56),Z1823,Z1823⟩,⟨(R u49 Z2589 49),Z6550,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z190,(R Z3994 u8 8),Z7500,Z190⟩,⟨(R u24 Z1151 24),(R (R (R Z4976 u60 60) u76 76) u124 124),(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨Z2133,(R (R (R Z5758 u60 60) u102 102) u124 124),Z2133,Z2133⟩,⟨Z2822,(R Z6770 u99 99),Z2822,Z2822⟩⟩,⟨⟨(R u1 Z420 1),Z4292,Z7753,(R u1 Z420 1)⟩,⟨(R u91 Z1391 91),Z5141,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R Z2289 u124 124),Z6058,(R Z2289 u124 124),(R Z2289 u124 124)⟩,⟨(R u62 (R Z3183 u61 61) 62),(R (R Z6944 u16 16) u80 80),(R u62 (R Z3183 u61 61) 62),(R u62 (R Z3183 u61 61) 62)⟩⟩,⟨⟨Z671,(R (R Z4662 u60 60) u124 124),Z671,Z671⟩,⟨(R u93 Z1532 93),(R (R Z5304 u60 60) u124 124),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R Z2458 u16 16),(R (R Z6324 u16 16) u80 80),(R Z2458 u16 16),(R Z2458 u16 16)⟩,⟨Z3456,(R Z7219 u104 104),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3769,(R (R Z7449 u16 16) u80 80),(R u1 Z44 1)⟩,⟨(R u24 Z1006 24),(R (R (R Z4856 u8 8) u60 60) u124 124),(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨Z1840,Z5541,Z1840,Z1840⟩,⟨Z2660,(R Z6590 u99 99),Z2660,Z2660⟩⟩,⟨⟨Z265,(R Z4065 u76 76),Z7556,Z265⟩,⟨(R Z1199 u88 88),(R Z5011 u76 76),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2174,(R Z5839 u56 56),Z2174,Z2174⟩,⟨(R (R Z2890 u88 88) u104 104),Z6799,(R (R Z2890 u88 88) u104 104),(R (R Z2890 u88 88) u104 104)⟩⟩,⟨⟨Z483,(R (R Z4359 u60 60) u124 124),(R Z7800 u104 104),Z483⟩,⟨(R u91 Z1410 91),(R (R Z5184 u60 60) u124 124),(R u91 Z1410 91),(R u91 Z1410 91)⟩,⟨(R u109 Z2318 109),Z6096,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u62 Z3267 62),(R Z7011 u104 104),(R u62 Z3267 62),(R u62 Z3267 62)⟩⟩,⟨⟨(R Z771 u80 80),(R (R Z4726 u60 60) u124 124),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u93 Z1593 93),Z5339,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2499 49),Z6362,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3503,(R Z7269 u104 104),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3823,(R (R (R Z7465 u16 16) u80 80) u104 104),(R u1 Z91 1)⟩,⟨(R Z1038 u88 88),(R (R (R (R Z4898 u8 8) u56 56) u60 60) u124 124),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1931,Z5607,Z1931,Z1931⟩,⟨(R u113 Z2714 113),(R Z6624 u104 104),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z300,Z4134,Z7622,Z300⟩,⟨Z1307,(R (R (R Z5048 u60 60) u76 76) u124 124),Z1307,Z1307⟩,⟨Z2204,(R (R Z5970 u16 16) u80 80),Z2204,Z2204⟩,⟨(R u62 Z2965 62),Z6842,(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨Z517,Z4467,Z517,Z517⟩,⟨(R (R u29 Z1483 29) u61 61),Z5212,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u62 (R u45 Z2335 45) 62),Z6210,(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,⟨Z3319,Z7082,Z3319,Z3319⟩⟩,⟨⟨Z904,(R Z4757 u8 8),Z904,Z904⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R (R Z5387 u60 60) u102 102) u124 124),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2520 113),Z6412,(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3615,(R (R Z7306 u16 16) u80 80),Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z141,Z3873,(R (R Z7482 u16 16) u80 80),Z141⟩,⟨Z1120,(R Z4942 u76 76),Z1120,Z1120⟩,⟨Z2041,(R Z5718 u102 102),Z2041,Z2041⟩,⟨(R (R Z2785 u102 102) u126 126),Z6680,(R (R Z2785 u102 102) u126 126),(R (R Z2785 u102 102) u126 126)⟩⟩,⟨⟨(R u103 Z342 103),Z4212,Z7718,(R u103 Z342 103)⟩,⟨Z1346,(R (R Z5085 u60 60) u124 124),Z1346,Z1346⟩,⟨Z2243,Z6012,Z2243,Z2243⟩,⟨(R (R Z3024 u27 27) u60 60),(R Z6908 u99 99),(R (R Z3024 u27 27) u60 60),(R (R Z3024 u27 27) u60 60)⟩⟩,⟨⟨Z575,Z4563,Z575,Z575⟩,⟨(R u93 Z1499 93),Z5246,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2409 109),(R (R Z6293 u16 16) u80 80),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3373,(R (R Z7188 u16 16) u80 80),Z3373,Z3373⟩⟩,⟨⟨Z932,(R Z4785 u8 8),Z932,Z932⟩,⟨Z1758,Z5436,Z1758,Z1758⟩,⟨(R u113 Z2552 113),(R Z6502 u104 104),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3652,(R (R (R Z7403 u16 16) u80 80) u104 104),Z3652,Z3652⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35812 ok35812)
