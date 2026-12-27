import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H4_R1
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
private def s33609 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3244399) (lf 828753594659766310) (lf 57349)) (node (lf 61026184060971) (lf 1143993478645710864) (lf 61026184060971) (lf 61026184060971)) (node (lf 16040681615) (lf 140747891376140) (lf 16040681615) (lf 16040681615)) (node (lf 140203773485231) (lf 9003074034455920082956) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 11476770955) (lf 100060054863896) (lf 129749620490288) (lf 11476770955)) (node (lf 9002857885867424645268) (lf 1135012667535654936) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 6510288983) (lf 891802896575283236) (lf 6510288983) (lf 6510288983)) (node (lf 1144050111280365750) (lf 9076842997451894620174) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 83418980840614172431630340) (lf 1144021519279570988) (lf 1062957271447371844) (lf 83418980840614172431630340)) (node (lf 499765) (lf 109956800512030) (lf 499765) (lf 499765)) (node (lf 17114587351) (lf 1130537659237564472) (lf 17114587351) (lf 17114587351)) (node (lf 1157564759124213952) (lf 7231862349700968775702) (lf 1157564759124213952) (lf 1157564759124213952))) (node (node (lf 1351717) (lf 810727101253746704) (lf 1153049062452035672) (lf 1351717)) (node (lf 98531217821732469624815622) (lf 864790090139303988) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 6912794663) (lf 1130534364192292972) (lf 6912794663) (lf 6912794663)) (node (lf 3211577) (lf 8560036937906308562980) (lf 3211577) (lf 3211577)))) (node (node (node (lf 1597579) (lf 3375485) (lf 1153029267886997542) (lf 1597579)) (node (lf 1071961176664227982) (lf 139646432690200) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 12396716465226405969936) (lf 1044920335231418382) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 62129722499121) (lf 6789140487533087719438) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 112711552868493) (lf 131952334995480) (lf 1108015258624950320) (lf 112711552868493)) (node (lf 7010591510958326464662) (lf 123151745450008) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 123159866687688) (lf 137999849750566) (lf 123159866687688) (lf 123159866687688)) (node (lf 1693418338862825528) (lf 7969732111551181389844) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 118209782145159) (lf 1144013272338382900) (lf 9076861041537218084932) (lf 118209782145159)) (node (lf 4228309039) (lf 139646433132574) (lf 4228309039) (lf 4228309039)) (node (lf 106994141370981130044981282) (lf 1130538759554515012) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3162383) (lf 891795194289455126) (lf 3162383) (lf 3162383))) (node (node (lf 30239724199943) (lf 900799095143383056) (lf 9076897093423981297774) (lf 30239724199943)) (node (lf 57729796874309) (lf 8265105215404137693238) (lf 57729796874309) (lf 57729796874309)) (node (lf 15638257865) (lf 7231790286609372577804) (lf 15638257865) (lf 15638257865)) (node (lf 3227973) (lf 7231952429390097743908) (lf 3227973) (lf 3227973)))) (node (node (node (lf 13221601413) (lf 107212047581200) (lf 9003074048749571244070) (lf 13221601413)) (node (lf 1466419) (lf 900815587817930776) (lf 1466419) (lf 1466419)) (node (lf 102762974726248130400518164) (lf 1130511268542185492) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 16443662547) (lf 1098956382188994574) (lf 16443662547) (lf 16443662547))) (node (node (lf 9731956871) (lf 109955995164702) (lf 1153029269094957112) (lf 9731956871)) (node (lf 12416639157) (lf 864785690750451742) (lf 12416639157) (lf 12416639157)) (node (lf 2056415) (lf 1130538757541249062) (lf 2056415) (lf 2056415)) (node (lf 141304224719085) (lf 9076626827968315326484) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 10330573028832560988180) (lf 1080973869248479299) (lf 8707908146763358076998) (lf 10330573028832560988180)) (node (lf 141300197744825) (lf 7527091331768779194412) (lf 141300197744825) (lf 141300197744825)) (node (lf 1876069) (lf 140750777180230) (lf 1876069) (lf 1876069)) (node (lf 3178785) (lf 8560172038198548529174) (lf 3178785) (lf 3178785))) (node (node (lf 1400875) (lf 9297933711458680799248) (lf 1400875) (lf 1400875)) (node (lf 1663051) (lf 9372026965513663807564) (lf 1663051) (lf 1663051)) (node (lf 68727060930605) (lf 891789696731316236) (lf 68727060930605) (lf 68727060930605)) (node (lf 3178833) (lf 9002893903664964468772) (lf 3178833) (lf 3178833)))) (node (node (node (lf 11208351879) (lf 1080953530431176720) (lf 972885277557686320) (lf 11208351879)) (node (lf 93089501971846011145191444) (lf 1144013269854748696) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 135804250415255) (lf 137998776270870) (lf 135804250415255) (lf 135804250415255)) (node (lf 138554908639412) (lf 1153029266276384782) (lf 138554908639412) (lf 138554908639412))) (node (node (lf 9731956877) (lf 139646432993310) (lf 1153040264211398712) (lf 9731956877)) (node (lf 1564843) (lf 1080962874132037662) (lf 1564843) (lf 1564843)) (node (lf 8389369933) (lf 138004682096688) (lf 8389369933) (lf 8389369933)) (node (lf 9445881521099734106334) (lf 1098959680724140052) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 6510092319) (lf 139646433132611) (lf 140751984590928) (lf 6510092319)) (node (lf 1613893) (lf 1135001672419541036) (lf 1613893) (lf 1613893)) (node (lf 15906676933) (lf 1130531064315183192) (lf 15906676933) (lf 15906676933)) (node (lf 3457325) (lf 8781623039076013375510) (lf 3457325) (lf 3457325))) (node (node (lf 90673421238059478307651620) (lf 7527136352371890192400) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 100344827939107644646129676) (lf 1130504670935449612) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 9298240007368016167084) (lf 9002893890470824935436) (lf 9298240007368016167084) (lf 9298240007368016167084)) (node (lf 3490139) (lf 1107975676206120996) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408241) (lf 1107976775717486630) (lf 77978150488493595035746308)) (node (lf 25841409253391) (lf 94560953024536) (lf 25841409253391) (lf 25841409253391)) (node (lf 130856783528134) (lf 747682759824424974) (lf 130856783528134) (lf 130856783528134)) (node (lf 16040911023) (lf 5534689832924518449166) (lf 16040911023) (lf 16040911023))) (node (node (lf 7453250302387237781643) (lf 107215269134360) (lf 17180524592) (lf 7453250302387237781643)) (node (lf 31339772698647) (lf 963880277192015896) (lf 31339772698647) (lf 31339772698647)) (node (lf 5973401625) (lf 1130522264732368932) (lf 5973401625) (lf 5973401625)) (node (lf 9372058511608756486326) (lf 675621311187435540) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 98966046916740) (lf 918829992434565166) (lf 140750642348100) (lf 98966046916740)) (node (lf 1024061) (lf 1135017065582231582) (lf 1024061) (lf 1024061)) (node (lf 12986944728738600517712) (lf 1130512371275055172) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3162371) (lf 8560027923010472411158) (lf 3162371) (lf 3162371))) (node (node (lf 10773348927599370608674) (lf 918813493921251344) (lf 1153055659521900632) (lf 10773348927599370608674)) (node (lf 127008023060679) (lf 8855355988668131672116) (lf 127008023060679) (lf 127008023060679)) (node (lf 15638257831) (lf 140754334613612) (lf 15638257831) (lf 15638257831)) (node (lf 3391803) (lf 1153012775078117412) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1089541) (lf 3473789) (lf 1153030367398641702) (lf 1089541)) (node (lf 35737416622097) (lf 864785690750451736) (lf 35737416622097) (lf 35737416622097)) (node (lf 5839167571) (lf 1071941932995690510) (lf 5839167571) (lf 5839167571)) (node (lf 13577312605488242360368) (lf 7969732108252646506510) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 7527046280383705464964) (lf 138551552344088) (lf 140753461166128) (lf 7527046280383705464964)) (node (lf 9076653869361651826838) (lf 1008923970718318616) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 761931) (lf 1130512369261789222) (lf 761931) (lf 761931)) (node (lf 1024123) (lf 7231871355800711905300) (lf 1024123) (lf 1024123))) (node (node (lf 963870385950048390) (lf 1144014371850010678) (lf 1153056757691367492) (lf 963870385950048390)) (node (lf 8523341871) (lf 1144037459110920222) (lf 8523341871) (lf 8523341871)) (node (lf 1876163) (lf 138001997496390) (lf 1876163) (lf 1876163)) (node (lf 3195157) (lf 1071939182068629526) (lf 3195157) (lf 3195157))) (node (node (lf 10847144912192639614982) (lf 1008885487810887696) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 12101532535098593321028) (lf 918839882737614912) (lf 12101532535098593321028) (lf 12101532535098593321028)) (node (lf 1080992019110461640) (lf 9076473701182937939980) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3211591) (lf 8560118002699601379364) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1105927) (lf 878296495001272336) (lf 1153055656166457382) (lf 1105927)) (node (lf 12282388627) (lf 1008901980485435416) (lf 12282388627) (lf 12282388627)) (node (lf 65426915254295) (lf 1062934734143586324) (lf 65426915254295) (lf 65426915254295)) (node (lf 9224480056519836713138) (lf 828740402130911246) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 783705509597364358) (lf 13086916638) (lf 8707755016679445807160) (lf 783705509597364358)) (node (lf 516157) (lf 1008900880973791262) (lf 516157) (lf 516157)) (node (lf 1728667) (lf 107762541953072) (lf 1728667) (lf 1728667)) (node (lf 9445872513900345000124) (lf 7969876226739257507860) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 761877) (lf 112163272949836) (lf 9003074066341757288518) (lf 761877)) (node (lf 1153027620231151800) (lf 8265006130714777223212) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7047258149) (lf 127553751547984) (lf 7047258149) (lf 7047258149)) (node (lf 3195173) (lf 1153029266813255702) (lf 3195173) (lf 3195173))) (node (node (lf 11611234443) (lf 8855220860888101011472) (lf 11611234443) (lf 11611234443)) (node (lf 1925323) (lf 1135039055815114836) (lf 1925323) (lf 1925323)) (node (lf 110016382146554406048989228) (lf 1062926485121531916) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (node (lf 3375445) (lf 7969885242734605287460) (lf 3375445) (lf 3375445)))) (node (node (node (lf 13356032135) (lf 1144003925214478352) (lf 1098986069003108400) (lf 13356032135)) (node (lf 99517816152213) (lf 100061195714584) (lf 99517816152213) (lf 99517816152213)) (node (lf 9076798002144061571270) (lf 1130533258909286422) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 8523800679) (lf 8707754993589701623822) (lf 8523800679) (lf 8523800679))) (node (node (lf 10134659219) (lf 819749701120606252) (lf 9076861034940148318264) (lf 10134659219)) (node (lf 1466523) (lf 100061195714590) (lf 1466523) (lf 1466523)) (node (lf 16980386013) (lf 138005219033136) (lf 16980386013) (lf 16980386013)) (node (lf 9408965512754617893054) (lf 9002983966861419020308) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 532497) (lf 1080987066810892384) (lf 1108013059601662032) (lf 532497)) (node (lf 97926681079912863791333380) (lf 7084369475098456277038) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15369543845) (lf 1130538760896692312) (lf 15369543845) (lf 15369543845)) (node (lf 3211569) (lf 9076861016248450646038) (lf 3211569) (lf 3211569))) (node (node (lf 130303739125901) (lf 9298023783451228373008) (lf 130303739125901) (lf 130303739125901)) (node (lf 130305886871693) (lf 1130512367516958732) (lf 130305886871693) (lf 130305886871693)) (node (lf 9298240007367613317292) (lf 972854491232206860) (lf 9298240007367613317292) (lf 9298240007367613317292)) (node (lf 3490145) (lf 8781623046772594769956) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 1335429) (lf 3252619) (lf 7969822193439333613606) (lf 1335429)) (node (lf 91277957943850287122169870) (lf 105557411479576) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 130856783495310) (lf 882790748645785614) (lf 130856783495310) (lf 130856783495310)) (node (lf 62129856946281) (lf 6124994650483552600078) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 5167521805) (lf 112163272884248) (lf 1108004263508508720) (lf 5167521805)) (node (lf 93696104730989123407855654) (lf 1144024264971190296) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 48933972287513) (lf 1130533259848810532) (lf 48933972287513) (lf 48933972287513)) (node (lf 7986815065) (lf 7969669061156398088212) (lf 7986815065) (lf 7986815065))) (node (node (lf 17044108140563) (lf 1080959579020197934) (lf 9002983993249698086980) (lf 17044108140563)) (node (lf 12685058221) (lf 1008918473160097822) (lf 12685058221) (lf 12685058221)) (node (lf 123709958095064) (lf 1130522266879852612) (lf 123709958095064) (lf 123709958095064)) (node (lf 3350935) (lf 747680004737122326) (lf 3350935) (lf 3350935))) (node (node (lf 11611185285) (lf 1080943082922508304) (lf 1153051262549065832) (lf 11611185285)) (node (lf 1646665) (lf 8265105214304626065460) (lf 1646665) (lf 1646665)) (node (lf 16577781959) (lf 1108019659154571380) (lf 16577781959) (lf 16577781959)) (node (lf 3350935) (lf 90165322580004) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4630683653) (lf 3383707) (lf 1071947978161913894) (lf 4630683653)) (node (lf 62126769446957) (lf 963864884028997656) (lf 62126769446957) (lf 62126769446957)) (node (lf 1089988771729391762) (lf 140747891392526) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 141303419363561) (lf 9076536752677232869390) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 1171471) (lf 107213926793246) (lf 7305793459875714990136) (lf 1171471)) (node (lf 4362543159) (lf 1080987063388209176) (lf 4362543159) (lf 4362543159)) (node (lf 12765696389844770111562) (lf 1130522264866586662) (lf 12765696389844770111562) (lf 12765696389844770111562)) (node (lf 2056435) (lf 882786895388868628) (lf 2056435) (lf 2056435))) (node (node (lf 48929945346069) (lf 963875879145463872) (lf 1071965570347958342) (lf 48929945346069)) (node (lf 17114341567) (lf 7527055302971760164908) (lf 17114341567) (lf 17114341567)) (node (lf 1892547) (lf 1130531063107223622) (lf 1892547) (lf 1892547)) (node (lf 3375389) (lf 7231952421693516349462) (lf 3375389) (lf 3375389))) (node (node (lf 1368229) (lf 6420241635954756255760) (lf 1368229) (lf 1368229)) (node (lf 128107668906183) (lf 8855355999663247949896) (lf 128107668906183) (lf 128107668906183)) (node (lf 15906726091) (lf 7231862344203410636812) (lf 15906726091) (lf 15906726091)) (node (lf 3342663) (lf 9076626836764408348708) (lf 3342663) (lf 3342663)))) (node (node (node (lf 2617434119) (lf 819744752043212816) (lf 972878680487821360) (lf 2617434119)) (node (lf 31339638579237) (lf 819754091852234776) (lf 31339638579237) (lf 31339638579237)) (node (lf 103367511432038939215151126) (lf 1130494776001740822) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 7852433461) (lf 9002839848374808018958) (lf 7852433461) (lf 7852433461))) (node (node (lf 44531361898509) (lf 123158389325854) (lf 1062950674377605176) (lf 44531361898509)) (node (lf 417835) (lf 900815587817930782) (lf 417835) (lf 417835)) (node (lf 1810525) (lf 10402529328) (lf 1810525) (lf 1810525)) (node (lf 14093884496544902529118) (lf 9076680871163843870740) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 253977) (lf 1135019264605519939) (lf 9076897071433748742214) (lf 253977)) (node (lf 565315) (lf 7896107278036934131756) (lf 565315) (lf 565315)) (node (lf 7852564549) (lf 130852286480464) (lf 7852564549) (lf 7852564549)) (node (lf 3162407) (lf 1153030366324899862) (lf 3162407) (lf 3162407))) (node (node (lf 8633859947400709554314) (lf 9297969740255699828752) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 59928820162629) (lf 698139315498287116) (lf 59928820162629) (lf 59928820162629)) (node (lf 132507057823917) (lf 828739302619283468) (lf 132507057823917) (lf 132507057823917)) (node (lf 3539285) (lf 9002902910864219226148) (lf 3539285) (lf 3539285)))) (node (node (node (lf 1187973) (lf 13086474264) (lf 972886377069330480) (lf 1187973)) (node (lf 134702591025301) (lf 1135007169977434136) (lf 134702591025301) (lf 134702591025301)) (node (lf 9076798002144061472918) (lf 140754333909014) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 69826975031351) (lf 1062927584633421838) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 14161207443) (lf 918828892922937388) (lf 7969885260326791331908) (lf 14161207443)) (node (lf 2056347) (lf 918839882200645662) (lf 2056347) (lf 2056347)) (node (lf 8523620447) (lf 1130511270958104632) (lf 8523620447) (lf 8523620447)) (node (lf 141304358904001) (lf 1153049057888632852) (lf 141304358904001) (lf 141304358904001))) (node (node (lf 6510092313) (lf 1135039058432458864) (lf 1108015258624950352) (lf 6510092313)) (node (lf 1026932878649893058) (lf 7379562416274619760686) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 7986815079) (lf 1071984265065775208) (lf 7986815079) (lf 7986815079)) (node (lf 3391797) (lf 9076897045045469675542) (lf 3391797) (lf 3391797))) (node (node (lf 846771849111306380) (lf 8855337954478412857360) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1062970472097464516) (lf 1130531059214909452) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 13503521126143666995246) (lf 1098955282677628940) (lf 13503521126143666995246) (lf 13503521126143666995246)) (node (lf 3178857) (lf 8707908128071660404772) (lf 3178857) (lf 3178857))))) (node (node (node (node (lf 1335431) (lf 3449251) (lf 7969876236634862157862) (lf 1335431)) (node (lf 855780147877691534) (lf 117653515780120) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 62127843418129) (lf 85221681266702) (lf 62127843418129) (lf 62127843418129)) (node (lf 62129856913457) (lf 9076473702282449567758) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 112709673787531) (lf 117653516083224) (lf 1108013059601662000) (lf 112709673787531)) (node (lf 105015777091735) (lf 1080976068271767576) (lf 105015777091735) (lf 105015777091735)) (node (lf 5973286937) (lf 1130537657895387172) (lf 5973286937) (lf 5973286937)) (node (lf 7852597305) (lf 738671705970737172) (lf 7852597305) (lf 7852597305))) (node (node (lf 47832447049751) (lf 963869282075697204) (lf 9003056050843736145988) (lf 47832447049751)) (node (lf 4362592311) (lf 117653516222494) (lf 4362592311) (lf 4362592311)) (node (lf 140752589652184) (lf 1130533261996294212) (lf 140752589652184) (lf 140752589652184)) (node (lf 3547567) (lf 9076545764274534137878) (lf 3547567) (lf 3547567))) (node (node (lf 99517413499013) (lf 783705503086919696) (lf 9076870070726705397868) (lf 99517413499013)) (node (lf 48933703852103) (lf 9298023804341949300790) (lf 48933703852103) (lf 48933703852103)) (node (lf 7584161893) (lf 639588116121894924) (lf 7584161893) (lf 7584161893)) (node (lf 3522881) (lf 1071946878650023972) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1351813) (lf 3506559) (lf 9002983976757023670310) (lf 1351813)) (node (lf 11216124835161333678124) (lf 1144008871808172056) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 102762974726248130400632900) (lf 1130494775867523092) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 140753663541480) (lf 747675608838094862) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 9961448981879765196806) (lf 105564055535646) (lf 8707746009480191049784) (lf 9961448981879765196806)) (node (lf 3825639449) (lf 1144046255204073496) (lf 3825639449) (lf 3825639449)) (node (lf 2056413) (lf 1130533259983028262) (lf 2056413) (lf 2056413)) (node (lf 14020088513050675347516) (lf 1098959680723877908) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 3825410069) (lf 918844286085726280) (lf 8707836089169320017990) (lf 3825410069)) (node (lf 1144019871287656622) (lf 7527082324569524437036) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 1925283) (lf 1098987171132375110) (lf 1925283) (lf 1925283)) (node (lf 3522845) (lf 1153022669743390742) (lf 3522845) (lf 3522845))) (node (node (lf 15637880997) (lf 7379472327789397770256) (lf 15637880997) (lf 15637880997)) (node (lf 14564270277) (lf 1008918473160163404) (lf 14564270277) (lf 14564270277)) (node (lf 1941613) (lf 9002749775282748817420) (lf 1941613) (lf 1941613)) (node (lf 3391821) (lf 7969876235535350530084) (lf 3391821) (lf 3391821)))) (node (node (node (lf 1237127) (lf 918841536031588368) (lf 1098979471933243440) (lf 1237127)) (node (lf 31339638464533) (lf 963869282075574296) (lf 31339638464533) (lf 31339638464533)) (node (lf 122610110881991) (lf 882790749182656534) (lf 122610110881991) (lf 122610110881991)) (node (lf 138554908754148) (lf 8560172033800502018062) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 3288473613) (lf 138549404860446) (lf 140749837041720) (lf 3288473613)) (node (lf 1548459) (lf 864790088797028382) (lf 1548459) (lf 1548459)) (node (lf 794717) (lf 127553751547952) (lf 794717) (lf 794717)) (node (lf 115457101795695841518534718) (lf 9002902902068126203924) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 2080579601) (lf 131948912214083) (lf 1062968266563715152) (lf 2080579601)) (node (lf 1614019) (lf 9298077842039919706156) (lf 1614019) (lf 1614019)) (node (lf 16443580645) (lf 135250333057104) (lf 16443580645) (lf 16443580645)) (node (lf 3309863) (lf 1107967979624726550) (lf 3309863) (lf 3309863))) (node (node (lf 26941055082509) (lf 819734302656217104) (lf 26941055082509) (lf 26941055082509)) (node (lf 100344827939109294114947140) (lf 1130494775330652172) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 139104127590573) (lf 7305793435686459179020) (lf 139104127590573) (lf 139104127590573)) (node (lf 3490135) (lf 1044925280483409956) (lf 3490135) (lf 3490135)))) (node (node (node (lf 109960827551876) (lf 95668450738200) (lf 1107994367903711280) (lf 109960827551876)) (node (lf 9002857885867424759972) (lf 105558753935384) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 48934106603593) (lf 137999715532836) (lf 48934106603593) (lf 48934106603593)) (node (lf 140204310323415) (lf 140747018469390) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 3556974613) (lf 1080958479508570156) (lf 9002902928456405270596) (lf 3556974613)) (node (lf 4362575917) (lf 1080969471201902622) (lf 4362575917) (lf 4362575917)) (node (lf 15101321431) (lf 1130522266074546232) (lf 15101321431) (lf 15101321431)) (node (lf 141304224555201) (lf 1153055654958497812) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 1351843) (lf 1144052852273938499) (lf 1108019656671526992) (lf 1351843)) (node (lf 1026932878448541828) (lf 1080959575597416494) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7449927751) (lf 1130538761970434152) (lf 7449927751) (lf 7449927751)) (node (lf 3359031) (lf 7231871364596804927524) (lf 3359031) (lf 3359031))) (node (node (lf 8707709974640019669132) (lf 9298077826646756917264) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8707854107422429315212) (lf 1130534357749841932) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 17114734831) (lf 9002983962463372509196) (lf 17114734831) (lf 17114734831)) (node (lf 3342697) (lf 1153049058962374692) (lf 3342697) (lf 3342697)))))) (node (node (node (node (node (lf 90117) (lf 3285391) (lf 882796790993518630) (lf 90117)) (node (lf 26941189316623) (lf 8855446040869469945872) (lf 26941189316623) (lf 26941189316623)) (node (lf 14966907023) (lf 1130485979371716622) (lf 14966907023) (lf 14966907023)) (node (lf 16040943791) (lf 9076861010750892507148) (lf 16040943791) (lf 16040943791))) (node (node (lf 13624254603) (lf 105557411520536) (lf 130849266335792) (lf 13624254603)) (node (lf 1499191) (lf 1144019866924613656) (lf 1499191) (lf 1499191)) (node (lf 53332287348761) (lf 1130512369127571492) (lf 53332287348761) (lf 53332287348761)) (node (lf 1144050111280234678) (lf 1153049057485979662) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 98966046916740) (lf 810743601377476654) (lf 1071964470836330564) (lf 98966046916740)) (node (lf 8389107765) (lf 963880277192015902) (lf 8389107765) (lf 8389107765)) (node (lf 2089183) (lf 1130538758749208632) (lf 2089183) (lf 2089183)) (node (lf 9482770506746634698944) (lf 7305649325995941199894) (lf 9482770506746634698944) (lf 9482770506746634698944))) (node (node (lf 29140078338053) (lf 819734300642705424) (lf 9003074076237361938520) (lf 29140078338053)) (node (lf 12027736550504384708614) (lf 9298023803242437673012) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16040927463) (lf 1130537662727225452) (lf 16040927463) (lf 16040927463)) (node (lf 3277113) (lf 8781397866791225835556) (lf 3277113) (lf 3277113)))) (node (node (node (lf 1335443) (lf 3391869) (lf 891803991053746214) (lf 1335443)) (node (lf 35737416622125) (lf 783720896249823256) (lf 35737416622125) (lf 35737416622125)) (node (lf 12396716473473078755344) (lf 1130531059349127182) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 62129454063665) (lf 7231862345302922264590) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 112711552835717) (lf 131954482479128) (lf 140753326932016) (lf 112711552835717)) (node (lf 9076653869361651925158) (lf 131948912214040) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15034163400) (lf 1130504672680280102) (lf 15034163400) (lf 15034163400)) (node (lf 1693418338862694456) (lf 8560027921910960783380) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 100065692762246) (lf 100066497560630) (lf 1153051260133146692) (lf 100065692762246)) (node (lf 4228309023) (lf 1008923970718318622) (lf 4228309023) (lf 4228309023)) (node (lf 1892581) (lf 140750642962500) (lf 1892581) (lf 1892581)) (node (lf 3244303) (lf 82468741185558) (lf 3244303) (lf 3244303))) (node (node (lf 10846928735012479320070) (lf 918813493921300496) (lf 1153056760509939822) (lf 10846928735012479320070)) (node (lf 57730333745221) (lf 8855401025763917086774) (lf 57730333745221) (lf 57730333745221)) (node (lf 16175145189) (lf 8707529812508821061644) (lf 16175145189) (lf 16175145189)) (node (lf 3293509) (lf 7305739405685070168100) (lf 3293509) (lf 3293509)))) (node (node (node (lf 11074183301) (lf 89619861585936) (lf 9076861025044543668262) (lf 11074183301)) (node (lf 3691421747) (lf 918829986595848216) (lf 3691421747) (lf 3691421747)) (node (lf 1761367) (lf 1130512368053829652) (lf 1761367) (lf 1761367)) (node (lf 16443662515) (lf 1107963581577953294) (lf 16443662515) (lf 16443662515))) (node (node (lf 11745239183) (lf 112155286855710) (lf 891813886658396216) (lf 11745239183)) (node (lf 12953526455) (lf 900814488306286622) (lf 12953526455) (lf 12953526455)) (node (lf 1826971) (lf 140754334040102) (lf 1826971) (lf 1826971)) (node (lf 141304224653501) (lf 1153022669609173012) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 1269907) (lf 1135017065582231619) (lf 9003056051943247773766) (lf 1269907)) (node (lf 141300197728441) (lf 8264961094718503436332) (lf 141300197728441) (lf 141300197728441)) (node (lf 7315726437) (lf 140754334302278) (lf 7315726437) (lf 7315726437)) (node (lf 3244321) (lf 8707745990788493377558) (lf 3244321) (lf 3244321))) (node (node (lf 3154485291) (lf 9371720687753653223440) (lf 3154485291) (lf 3154485291)) (node (lf 1679563) (lf 9372081008709192351820) (lf 1679563) (lf 1679563)) (node (lf 62129722466349) (lf 76971183046668) (lf 62129722466349) (lf 62129722466349)) (node (lf 3211601) (lf 9076680879959936892964) (lf 3211601) (lf 3211601)))) (node (node (node (lf 13355835527) (lf 1080971122617221136) (lf 1044942872669356080) (lf 13355835527)) (node (lf 93091568025198314593337380) (lf 864791188308672536) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 135804116164807) (lf 1130522263792844822) (lf 135804116164807) (lf 135804116164807)) (node (lf 2023543) (lf 891790796914212878) (lf 2023543) (lf 2023543))) (node (node (lf 9731948684) (lf 783720904101576748) (lf 9003056044246666379320) (lf 9731948684)) (node (lf 1564827) (lf 1135006070465789982) (lf 1564827) (lf 1564827)) (node (lf 761933) (lf 134150821412912) (lf 761933) (lf 761933)) (node (lf 9445881521099734106302) (lf 140747421122580) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 204817) (lf 1080981565829988419) (lf 1062977062656868432) (lf 204817)) (node (lf 46734412161093) (lf 9371954890327439704108) (lf 46734412161093) (lf 46734412161093)) (node (lf 15906676901) (lf 1130533263338471512) (lf 15906676901) (lf 15906676901)) (node (lf 3359023) (lf 9076770944255903072278) (lf 3359023) (lf 3359023))) (node (node (lf 90673421238059478307651596) (lf 864770298930003984) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 100344827939109294114897932) (lf 882790748511567884) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 8855504637150434525356) (lf 1153029266142167052) (lf 8855504637150434525356) (lf 8855504637150434525356)) (node (lf 3318163) (lf 140748494864420) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1106053) (lf 3441009) (lf 140748628820006) (lf 1106053)) (node (lf 61026049810471) (lf 95660598870040) (lf 61026049810471) (lf 61026049810471)) (node (lf 122059348295822) (lf 1130494775464869902) (lf 122059348295822) (lf 122059348295822)) (node (lf 17114718383) (lf 6051198666989325418510) (lf 17114718383) (lf 17114718383))) (node (node (lf 1155085) (lf 109962102112280) (lf 1044953867785797680) (lf 1155085)) (node (lf 65424767508519) (lf 1008916274136809496) (lf 65424767508519) (lf 65424767508519)) (node (lf 6510288981) (lf 1044925283906158628) (lf 6510288981) (lf 6510288981)) (node (lf 7986913385) (lf 7231799298206673846292) (lf 7986913385) (lf 7986913385))) (node (node (lf 98966046916740) (lf 918841538044854318) (lf 8560262135479863541828) (lf 98966046916740)) (node (lf 12953559221) (lf 1144024264971190302) (lf 12953559221) (lf 12953559221)) (node (lf 141302345490649) (lf 107762542051396) (lf 141302345490649) (lf 141302345490649)) (node (lf 3187075) (lf 8781388851895389683734) (lf 3187075) (lf 3187075))) (node (node (lf 10773348923200854310916) (lf 79170474541072) (lf 1153056759033544792) (lf 10773348923200854310916)) (node (lf 15503909063) (lf 9298077846437966217268) (lf 15503909063) (lf 15503909063)) (node (lf 16577847527) (lf 1130537662861443182) (lf 16577847527) (lf 16577847527)) (node (lf 3440955) (lf 828752495148138532) (lf 3440955) (lf 3440955)))) (node (node (node (lf 2483134469) (lf 3506557) (lf 972868784883367974) (lf 2483134469)) (node (lf 62126769446959) (lf 900814488306286616) (lf 62126769446959) (lf 62126769446959)) (node (lf 16309215443) (lf 1130534357884059662) (lf 16309215443) (lf 16309215443)) (node (lf 13577312604388730732592) (lf 8560027918612425900046) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 918828891648401546) (lf 139648916504600) (lf 1108019656671526960) (lf 918828891648401546)) (node (lf 1515577) (lf 1080981565829988376) (lf 1515577) (lf 1515577)) (node (lf 778323) (lf 91269867634726) (lf 778323) (lf 778323)) (node (lf 1040507) (lf 747678907372978196) (lf 1040507) (lf 1040507))) (node (node (lf 117659959222406) (lf 900825483422752832) (lf 972886377069412422) (lf 117659959222406)) (node (lf 8523341855) (lf 1135039055815114782) (lf 8523341855) (lf 8523341855)) (node (lf 1876131) (lf 972886381565771846) (lf 1876131) (lf 1876131)) (node (lf 3162391) (lf 1098960780235505686) (lf 3162391) (lf 3162391))) (node (node (lf 12282355879) (lf 1080943082922557456) (lf 12282355879) (lf 12282355879)) (node (lf 119310502125765) (lf 1080969471202066496) (lf 119310502125765) (lf 119310502125765)) (node (lf 1925227) (lf 1153003977374351372) (lf 1925227) (lf 1925227)) (node (lf 3227975) (lf 8707691955289546227748) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1543626759) (lf 783715955024183312) (lf 882806686598234160) (lf 1543626759)) (node (lf 16308953267) (lf 1080959575597105176) (lf 16308953267) (lf 16308953267)) (node (lf 65426780905495) (lf 1098963531162615828) (lf 65426780905495) (lf 65426780905495)) (node (lf 2007157) (lf 7969822180245194080270) (lf 2007157) (lf 2007157))) (node (node (lf 1187857) (lf 117653516083230) (lf 1153030368606601272) (lf 1187857)) (node (lf 499763) (lf 1080958476085461022) (lf 499763) (lf 499763)) (node (lf 2056395) (lf 138001863180336) (lf 2056395) (lf 2056395)) (node (lf 9445872513899808129212) (lf 8560172037099036901396) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 1279072875734794252) (lf 963882476215304259) (lf 9076861042636729712710) (lf 1279072875734794252)) (node (lf 140750441922748) (lf 8855301941074556616748) (lf 140750441922748) (lf 140750441922748)) (node (lf 7852630117) (lf 138004279394384) (lf 7852630117) (lf 7852630117)) (node (lf 3227941) (lf 891795194960723990) (lf 3227941) (lf 3227941))) (node (node (lf 15772000427) (lf 7084360451406527102992) (lf 15772000427) (lf 15772000427)) (node (lf 1663115) (lf 9372026971011221946454) (lf 1663115) (lf 1663115)) (node (lf 110016824868412175078228012) (lf 1098955282677366796) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (node (lf 3391829) (lf 8560181053094384680996) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1187975) (lf 1144021517400522768) (lf 1107993268392067120) (lf 1187975)) (node (lf 134702322573477) (lf 963870381587218456) (lf 134702322573477) (lf 134702322573477)) (node (lf 8191327264458147414166) (lf 1130534358420930582) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 8523800663) (lf 1153030365788028942) (lf 8523800663) (lf 8523800663))) (node (node (lf 12013707411) (lf 878307491996762156) (lf 9076897063737167347768) (lf 12013707411)) (node (lf 2056371) (lf 1008906378532012062) (lf 2056371) (lf 2056371)) (node (lf 16980353229) (lf 17181138992) (lf 16980353229) (lf 16980353229)) (node (lf 141304359002337) (lf 8781695095570539806740) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 794641) (lf 1080987068958376032) (lf 140753058463824) (lf 794641)) (node (lf 97926681115941660810297348) (lf 7379517380278345973806) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 9003074085041038983332) (lf 140754334449752) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3244337) (lf 1153051257046138902) (lf 3244337) (lf 3244337))) (node (node (lf 130304812884133) (lf 9371810759746200797200) (lf 130304812884133) (lf 130304812884133)) (node (lf 130306960629957) (lf 85221547048972) (lf 130306960629957) (lf 130306960629957)) (node (lf 1957999) (lf 1044912086343876620) (lf 1957999) (lf 1957999)) (node (lf 3514795) (lf 9002983975657512042532) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1597573) (lf 3375481) (lf 9076626837863919976486) (lf 1597573)) (node (lf 96218744414351) (lf 109955994861592) (lf 96218744414351) (lf 96218744414351)) (node (lf 62127843418185) (lf 1130511268139532302) (lf 62127843418185) (lf 62127843418185)) (node (lf 62129856946257) (lf 675618012652552206) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 5167751181) (lf 10939432984) (lf 1062977062656868400) (lf 5167751181)) (node (lf 93696104730989123407855638) (lf 112155823800344) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 5973385241) (lf 1071946881670430756) (lf 5973385241) (lf 5973385241)) (node (lf 7986815033) (lf 8559964871516177481748) (lf 7986815033) (lf 7986815033))) (node (node (lf 30238650343447) (lf 1144009973803499566) (lf 9076770969544670511172) (lf 30238650343447)) (node (lf 16980091061) (lf 1080976068271767582) (lf 16980091061) (lf 16980091061)) (node (lf 1153045214564942040) (lf 1044942876092203076) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3449251) (lf 7231871356900223533078) (lf 3449251) (lf 3449251))) (node (node (lf 15369347237) (lf 1134986279256260624) (lf 9076897090125446414440) (lf 15369347237)) (node (lf 44535120453701) (lf 9298167918430513791028) (lf 44535120453701) (lf 44535120453701)) (node (lf 16577781927) (lf 1130538762775740532) (lf 16577781927) (lf 16577781927)) (node (lf 3408193) (lf 972867685371478052) (lf 3408193) (lf 3408193)))) (node (node (node (lf 4630814725) (lf 3408255) (lf 1098969576328790054) (lf 4630814725)) (node (lf 62125695672337) (lf 1008900880973791256) (lf 62125695672337) (lf 62125695672337)) (node (lf 64327403610181) (lf 140754333843470) (lf 64327403610181) (lf 64327403610181)) (node (lf 141303419347177) (lf 1153011674090078222) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 25840603766799) (lf 95668450738206) (lf 882806687403638840) (lf 25840603766799)) (node (lf 3825655833) (lf 1135030259721961496) (lf 3825655833) (lf 3825655833)) (node (lf 1827037) (lf 1044926383417786406) (lf 1827037) (lf 1827037)) (node (lf 2056427) (lf 81369229557780) (lf 2056427) (lf 2056427))) (node (node (lf 3825410071) (lf 1080969471201927232) (lf 1098987168514834502) (lf 3825410071)) (node (lf 12819292335) (lf 8855220876281263800364) (lf 12819292335) (lf 12819292335)) (node (lf 1892515) (lf 1062958374113345606) (lf 1892515) (lf 1892515)) (node (lf 3391773) (lf 828744800177422358) (lf 3391773) (lf 3391773))) (node (node (lf 1515687) (lf 6641602564839673528336) (lf 1515687) (lf 1515687)) (node (lf 14564270279) (lf 1008916274136907848) (lf 14564270279) (lf 14564270279)) (node (lf 15906726059) (lf 7305649320498383061004) (lf 15906726059) (lf 15906726059)) (node (lf 3408201) (lf 1153022670682914852) (lf 3408201) (lf 3408201)))) (node (node (node (lf 4764917767) (lf 864780748316999696) (lf 1044936275599491120) (lf 4764917767)) (node (lf 64325255864371) (lf 864790088797028376) (lf 64325255864371) (lf 64325255864371)) (node (lf 119311441748167) (lf 85222217875478) (lf 119311441748167) (lf 119311441748167)) (node (lf 68727329169461) (lf 7305793436785970806798) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 3288473615) (lf 131952334995486) (lf 1071957873766563896) (lf 3288473615)) (node (lf 11585104751533025017898) (lf 95663149137950) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 6510321749) (lf 16844980272) (lf 6510321749) (lf 6510321749)) (node (lf 14093884496544902529086) (lf 1153029266679037972) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 253969) (lf 1144026463994478659) (lf 1153055658313941062) (lf 253969)) (node (lf 581699) (lf 8855337969871575646252) (lf 581699) (lf 581699)) (node (lf 7852564517) (lf 138004682096720) (lf 7852564517) (lf 7852564517)) (node (lf 3211559) (lf 972859988790345750) (lf 3211559) (lf 3211559))) (node (node (lf 1417261) (lf 9371756716550672252944) (lf 1417261) (lf 1417261)) (node (lf 44535388872717) (lf 738675560435449868) (lf 44535388872717) (lf 44535388872717)) (node (lf 139104396091597) (lf 8707691942095406694412) (lf 139104396091597) (lf 139104396091597)) (node (lf 3359063) (lf 9076689887159191650340) (lf 3359063) (lf 3359063)))) (node (node (node (lf 13490069637) (lf 94568939094040) (lf 1044943972181000240) (lf 13490069637)) (node (lf 103915996881045) (lf 1144014369366392856) (lf 103915996881045) (lf 103915996881045)) (node (lf 9076798001593970114710) (lf 747687708499165220) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 140204310421719) (lf 1071934784022380558) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 7748434236364146507923) (lf 918841537910636588) (lf 8560181070686570725444) (lf 7748434236364146507923)) (node (lf 9224227824150015983770) (lf 105558753935390) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 8523604055) (lf 1130512370469748792) (lf 8523604055) (lf 8523604055)) (node (lf 141304358772929) (lf 9003074038853966594068) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 10625756967207314849808) (lf 1135039055815114819) (lf 140753326932048) (lf 10625756967207314849808)) (node (lf 918844288368394372) (lf 8855301942174068244526) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 7047274567) (lf 1130534363923857512) (lf 7047274567) (lf 7047274567)) (node (lf 3424565) (lf 1153056754604359702) (lf 3424565) (lf 3424565))) (node (node (lf 1062952877763674276) (lf 918813494458548240) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 990904631520952460) (lf 1062934733606715404) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 13503584177088541540398) (lf 140746884251660) (lf 13503584177088541540398) (lf 13503584177088541540398)) (node (lf 3211625) (lf 8781695104366632828964) (lf 3211625) (lf 3211625))))) (node (node (node (node (lf 1597575) (lf 3539321) (lf 8560172046994641551398) (lf 1597575)) (node (lf 1071961176664260774) (lf 123151745007640) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 62128917192777) (lf 137998239399950) (lf 62128917192777) (lf 62128917192777)) (node (lf 62129856716849) (lf 1153003977508569102) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 112711552835723) (lf 123156241842200) (lf 140753058463792) (lf 112711552835723)) (node (lf 135802102669479) (lf 1135019264605519896) (lf 135802102669479) (lf 135802102669479)) (node (lf 123709622509769) (lf 1130538757407031332) (lf 123709622509769) (lf 123709622509769)) (node (lf 7852466233) (lf 6789140490831622602772) (lf 7852466233) (lf 7852466233))) (node (node (lf 84023517438318590189256710) (lf 1008905283517022260) (lf 9076843027138708570180) (lf 84023517438318590189256710)) (node (lf 4362592303) (lf 123151745450014) (lf 4362592303) (lf 4362592303)) (node (lf 843877) (lf 1071964473856475204) (lf 843877) (lf 843877)) (node (lf 3383707) (lf 1153012774138593302) (lf 3383707) (lf 3383707))) (node (node (lf 125906229502117) (lf 810727101253795856) (lf 9076897092324469669996) (lf 125906229502117)) (node (lf 57729796874311) (lf 9371864823832450269238) (lf 57729796874311) (lf 57729796874311)) (node (lf 7584161865) (lf 6789041407241773760524) (lf 7584161865) (lf 7584161865)) (node (lf 3547567) (lf 1098968476816900132) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1613957) (lf 3539327) (lf 9076770953051996094502) (lf 1613957)) (node (lf 11216124826914795126800) (lf 810743593928343576) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 102762089264516544363790356) (lf 85222083657748) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 140753663525096) (lf 1153012773601722382) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 96216999387275) (lf 105557613084702) (lf 8781532985775163473976) (lf 96216999387275)) (node (lf 4362543129) (lf 1144052852273938456) (lf 4362543129) (lf 4362543129)) (node (lf 1810587) (lf 1071947981182058534) (lf 1810587) (lf 1810587)) (node (lf 14020088513050675216444) (lf 828743700665794580) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 5972893717) (lf 918844288233209928) (lf 8781623065464292442182) (lf 5972893717)) (node (lf 1581121) (lf 8264952087519248678956) (lf 1581121) (lf 1581121)) (node (lf 1990851) (lf 1130537660177088582) (lf 1990851) (lf 1990851)) (node (lf 3359007) (lf 7305793441184017317910) (lf 3359007) (lf 3359007))) (node (node (lf 1908901) (lf 7527046280379342618640) (lf 1908901) (lf 1908901)) (node (lf 15638012101) (lf 1080976068271833164) (lf 15638012101) (lf 15638012101)) (node (lf 62129722712141) (lf 747674509326467084) (lf 62129722712141) (lf 62129722712141)) (node (lf 3440973) (lf 8560172045895129923620) (lf 3440973) (lf 3440973)))) (node (node (node (lf 1368199) (lf 89619862028304) (lf 1107986671322202160) (lf 1368199)) (node (lf 64325255864357) (lf 1008905279020367896) (lf 64325255864357) (lf 64325255864357)) (node (lf 122610110881943) (lf 1130511268676403222) (lf 122610110881943) (lf 122610110881943)) (node (lf 1135041812513980596) (lf 8707745986390446866446) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 5435957261) (lf 138546787147806) (lf 8560262128882793775160) (lf 5435957261)) (node (lf 1548443) (lf 900818886352863262) (lf 1548443) (lf 1548443)) (node (lf 6241820749) (lf 138004279394352) (lf 6241820749) (lf 6241820749)) (node (lf 141304358953199) (lf 1153030366190682132) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 4362330137) (lf 138549404860500) (lf 1071975465952673872) (lf 4362330137)) (node (lf 1630403) (lf 9371864818334892130348) (lf 1630403) (lf 1630403)) (node (lf 15638241477) (lf 138005219033168) (lf 15638241477) (lf 15638241477)) (node (lf 3326247) (lf 140747555340310) (lf 3326247) (lf 3326247))) (node (node (lf 59926672416805) (lf 9297978747454954586128) (lf 59926672416805) (lf 59926672416805)) (node (lf 100344237589254090412032012) (lf 85221546786828) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 130307497500845) (lf 882782498147827724) (lf 130307497500845) (lf 130307497500845)) (node (lf 3359067) (lf 1062939679261327396) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1138699) (lf 98966985670680) (lf 140750776483888) (lf 1138699)) (node (lf 9002857885867424759956) (lf 963875879145439256) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 5973401685) (lf 1130504672546062372) (lf 5973401685) (lf 5973401685)) (node (lf 140204310192311) (lf 8560262105793049591822) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 5704458261) (lf 1080971124496269356) (lf 1153030369411907652) (lf 5704458261)) (node (lf 532541) (lf 1135012667535654942) (lf 532541) (lf 532541)) (node (lf 1843423) (lf 1130531062167699512) (lf 1843423) (lf 1843423)) (node (lf 141303419248833) (lf 6125057705276382412822) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 1368227) (lf 79166850662416) (lf 140753863868496) (lf 1368227)) (node (lf 1630279) (lf 7084369478396991160372) (lf 1630279) (lf 1630279)) (node (lf 7449927719) (lf 140753058881640) (lf 7449927719) (lf 7449927719)) (node (lf 3408183) (lf 7305658340891777351716) (lf 3408183) (lf 3408183))) (node (node (lf 1062952877763625100) (lf 9371864802941729341456) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1062970472097415308) (lf 1098963530625744908) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 140203907735727) (lf 9076770938758344933388) (lf 140203907735727) (lf 140203907735727)) (node (lf 3195245) (lf 9003074047650059616292) (lf 3195245) (lf 3195245)))))) (node (node (node (node (node (lf 90119) (lf 3342703) (lf 91264834207782) (lf 90119)) (node (lf 61026184060967) (lf 9298239956233342550032) (lf 61026184060967) (lf 61026184060967)) (node (lf 16040648847) (lf 738675560569667598) (lf 16040648847) (lf 16040648847)) (node (lf 17114718439) (lf 1153051256375050252) (lf 17114718439) (lf 17114718439))) (node (node (lf 11476787339) (lf 105564055535640) (lf 134148203872304) (lf 11476787339)) (node (lf 31339772796967) (lf 918844280247222296) (lf 31339772796967) (lf 31339772796967)) (node (lf 5973401673) (lf 90170356006948) (lf 5973401673) (lf 5973401673)) (node (lf 1112522164304265398) (lf 9076861011850404134926) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 10000416900) (lf 819750800632234030) (lf 1098986069003206724) (lf 10000416900)) (node (lf 499757) (lf 1008916274136809502) (lf 499757) (lf 499757)) (node (lf 1843297) (lf 140754334187576) (lf 1843297) (lf 1843297)) (node (lf 1157564758318907584) (lf 738672807629848598) (lf 1157564758318907584) (lf 1157564758318907584))) (node (node (lf 55528894341157) (lf 864770297587499024) (lf 9076861052532334362712) (lf 55528894341157)) (node (lf 14430052551) (lf 900818887158333492) (lf 14430052551) (lf 14430052551)) (node (lf 16577798375) (lf 1108015261108060268) (lf 16577798375) (lf 16577798375)) (node (lf 3309881) (lf 9002758795676143108132) (lf 3309881) (lf 3309881)))) (node (node (node (lf 1597587) (lf 3416479) (lf 7969885243834116915238) (lf 1597587)) (node (lf 26941189365777) (lf 810742494416699416) (lf 26941189365777) (lf 26941189365777)) (node (lf 12396716473473078722576) (lf 1062934733740933134) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 13577312605488510992464) (lf 7305649321597894688782) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 774698310208405636) (lf 138549404860440) (lf 1099009158747635760) (lf 774698310208405636)) (node (lf 9076653869361651925142) (lf 138546787287064) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 778333) (lf 882796796832153638) (lf 778333) (lf 778333)) (node (lf 1693418338057388088) (lf 8707601874500905631764) (lf 1693418338057388088) (lf 1693418338057388088))) (node (node (lf 117657878806662) (lf 1008906383028650038) (lf 1153052359644790852) (lf 117657878806662)) (node (lf 8523341879) (lf 1080987063388209182) (lf 8523341879) (lf 8523341879)) (node (lf 1925349) (lf 140754334285892) (lf 1925349) (lf 1925349)) (node (lf 3293455) (lf 972859988790083606) (lf 3293455) (lf 3293455))) (node (node (lf 10847144912193109418018) (lf 79170474590224) (lf 1153056760912593012) (lf 10847144912193109418018)) (node (lf 57730333810761) (lf 9371954895824997842998) (lf 57730333810761) (lf 57730333810761)) (node (lf 15638241481) (lf 9002677717688710758412) (lf 15638241481) (lf 15638241481)) (node (lf 3342661) (lf 828752496758816804) (lf 3342661) (lf 3342661)))) (node (node (node (lf 13221666949) (lf 107212047630352) (lf 1153052357631524902) (lf 13221666949)) (node (lf 12282405043) (lf 95663149137944) (lf 12282405043) (lf 12282405043)) (node (lf 65426915254343) (lf 85222083919892) (lf 65426915254343) (lf 65426915254343)) (node (lf 16577880275) (lf 140747018207246) (lf 16577880275) (lf 16577880275))) (node (node (lf 11745222795) (lf 112163272884254) (lf 7969885253729721565240) (lf 11745222795)) (node (lf 12953526453) (lf 918828887084204062) (lf 12953526453) (lf 12953526453)) (node (lf 1728715) (lf 101165472088112) (lf 1728715) (lf 1728715)) (node (lf 9445872513900345131228) (lf 7305793440084505690132) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1269899) (lf 1144024264971190339) (lf 9076843028238220197958) (lf 1269899)) (node (lf 106115624304824) (lf 7527136367765052981292) (lf 106115624304824) (lf 106115624304824)) (node (lf 7852597349) (lf 118757658394704) (lf 7852597349) (lf 7852597349)) (node (lf 3293473) (lf 9002893895968383074326) (lf 3293473) (lf 3293473))) (node (node (lf 3154468875) (lf 7084333429808762830864) (lf 3154468875) (lf 3154468875)) (node (lf 15772262603) (lf 1008923970718318676) (lf 15772262603) (lf 15772262603)) (node (lf 68726792429645) (lf 972854491231944716) (lf 68726792429645) (lf 68726792429645)) (node (lf 3244369) (lf 1153029267752779812) (lf 3244369) (lf 3244369)))) (node (node (node (lf 11208417415) (lf 1134996725959720976) (lf 1062957271447273520) (lf 11208417415)) (node (lf 93091568025198314593337364) (lf 900819985864507416) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 135804653068487) (lf 1044920335768289302) (lf 135804653068487) (lf 135804653068487)) (node (lf 8523800691) (lf 7969885230639977381902) (lf 8523800691) (lf 8523800691))) (node (node (lf 1204243) (lf 878297596391964716) (lf 1153049060304551992) (lf 1204243)) (node (lf 2056383) (lf 864791188308672542) (lf 2056383) (lf 2056383)) (node (lf 1024093) (lf 138005084799024) (lf 1024093) (lf 1024093)) (node (lf 9445881521099733975230) (lf 8560262109091584475156) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 532505) (lf 1135024762163740739) (lf 1071984262045827152) (lf 532505)) (node (lf 42336097181701) (lf 9372026947921477763116) (lf 42336097181701) (lf 42336097181701)) (node (lf 16443547845) (lf 1130534362850115672) (lf 16443547845) (lf 16443547845)) (node (lf 3457327) (lf 9076843001849941131286) (lf 3457327) (lf 3457327))) (node (node (lf 90673421238057828838834188) (lf 8265006115321614434320) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 130305886871749) (lf 1130511268005314572) (lf 130305886871749) (lf 130305886871749)) (node (lf 9298240007368015970476) (lf 891789697402585100) (lf 9298240007368015970476) (lf 9298240007368015970476)) (node (lf 3375457) (lf 8560262117887677497380) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 1138821) (lf 3457393) (lf 7231952430489609371686) (lf 1138821)) (node (lf 61026049777679) (lf 98959536406552) (lf 61026049777679) (lf 61026049777679)) (node (lf 130855441318030) (lf 85221681004558) (lf 130855441318030) (lf 130855441318030)) (node (lf 9372026984762366017710) (lf 8559955861018387841038) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 3020005387) (lf 109955995164696) (lf 1062968266563715120) (lf 3020005387)) (node (lf 65424767508503) (lf 1080973869248479256) (lf 65424767508503) (lf 65424767508503)) (node (lf 53332287332377) (lf 1130531060825522212) (lf 53332287332377) (lf 53332287332377)) (node (lf 7986913369) (lf 7305586274501646270484) (lf 7986913369) (lf 7986913369))) (node (node (lf 12080816260) (lf 95668451049518) (lf 8707836088069808390212) (lf 12080816260)) (node (lf 12953559213) (lf 112155823800350) (lf 12953559213) (lf 12953559213)) (node (lf 141302345474265) (lf 138001863278660) (lf 141302345474265) (lf 141302345474265)) (node (lf 3195139) (lf 9076536757075279380502) (lf 3195139) (lf 3195139))) (node (node (lf 10773348927598900822020) (lf 963849490866044944) (lf 8781713156148537688168) (lf 10773348927598900822020)) (node (lf 14430036103) (lf 1008905279020630068) (lf 14430036103) (lf 14430036103)) (node (lf 16040911047) (lf 1130538762373087342) (lf 16040911047) (lf 16040911047)) (node (lf 3473723) (lf 882795691481890852) (lf 3473723) (lf 3473723)))) (node (node (node (lf 4630618117) (lf 3539325) (lf 1044926379995037734) (lf 4630618117)) (node (lf 62125695688721) (lf 918828887084204056) (lf 62125695688721) (lf 62125695688721)) (node (lf 14430134419) (lf 1130537656418992142) (lf 14430134419) (lf 14430134419)) (node (lf 132507192107241) (lf 8781388847497343172622) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 918828891447050372) (lf 139646432993304) (lf 140753863868464) (lf 918828891447050372)) (node (lf 31339772813337) (lf 1135024762163740696) (lf 31339772813337) (lf 31339772813337)) (node (lf 778315) (lf 137999850012710) (lf 778315) (lf 778315)) (node (lf 2072827) (lf 8560036929110215540756) (lf 2072827) (lf 2072827))) (node (node (lf 1677910037) (lf 918839882200670272) (lf 1044943972181082182) (lf 1677910037)) (node (lf 12953575607) (lf 7084333445201925619756) (lf 12953575607) (lf 12953575607)) (node (lf 1925351) (lf 1130522267014070342) (lf 1925351) (lf 1925351)) (node (lf 3277079) (lf 1107967979624464406) (lf 3277079) (lf 3277079))) (node (node (lf 100617059360903) (lf 1134986279256309776) (lf 100617059360903) (lf 100617059360903)) (node (lf 128106595147973) (lf 1135012667535818816) (lf 128106595147973) (lf 128106595147973)) (node (lf 7449976939) (lf 738667307924226060) (lf 7449976939) (lf 7449976939)) (node (lf 3260743) (lf 8781478931584518651940) (lf 3260743) (lf 3260743)))) (node (node (node (lf 2617368583) (lf 878297594512916496) (lf 891813885987192880) (lf 2617368583)) (node (lf 16308920467) (lf 1135002771930857496) (lf 16308920467) (lf 16308920467)) (node (lf 103367511432038939215151174) (lf 1130537656821645332) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 8389566549) (lf 8560117990604973473806) (lf 8389566549) (lf 8389566549))) (node (node (lf 1140973581) (lf 123156241842206) (lf 972878680488017976) (lf 1140973581)) (node (lf 516147) (lf 1135001672419213342) (lf 516147) (lf 516147)) (node (lf 1663131) (lf 108862053597232) (lf 1663131) (lf 1663131)) (node (lf 9335178535360133824700) (lf 8707745989688981749780) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 2080563215) (lf 1080976073842098252) (lf 1153051260267364422) (lf 2080563215)) (node (lf 140750441922744) (lf 9371810775139363586092) (lf 140750441922744) (lf 140750441922744)) (node (lf 7315693637) (lf 129752774836304) (lf 7315693637) (lf 7315693637)) (node (lf 3309861) (lf 8560181045397803286550) (lf 3309861) (lf 3309861))) (node (node (lf 11745452171) (lf 7527082309176361648144) (lf 11745452171) (lf 11745452171)) (node (lf 1679437) (lf 9372081028500401651824) (lf 1679437) (lf 1679437)) (node (lf 132507057873069) (lf 140746883989516) (lf 132507057873069) (lf 132507057873069)) (node (lf 3424597) (lf 8707755005684329529380) (lf 3424597) (lf 3424597)))) (node (node (node (lf 13490069639) (lf 10938990616) (lf 140750642249776) (lf 13490069639)) (node (lf 134702322573461) (lf 1008906378532012056) (lf 134702322573461) (lf 134702322573461)) (node (lf 9076798002144061571222) (lf 1130537656955863062) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 8523800631) (lf 972855590743834638) (lf 8523800631) (lf 8523800631))) (node (node (lf 14161191059) (lf 900814494413422636) (lf 1153056756886061112) (lf 14161191059)) (node (lf 1400987) (lf 1144014369366392862) (lf 1400987) (lf 1400987)) (node (lf 1826911) (lf 17181925424) (lf 1826911) (lf 1826911)) (node (lf 141304359002305) (lf 9003056024455457079316) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 794689) (lf 1135030262339436640) (lf 1071986461069115472) (lf 794689)) (node (lf 97926681115943859833552900) (lf 7896026214343152943150) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1892455) (lf 1062977065811017832) (lf 1892455) (lf 1892455)) (node (lf 3309873) (lf 9076870023447705403414) (lf 3309873) (lf 3309873))) (node (node (lf 130303739076749) (lf 7527172381168909221904) (lf 130303739076749) (lf 130303739076749)) (node (lf 130305886822541) (lf 137998105182220) (lf 130305886822541) (lf 130305886822541)) (node (lf 69826572574767) (lf 1062926485121794060) (lf 69826572574767) (lf 69826572574767)) (node (lf 3162467) (lf 9076770951952484466724) (lf 3162467) (lf 3162467))))) (node (node (node (node (lf 1138823) (lf 3408249) (lf 7305793449980110340134) (lf 1138823)) (node (lf 105015105872015) (lf 112155286552600) (lf 105015105872015) (lf 105015105872015)) (node (lf 44535388905489) (lf 891797947900542990) (lf 44535388905489) (lf 44535388905489)) (node (lf 62129856946225) (lf 675618014800035854) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 81000834017446539126980612) (lf 5637693464) (lf 1071984262045827120) (lf 81000834017446539126980612)) (node (lf 93696104703966975552176150) (lf 963882476215304216) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 6510288969) (lf 1130534359360454692) (lf 6510288969) (lf 6510288969)) (node (lf 7986683961) (lf 1153003977911222292) (lf 7986683961) (lf 7986683961))) (node (node (lf 47830836387863) (lf 819754099167117364) (lf 1153040265016705092) (lf 47830836387863)) (node (lf 16980091053) (lf 1135019264605519902) (lf 16980091053) (lf 16980091053)) (node (lf 140752589668572) (lf 1130531062973005892) (lf 140752589668572) (lf 140752589668572)) (node (lf 3482023) (lf 747680006884605974) (lf 3482023) (lf 3482023))) (node (node (lf 12148056197) (lf 1143993478645219344) (lf 1153055660595642472) (lf 12148056197)) (node (lf 48933166964805) (lf 9371954894725486215220) (lf 48933166964805) (lf 48933166964805)) (node (lf 15503777959) (lf 140754334679156) (lf 15503777959) (lf 15503777959)) (node (lf 3440961) (lf 1044925280483147812) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1155205) (lf 3441023) (lf 140748629082150) (lf 1155205)) (node (lf 62126769446929) (lf 1080958476085461016) (lf 62126769446929) (lf 62126769446929)) (node (lf 48933972254741) (lf 738675560972320788) (lf 48933972254741) (lf 48933972254741)) (node (lf 132507124990184) (lf 747675606690611214) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 9961448974183116652550) (lf 98966985670686) (lf 7969876246530466807864) (lf 9961448974183116652550)) (node (lf 35737953542169) (lf 1144037459110920216) (lf 35737953542169) (lf 35737953542169)) (node (lf 1810643) (lf 1130531060959739942) (lf 1810643) (lf 1810643)) (node (lf 2072701) (lf 972858889278455828) (lf 2072701) (lf 2072701))) (node (node (lf 5972893719) (lf 1135012667535679552) (lf 140750776565830) (lf 5972893719)) (node (lf 17114325175) (lf 9297942734051098345516) (lf 17114325175) (lf 17114325175)) (node (lf 1990891) (lf 1130533262130511942) (lf 1990891) (lf 1990891)) (node (lf 3440925) (lf 7969822184643240591382) (lf 3440925) (lf 3440925))) (node (node (lf 1908903) (lf 6715389541134645952528) (lf 1908903) (lf 1908903)) (node (lf 15638012103) (lf 1135017065582329928) (lf 15638012103) (lf 15638012103)) (node (lf 16040943819) (lf 738667310071709708) (lf 16040943819) (lf 16040943819)) (node (lf 3424585) (lf 7305793448880598712356) (lf 3424585) (lf 3424585)))) (node (node (node (lf 4765048839) (lf 918813493921341456) (lf 1062950674377408560) (lf 4765048839)) (node (lf 29140480991253) (lf 900818886352863256) (lf 29140480991253) (lf 29140480991253)) (node (lf 135804250415315) (lf 137998776008726) (lf 135804250415315) (lf 135804250415315)) (node (lf 139104664576181) (lf 882783597659455502) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 5435957263) (lf 131948912074782) (lf 1098979471933440056) (lf 5435957263)) (node (lf 1564861) (lf 1008901980485435422) (lf 1564861) (lf 1564861)) (node (lf 6510321741) (lf 118757658394672) (lf 6510321741) (lf 6510321741)) (node (lf 14093884496544902398014) (lf 891794095449096212) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 532511) (lf 1144026468625399884) (lf 1153056757825585222) (lf 532511)) (node (lf 614467) (lf 918828887621337132) (lf 614467) (lf 614467)) (node (lf 6778560549) (lf 134150821412944) (lf 6778560549) (lf 6778560549)) (node (lf 3227943) (lf 1044917583902015510) (lf 3227943) (lf 3227943))) (node (node (lf 26941055131685) (lf 7084369458605781860368) (lf 26941055131685) (lf 26941055131685)) (node (lf 59928820162573) (lf 1130493675819008012) (lf 59928820162573) (lf 59928820162573)) (node (lf 139104396091565) (lf 9076626823570268815372) (lf 139104396091565) (lf 139104396091565)) (node (lf 3408215) (lf 1153030367264423972) (lf 3408215) (lf 3408215)))) (node (node (node (lf 1646725) (lf 107213926793240) (lf 1062958370958917680) (lf 1646725)) (node (lf 134702322458773) (lf 900825483422728216) (lf 134702322458773) (lf 134702322458773)) (node (lf 1777753) (lf 1130494776941264932) (lf 1777753) (lf 1777753)) (node (lf 140204310421687) (lf 1098956382189256718) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 1220629) (lf 94568939421740) (lf 8707755023276515573828) (lf 1220629)) (node (lf 1548349) (lf 963875879145439262) (lf 1548349) (lf 1548349)) (node (lf 6376054815) (lf 101165472284728) (lf 6376054815) (lf 6376054815)) (node (lf 141304224686305) (lf 9076861015148939018260) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 303139) (lf 1144046257687216240) (lf 1099009158747635792) (lf 303139)) (node (lf 8412634141899923931268) (lf 8855337970971087274030) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7047274535) (lf 1130537662458789992) (lf 7047274535) (lf 7047274535)) (node (lf 3506485) (lf 747687701318516772) (lf 3506485) (lf 3506485))) (node (node (lf 1062944631225090188) (lf 8265060158517142978576) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1062962225558880396) (lf 1130533258238197772) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 16175194347) (lf 8560262104693537964044) (lf 16175194347) (lf 16175194347)) (node (lf 3228009) (lf 9003056033251550101540) (lf 3228009) (lf 3228009))))) (node (node (node (node (lf 1204363) (lf 3187075) (lf 8707745999584586399782) (lf 1204363)) (node (lf 1071952929991475342) (lf 131948911771672) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 62127843385361) (lf 972862741193359374) (lf 62127843385361) (lf 62127843385361)) (node (lf 62129722695761) (lf 6125057700878335901710) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 95117487743109) (lf 123151745310744) (lf 1071986461069115440) (lf 95117487743109)) (node (lf 135802102669463) (lf 1144026463994478616) (lf 135802102669463) (lf 135802102669463)) (node (lf 15034163414) (lf 140754334023716) (lf 15034163414) (lf 15034163414)) (node (lf 7047159865) (lf 7305649324896429572116) (lf 7047159865) (lf 7047159865))) (node (node (lf 84023517546404981246148614) (lf 1080962877555081268) (lf 1153049061109858372) (lf 84023517546404981246148614)) (node (lf 4362592287) (lf 131948912214046) (lf 4362592287) (lf 4362592287)) (node (lf 876645) (lf 1130534361507938372) (lf 876645) (lf 876645)) (node (lf 3195149) (lf 828744798566744086) (lf 3195149) (lf 3195149))) (node (node (lf 8412526040113556504708) (lf 819734300642754576) (lf 1153055660864077932) (lf 8412526040113556504708)) (node (lf 57730333745223) (lf 1080963973643927606) (lf 57730333745223) (lf 57730333745223)) (node (lf 13282160193960349040712) (lf 639588118269378572) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3178821) (lf 1107975676205858852) (lf 3178821) (lf 3178821)))) (node (node (node (lf 10000375941) (lf 79167186206736) (lf 9076843010646034153510) (lf 10000375941)) (node (lf 11216124835161333678096) (lf 819750793317302296) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 102762974726248130400632852) (lf 1130504671472320532) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1990771) (lf 78070694674446) (lf 1990771) (lf 1990771))) (node (node (lf 9731956875) (lf 107215269134366) (lf 9002893914660080746552) (lf 9731956875)) (node (lf 11511056563710617616408) (lf 783720896249823262) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 1827027) (lf 1098969578946330662) (lf 1827027) (lf 1827027)) (node (lf 14020088513050138345532) (lf 8707691946493453205524) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 48932092846101) (lf 109956800512067) (lf 9002983994349209714758) (lf 48932092846101)) (node (lf 4362543153) (lf 8855247897879028072492) (lf 4362543153) (lf 4362543153)) (node (lf 1990819) (lf 1107994370387132486) (lf 1990819) (lf 1990819)) (node (lf 3408159) (lf 882787995705966614) (lf 3408159) (lf 3408159))) (node (node (lf 1908921) (lf 8264916043329066860560) (lf 1908921) (lf 1908921)) (node (lf 15638143177) (lf 9371909871923351961676) (lf 15638143177) (lf 15638143177)) (node (lf 62129722662989) (lf 828739301008605196) (lf 62129722662989) (lf 62129722662989)) (node (lf 3457357) (lf 8707745998485074772004) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1630343) (lf 963877532305375248) (lf 891820483057057840) (lf 1630343)) (node (lf 64325255864341) (lf 1080962874132037656) (lf 64325255864341) (lf 64325255864341)) (node (lf 135804250415303) (lf 1130512368188047382) (lf 135804250415303) (lf 135804250415303)) (node (lf 138554908754100) (lf 8781532962685419290638) (lf 138554908754100) (lf 138554908754100))) (node (node (lf 44533509398541) (lf 138551552344094) (lf 8707836081472738623544) (lf 44533509398541)) (node (lf 2056381) (lf 98961684070430) (lf 2056381) (lf 2056381)) (node (lf 8389369941) (lf 129752774836272) (lf 8389369941) (lf 8389369941)) (node (lf 141304358887647) (lf 1044916484390387732) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 6509813785) (lf 138546787287107) (lf 1098997064119550032) (lf 6509813785)) (node (lf 1663171) (lf 1008900880974118956) (lf 1663171) (lf 1663171)) (node (lf 15638241445) (lf 17181925456) (lf 15638241445) (lf 15638241445)) (node (lf 3375405) (lf 8560262110191096102934) (lf 3375405) (lf 3375405))) (node (node (lf 59926672416781) (lf 9371765723749927010320) (lf 59926672416781) (lf 59926672416781)) (node (lf 100344827885064449117683724) (lf 137998104920076) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 139104127393965) (lf 7969876222341210996748) (lf 139104127393965) (lf 139104127393965)) (node (lf 3391835) (lf 1071946878650286116) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1006739467) (lf 98960543219736) (lf 118753162035248) (lf 1006739467)) (node (lf 9002839869819446395028) (lf 1008911876090232856) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 48934106603545) (lf 882795697320525860) (lf 48934106603545) (lf 48934106603545)) (node (lf 135805189939383) (lf 9002983963562884136974) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 46732801155093) (lf 1135001675037114412) (lf 972885277557784644) (lf 46732801155093)) (node (lf 8389140541) (lf 1144019866924613662) (lf 8389140541) (lf 8389140541)) (node (lf 17114603743) (lf 1130533261190987832) (lf 17114603743) (lf 17114603743)) (node (lf 1157564759124345056) (lf 738672805482364950) (lf 1157564759124345056) (lf 1157564759124345056))) (node (node (lf 1400995) (lf 774698303697911824) (lf 8707908156658962727000) (lf 1400995)) (node (lf 12027736550504451858498) (lf 8264961099116549947444) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 7986798663) (lf 140754334580840) (lf 7986798663) (lf 7986798663)) (node (lf 3424567) (lf 747687703466000420) (lf 3424567) (lf 3424567))) (node (node (lf 1433647) (lf 963849490866536464) (lf 1433647) (lf 1433647)) (node (lf 16040681671) (lf 1130537656284774412) (lf 16040681671) (lf 16040681671)) (node (lf 16175194287) (lf 9003056020057410568204) (lf 16175194287) (lf 16175194287)) (node (lf 3244397) (lf 9076861023945032040484) (lf 3244397) (lf 3244397)))))) (node (node (node (node (node (lf 155659) (lf 3375473) (lf 1098969576328527910) (lf 155659)) (node (lf 61026184060943) (lf 9372080975723843518480) (lf 61026184060943) (lf 61026184060943)) (node (lf 16040845455) (lf 1130493675953225742) (lf 16040845455) (lf 16040845455)) (node (lf 140203773452463) (lf 1153055654421626892) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 13624270987) (lf 105557613084696) (lf 135247849717808) (lf 13624270987)) (node (lf 65424767508531) (lf 109956800512024) (lf 65424767508531) (lf 65424767508531)) (node (lf 48934106505241) (lf 137999715794980) (lf 48934106505241) (lf 48934106505241)) (node (lf 1144050110474928310) (lf 1153052356020912142) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 12080816274) (lf 864786796906020910) (lf 1107993268392165444) (lf 12080816274)) (node (lf 8389107757) (lf 1080973869248479262) (lf 8389107757) (lf 8389107757)) (node (lf 6510288977) (lf 891820488761327684) (lf 6510288977) (lf 6510288977)) (node (lf 1157563658807279808) (lf 7969732112650693017622) (lf 1157563658807279808) (lf 1157563658807279808))) (node (node (lf 10773132750418740527108) (lf 900799095143333904) (lf 9076897081329353392216) (lf 10773132750418740527108)) (node (lf 13490512007) (lf 918833285667848244) (lf 13490512007) (lf 13490512007)) (node (lf 15638257863) (lf 1130538762238869612) (lf 15638257863) (lf 15638257863)) (node (lf 3359035) (lf 9076545771971115532324) (lf 3359035) (lf 3359035)))) (node (node (node (lf 7158066364012550996100) (lf 3441021) (lf 8707755006783841157158) (lf 7158066364012550996100)) (node (lf 62125695688749) (lf 819749693805658136) (lf 62125695688749) (lf 62125695688749)) (node (lf 101553901350691461164236816) (lf 1130533258372415502) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 13577312605488510795824) (lf 738668409583337486) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 918813498284261508) (lf 138546787147800) (lf 1108016358136594480) (lf 918813498284261508)) (node (lf 9076626847213796245654) (lf 139646433132568) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 761939) (lf 1130511269750145062) (lf 761939) (lf 761939)) (node (lf 1693417238545760312) (lf 9002749779680795328532) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 117659959222418) (lf 1135007172595253302) (lf 1153055658179723332) (lf 117659959222418)) (node (lf 4228243487) (lf 1135030259721961502) (lf 4228243487) (lf 4228243487)) (node (lf 1990885) (lf 108862053679174) (lf 1990885) (lf 1990885)) (node (lf 3326223) (lf 1062931982679670806) (lf 3326223) (lf 3326223))) (node (node (lf 10847144907794593103878) (lf 963849490866094096) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 99135754527527676485877828) (lf 9372026953419035902006) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16175145161) (lf 7231799293808627335180) (lf 16175145161) (lf 16175145161)) (node (lf 3162439) (lf 7969822192339821985828) (lf 3162439) (lf 3162439)))) (node (node (node (lf 13221798021) (lf 774708755769425936) (lf 9076897053841562697766) (lf 13221798021)) (node (lf 12148170899) (lf 963865983540641816) (lf 12148170899) (lf 12148170899)) (node (lf 48934106488855) (lf 1130531059751780372) (lf 48934106488855) (lf 48934106488855)) (node (lf 16309182643) (lf 7231952417295469838350) (lf 16309182643) (lf 16309182643))) (node (node (lf 11745222791) (lf 5637693470) (lf 8560181064089500958776) (lf 11745222791)) (node (lf 105565532897460) (lf 94563637493790) (lf 105565532897460) (lf 105565532897460)) (node (lf 2056403) (lf 138001057775664) (lf 2056403) (lf 2056403)) (node (lf 9445872513900345131196) (lf 882786896194338836) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 172045) (lf 112155823800387) (lf 1153049061244076102) (lf 172045)) (node (lf 1153027620231151800) (lf 864785692092792876) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7047258181) (lf 138003205521488) (lf 7047258181) (lf 7047258181)) (node (lf 3178789) (lf 9076680872263355498518) (lf 3178789) (lf 3178789))) (node (node (lf 11745468587) (lf 7527055287578597376016) (lf 11745468587) (lf 11745468587)) (node (lf 13758980235) (lf 1135030259721961556) (lf 13758980235) (lf 13758980235)) (node (lf 68726792233005) (lf 1044912086343614476) (lf 68726792233005) (lf 68726792233005)) (node (lf 3293521) (lf 891802891542118436) (lf 3293521) (lf 3293521)))) (node (node (node (lf 13355901063) (lf 1135014318145765392) (lf 1071964470836232240) (lf 13355901063)) (node (lf 134702591025331) (lf 918834384642424856) (lf 134702591025331) (lf 134702591025331)) (node (lf 135804116066455) (lf 1130531059885998102) (lf 135804116066455) (lf 135804116066455)) (node (lf 7986896951) (lf 8560181040999756775438) (lf 7986896951) (lf 7986896951))) (node (node (lf 1543675923) (lf 810742501865848876) (lf 9003074058645175894072) (lf 1543675923)) (node (lf 1466539) (lf 900819985864507422) (lf 1466539) (lf 1466539)) (node (lf 15101305037) (lf 135250333057072) (lf 15101305037) (lf 15101305037)) (node (lf 9445881521099197104318) (lf 8707836061681529323540) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 794649) (lf 1144031961552699459) (lf 1099005860212703312) (lf 794649)) (node (lf 97926681115943860034904130) (lf 9372080991117006307372) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 16443547813) (lf 1130537661385048152) (lf 16443547813) (lf 16443547813)) (node (lf 3178801) (lf 1153049058022850582) (lf 3178801) (lf 3178801))) (node (node (lf 130303739125925) (lf 8855301925681393827856) (lf 130303739125925) (lf 130303739125925)) (node (lf 112713566560397) (lf 891797947766325260) (lf 112713566560397) (lf 112713566560397)) (node (lf 9298226494919463764140) (lf 8707754992490189996044) (lf 9298226494919463764140) (lf 9298226494919463764140)) (node (lf 3408225) (lf 8707836070477622345764) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 1204357) (lf 3482023) (lf 828753596270444582) (lf 1204357)) (node (lf 91277957943850287122169894) (lf 100059182252056) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 130856783528078) (lf 1130504671069667342) (lf 130856783528078) (lf 130856783528078)) (node (lf 1974385) (lf 6051207674188580175886) (lf 1974385) (lf 1974385))) (node (node (lf 3020038157) (lf 109964249595928) (lf 1098997064119550000) (lf 3020038157)) (node (lf 65424633159703) (lf 1135017065582231576) (lf 65424633159703) (lf 65424633159703)) (node (lf 5973385289) (lf 1062939682415673380) (lf 5973385289) (lf 5973385289)) (node (lf 7986913337) (lf 675621313334919188) (lf 7986913337) (lf 7986913337))) (node (node (lf 1237015) (lf 1008901984982138926) (lf 8781623064364780814404) (lf 1237015)) (node (lf 16980123837) (lf 963882476215304222) (lf 16980123837) (lf 16980123837)) (node (lf 1153045214564942040) (lf 972885282054144068) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3252619) (lf 1153011674626949142) (lf 3252619) (lf 3252619))) (node (node (lf 12148121765) (lf 1008885487810838544) (lf 9076861061328427384936) (lf 12148121765)) (node (lf 8486466154191170060422) (lf 1135006070466052148) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16040911015) (lf 140754334629998) (lf 16040911015) (lf 16040911015)) (node (lf 3522875) (lf 891802890870849572) (lf 3522875) (lf 3522875)))) (node (node (node (lf 2483200005) (lf 3359103) (lf 1062940778772955174) (lf 2483200005)) (node (lf 35737416605713) (lf 94563637493784) (lf 35737416605713) (lf 35737416605713)) (node (lf 16309182611) (lf 1130538755930636302) (lf 16309182611) (lf 16309182611)) (node (lf 141303419363565) (lf 9002749776382260445198) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 918828891648401540) (lf 94568939094046) (lf 140753998102576) (lf 918828891648401540)) (node (lf 3825655861) (lf 1144031961552699416) (lf 3825655861) (lf 3825655861)) (node (lf 680011) (lf 972868789379727398) (lf 680011) (lf 680011)) (node (lf 2089211) (lf 828743699055116308) (lf 2089211) (lf 2089211))) (node (node (lf 31337759301653) (lf 105558753960000) (lf 1062958370958999622) (lf 31337759301653)) (node (lf 12953575599) (lf 7379481350381815316524) (lf 12953575599) (lf 12953575599)) (node (lf 1990887) (lf 1044943975603830854) (lf 1990887) (lf 1990887)) (node (lf 3424537) (lf 140747555078166) (lf 3424537) (lf 3424537))) (node (node (lf 8486322024707295297670) (lf 1143993478645268496) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 13490512069) (lf 9298167925027583557696) (lf 13490512069) (lf 13490512069)) (node (lf 16040960235) (lf 6789140486433576091660) (lf 16040960235) (lf 16040960235)) (node (lf 3293511) (lf 9002839860469435924516) (lf 3293511) (lf 3293511)))) (node (node (node (lf 4764852231) (lf 810737552788455440) (lf 101160438923312) (lf 4764852231)) (node (lf 1482805) (lf 1144009971319816216) (lf 1482805) (lf 1482805)) (node (lf 103366625961301253300994070) (lf 738675561106538518) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 8389566517) (lf 8707691943194918322190) (lf 8389566517) (lf 8389566517))) (node (node (lf 26939175854093) (lf 123151745310750) (lf 1044936275599687736) (lf 26939175854093)) (node (lf 516139) (lf 864786790262095902) (lf 516139) (lf 516139)) (node (lf 9224371956932425629850) (lf 138001997414448) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 2089087) (lf 9002893894868871446548) (lf 2089087) (lf 2089087))) (node (node (lf 10551960982613777367054) (lf 1135019267223158860) (lf 1153052359779008582) (lf 10551960982613777367054)) (node (lf 140750441906360) (lf 7527172396562072010796) (lf 140750441906360) (lf 140750441906360)) (node (lf 7315693605) (lf 138004547862608) (lf 7315693605) (lf 7315693605)) (node (lf 3326245) (lf 9076689879462610255894) (lf 3326245) (lf 3326245))) (node (node (lf 15772016811) (lf 810727103401459728) (lf 15772016811) (lf 15772016811)) (node (lf 59928551710789) (lf 698136016963354636) (lf 59928551710789) (lf 59928551710789)) (node (lf 130307900154029) (lf 7231952416195958210572) (lf 130307900154029) (lf 130307900154029)) (node (lf 3473749) (lf 8781541981979301953572) (lf 3473749) (lf 3473749)))) (node (node (node (lf 1646727) (lf 4496539672) (lf 108857020432432) (lf 1646727)) (node (lf 134702591025317) (lf 1080963973643681816) (lf 134702591025317) (lf 134702591025317)) (node (lf 9076770979996205891734) (lf 1130538756467507222) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 7986667575) (lf 1044913185855504398) (lf 7986667575) (lf 7986667575))) (node (node (lf 12013723795) (lf 900827139401121836) (lf 891820483728162884) (lf 12013723795)) (node (lf 2056363) (lf 900825483422728222) (lf 2056363) (lf 2056363)) (node (lf 6510338135) (lf 882806692436803640) (lf 6510338135) (lf 6510338135)) (node (lf 141304358904033) (lf 9076843000750429503508) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 4362280977) (lf 1144037461594194016) (lf 1099008059235991632) (lf 4362280977)) (node (lf 125907840344261) (lf 8264961095818015064110) (lf 125907840344261) (lf 125907840344261)) (node (lf 7449944167) (lf 1130533264412213352) (lf 7449944167) (lf 7449944167)) (node (lf 3375413) (lf 1153052356557783062) (lf 3375413) (lf 3375413))) (node (node (lf 130304812884109) (lf 7896107262643771342864) (lf 130304812884109) (lf 130304812884109)) (node (lf 130306960629901) (lf 1044920335097200652) (lf 130306960629901) (lf 130306960629901)) (node (lf 110621361578709332567834670) (lf 1071933684510752780) (lf 110621361578709332567834670) (lf 110621361578709332567834670)) (node (lf 3195235) (lf 1153040262869221412) (lf 3195235) (lf 3195235))))) (node (node (node (node (lf 1204359) (lf 3424633) (lf 882796791798988838) (lf 1204359)) (node (lf 131403384938639) (lf 5637390360) (lf 131403384938639) (lf 131403384938639)) (node (lf 62128917192781) (lf 1130512367651176462) (lf 62128917192781) (lf 62128917192781)) (node (lf 62129856913489) (lf 8781325797102559870990) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 95117487743115) (lf 13086916632) (lf 1099005860212703280) (lf 95117487743115)) (node (lf 93696104730989123407757334) (lf 1008918473160097816) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 6510288921) (lf 1098968479434702884) (lf 6510288921) (lf 6510288921)) (node (lf 7852597337) (lf 6125057704176870785044) (lf 7852597337) (lf 7852597337))) (node (node (lf 47832447000599) (lf 98966985932852) (lf 8707908145663846449220) (lf 47832447000599)) (node (lf 1564735) (lf 1144026463994478622) (lf 1564735) (lf 1564735)) (node (lf 140752589668568) (lf 1062957274601717828) (lf 140752589668568) (lf 140752589668568)) (node (lf 3514795) (lf 8781397859094644441110) (lf 3514795) (lf 3514795))) (node (node (lf 15369412773) (lf 774698303697960976) (lf 1153056760107286632) (lf 15369412773)) (node (lf 57729259987013) (lf 9298239976024551850036) (lf 57729259987013) (lf 57729259987013)) (node (lf 1908841) (lf 140754334695542) (lf 1908841) (lf 1908841)) (node (lf 3473729) (lf 1062939679261065252) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1220741) (lf 3473791) (lf 8560262118987189125158) (lf 1220741)) (node (lf 11215908654132681342992) (lf 1135001672419213336) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 64327135043605) (lf 1130493676355878932) (lf 64327135043605) (lf 64327135043605)) (node (lf 140753663541484) (lf 7231871352502177021966) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 9961448981879765196810) (lf 100066497314846) (lf 8560172056890246201400) (lf 9961448981879765196810)) (node (lf 4362543157) (lf 1135039055815114776) (lf 4362543157) (lf 4362543157)) (node (lf 1810635) (lf 1062940781927301158) (lf 1810635) (lf 1810635)) (node (lf 14020088513050675347548) (lf 1044916484390125588) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 48932092846103) (lf 1144019866924638272) (lf 8560262136579375169606) (lf 48932092846103)) (node (lf 17114325167) (lf 7084360466799689891884) (lf 17114325167) (lf 17114325167)) (node (lf 1925315) (lf 1130534361642156102) (lf 1925315) (lf 1925315)) (node (lf 3490077) (lf 8707691947592964833302) (lf 3490077) (lf 3490077))) (node (node (lf 1515685) (lf 7084324422609508073488) (lf 1515685) (lf 1515685)) (node (lf 128107668906181) (lf 8265105225299742343240) (lf 128107668906181) (lf 128107668906181)) (node (lf 9224444023324234301610) (lf 7969732107153134878732) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3457353) (lf 882795692287361060) (lf 3457353) (lf 3457353)))) (node (node (node (lf 1171591) (lf 918823943845543952) (lf 1071957873766367280) (lf 1171591)) (node (lf 64324987412517) (lf 918833285130780696) (lf 64324987412517) (lf 64324987412517)) (node (lf 119311441748119) (lf 1130504671606538262) (lf 119311441748119) (lf 119311441748119)) (node (lf 139104664461493) (lf 7969876223440722624526) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 44533509398543) (lf 131954482479134) (lf 1107986671322398776) (lf 44533509398543)) (node (lf 1548467) (lf 1080959575597105182) (lf 1548467) (lf 1548467)) (node (lf 8389402717) (lf 138003205521456) (lf 8389402717) (lf 8389402717)) (node (lf 14093884496544365527102) (lf 8560181044298291658772) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 794655) (lf 117653516222531) (lf 1044953867785797712) (lf 794655)) (node (lf 680003) (lf 8855355984270085161004) (lf 680003) (lf 680003)) (node (lf 15906709733) (lf 138005084799056) (lf 15906709733) (lf 15906709733)) (node (lf 3260711) (lf 1062931982679932950) (lf 3260711) (lf 3260711))) (node (node (lf 24741897609229) (lf 7527091316375616405520) (lf 24741897609229) (lf 24741897609229)) (node (lf 59928551661581) (lf 747682759690207244) (lf 59928551661581) (lf 59928551661581)) (node (lf 132507057627309) (lf 1153022669072302092) (lf 132507057627309) (lf 132507057627309)) (node (lf 3424599) (lf 972867685371740196) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1646737) (lf 95660598911000) (lf 1098987168514752560) (lf 1646737)) (node (lf 6936804533563976614036) (lf 918839882200645656) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 53332287348821) (lf 90170355744804) (lf 53332287348821) (lf 53332287348821)) (node (lf 135805995245751) (lf 1107963581578215438) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 3556941843) (lf 1008900885470511148) (lf 8781541999571487998020) (lf 3556941843)) (node (lf 4362575925) (lf 1008911876090232862) (lf 4362575925) (lf 4362575925)) (node (lf 8523603999) (lf 138001057972280) (lf 8523603999) (lf 8523603999)) (node (lf 141304224686273) (lf 1153051256911921172) (lf 141304224686273) (lf 141304224686273))) (node (node (lf 319523) (lf 1144046255204073539) (lf 1108016358136594512) (lf 319523)) (node (lf 1026930679425286276) (lf 8855355985369596788782) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7986864231) (lf 1108013062084804712) (lf 7986864231) (lf 7986864231)) (node (lf 3522869) (lf 6789149506826970382372) (lf 3522869) (lf 3522869))) (node (node (lf 1062952877763674252) (lf 8855355968876922372112) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 1062970472097464460) (lf 1071941932861472780) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 16175194343) (lf 8707836057283482812428) (lf 16175194343) (lf 16175194343)) (node (lf 3309929) (lf 9076843009546522525732) (lf 3309929) (lf 3309929))))) (node (node (node (node (lf 1335435) (lf 3219847) (lf 9002893904764476096550) (lf 1335435)) (node (lf 1071961176664260750) (lf 138546786844696) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 12396716473473078755400) (lf 1130522263255973902) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 62129722695729) (lf 738668407435853838) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 112709673787525) (lf 123158389325848) (lf 1099008059235991600) (lf 112709673787525)) (node (lf 135801968320663) (lf 117653516222488) (lf 135801968320663) (lf 135801968320663)) (node (lf 14564376776) (lf 91269867372582) (lf 14564376776) (lf 14564376776)) (node (lf 1693418338862825560) (lf 738671708118220820) (lf 1693418338862825560) (lf 1693418338862825560))) (node (node (lf 118209782145171) (lf 1135006073083625524) (lf 9003074065242245660740) (lf 118209782145171)) (node (lf 8523358271) (lf 138546787287070) (lf 8523358271) (lf 8523358271)) (node (lf 876647) (lf 1130537660042870852) (lf 876647) (lf 876647)) (node (lf 3244301) (lf 882787994900496406) (lf 3244301) (lf 3244301))) (node (node (lf 1368103) (lf 864770297587548176) (lf 1153056760375722092) (lf 1368103)) (node (lf 48933703852101) (lf 1135007169977679926) (lf 48933703852101) (lf 48933703852101)) (node (lf 16175145191) (lf 5534689831825006821388) (lf 16175145191) (lf 16175145191)) (node (lf 3195205) (lf 140748494602276) (lf 3195205) (lf 3195205)))) (node (node (node (lf 11074117765) (lf 89619861536784) (lf 1153049059096592422) (lf 11074117765)) (node (lf 11216124835161333661712) (lf 864786790262095896) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 102762974708232082422267924) (lf 882790749048438804) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 16577896691) (lf 1044913185855242254) (lf 16577896691) (lf 16577896691))) (node (node (lf 96216999387271) (lf 109955994902558) (lf 9076680890955053170744) (lf 96216999387271)) (node (lf 106115288719541) (lf 810742494416699422) (lf 106115288719541) (lf 106115288719541)) (node (lf 1827019) (lf 1130537658029604902) (lf 1827019) (lf 1827019)) (node (lf 114852565098911132447113276) (lf 9002839851673342902292) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 5973155865) (lf 963880277192015939) (lf 1153040265150922822) (lf 5973155865)) (node (lf 11806208975238779568176) (lf 9297969755648862617644) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 8929278100447367282850) (lf 1130538759688732742) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3490079) (lf 7969876227838769135638) (lf 3490079) (lf 3490079))) (node (node (lf 127555698213028) (lf 8855211853688846254096) (lf 127555698213028) (lf 127555698213028)) (node (lf 1044953874296258756) (lf 9298167931624653324364) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 68727060930637) (lf 882782497342357516) (lf 68727060930637) (lf 68727060930637)) (node (lf 3490125) (lf 8781532974780047196196) (lf 3490125) (lf 3490125)))) (node (node (node (lf 10134610055) (lf 1008895936393117712) (lf 107757508788272) (lf 10134610055)) (node (lf 64324987297813) (lf 1135006070465789976) (lf 64324987297813) (lf 64324987297813)) (node (lf 119311441649815) (lf 85222218137622) (lf 119311441649815) (lf 119311441649815)) (node (lf 134706416615604) (lf 9002893891570336563214) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 5436219409) (lf 139648916504606) (lf 9076770962947600744504) (lf 5436219409)) (node (lf 1564851) (lf 1008905279020367902) (lf 1564851) (lf 1564851)) (node (lf 761941) (lf 138004547862576) (lf 761941) (lf 761941)) (node (lf 141304358887615) (lf 1062930883168305172) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 4362330129) (lf 139648916504660) (lf 1108004263508508752) (lf 4362330129)) (node (lf 1728707) (lf 1080958476085788716) (lf 1728707) (lf 1728707)) (node (lf 16443613413) (lf 1044953871208480856) (lf 16443613413) (lf 16443613413)) (node (lf 3391789) (lf 8707836062781040951318) (lf 3391789) (lf 3391789))) (node (node (lf 59926403915789) (lf 7379562399781945344016) (lf 59926403915789) (lf 59926403915789)) (node (lf 100344827939109294114947084) (lf 828747552983023628) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 9298240007368016167116) (lf 8707745985290935238668) (lf 9298240007368016167116) (lf 9298240007368016167116)) (node (lf 3440987) (lf 1098968476817162276) (lf 3440987) (lf 3440987)))) (node (node (node (lf 9597722763) (lf 100066497314840) (lf 127550328799280) (lf 9597722763)) (node (lf 9002857884217955877012) (lf 1080969471201902616) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 53332287348809) (lf 1130511269615927332) (lf 53332287348809) (lf 53332287348809)) (node (lf 1144050111280365782) (lf 9003056021156922195982) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 5704687637) (lf 1144008874291871788) (lf 1044942872669454404) (lf 5704687637)) (node (lf 4094074925) (lf 918844280247222302) (lf 4094074925) (lf 4094074925)) (node (lf 1827031) (lf 1130534360702631992) (lf 1827031) (lf 1827031)) (node (lf 1157564759124345024) (lf 6789140491931134230550) (lf 1157564759124345024) (lf 1157564759124345024))) (node (node (lf 1466531) (lf 783705503086870544) (lf 9003056061838852423768) (lf 1466531)) (node (lf 12027736542807803314182) (lf 7527136372163099492404) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 7986798631) (lf 1071986464089030764) (lf 7986798631) (lf 7986798631)) (node (lf 3178809) (lf 7969741127546529169444) (lf 3178809) (lf 3178809))) (node (node (lf 26941189349415) (lf 1134986279256752144) (lf 26941189349415) (lf 26941189349415)) (node (lf 13624729743) (lf 1107970729880502284) (lf 13624729743) (lf 13624729743)) (node (lf 17114718443) (lf 9076842996352382992396) (lf 17114718443) (lf 17114718443)) (node (lf 3162479) (lf 1153055656032239652) (lf 3162479) (lf 3162479)))))))
set_option maxRecDepth 524288 in
private def p33609 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4a3611f8bfb251720743b352899aaa423a943d2851b22036c6e5528581be03646f85283a4e21f02417c82f10621f22940c1c70431313668082591899495e32083eb07ca0fb42ee85610c5e34e492b46478d5e1b7436f91dd05e6133c323853ea4af0d6490d86af0dba1b7c92b84cf0022008c29e91dd061a1c1c288843109360dda90dc6ff0c1a0c3490d525786b214fc35886dd099e10bc92b81c9007649fe1bb8027075e49f602b840aa4b3209c3e6c8190f99495e36e81f1061a1c1c923cd550a213646842868b210d35561ac83b91a7b00ec1bb4d3987d60f942ee856106b218bc0bc81eb03ce14fc3588d3d0dba1b7c69c4d3d8d621bf430691b509f634e61798647099d32f636d858b0dfe1bf4306830d038e13ec0f8817917ff14fc3588645099d19061f283ed0bba0f342b0835903a6026c3178143028a0b6c17182ed098607c40bc8047243e012432086db0b161c3e92c853e8c83132417882e90c92190429f856d0b1e16343878ce31aaa364465e8d390c4603641cd8bfb0e161d9c3e08bfe97f70d4c0bb8bfa8e1f15143458d591a7a339c06d839b0c4616743fa870f0ed61f145ffc23f084e0cec282870697f71d443d381a90cde0e02320cbfb0d162ffa04dc62f0abe1b042ef85e101360fb41f283eb0c821abc92383ed0d82157c33082ed23a5493e0c081f08c831bfc32086fca4970edc2d446418de6493c28586610cb2190417182ed061a492c8ef46438c86196292ac8310f0d026e2af862f0d82177c04d92550dbe495a93dc31b067d49e641388178d461c4e3898816a4ef0bf435c527589ae1ada939c35106d10df61a9837ca4e320743d3526f82a22b52936c157141549ae25d84cd07e549a60ba818aa4cf05a40b18a7e8d731aa435c526181b2037c6f5524580b201e2133c97b02aa261204dd2550dba099c2af862f0d82177c2f080a307d2026c1f792450286196429d853d24c2009a932c05700ba102a930c6db0dba1324930526389be1ade35486b6a4c3016402e806f24bf11cc24f525d8d520c0c35c525b8b0616a292ac2670c5e157c36085e10bbe1bf4285850d24aa050c0a282e305da13341f980a30cb24966297853b0a7a183401380c7043201a420552558d8218bc37e850d0a1648442af83e9248b1964320c6b12489099e317855f0d82177c13386fd09ce493a133c55f0c5e1b0436e86df04ce12ec288925484cf1b7c36e86af0c5e157c36085e10bbe49641f483ef03d207bc28884cf05e61c1c320834504ce196a92cc6df0abe18bc36085df24af483c27392558e0e46a4330525386a2151c1d08368a4a31c7c3a552498abe1962923c6c10abe18bc1f283eb2492493c36e9246a49f1bf4926c4fb0a21492e13781f0a4931b0431792490a161b7437e52498abe0f941f592478cb2491632084cea48709642a4802f031902160e38085019149060748104815702ac00680aea47f1abc280867b0dc948f6355866b0da11b2e18385c70d7912a6357833109fa1bcc372858b061e13a436585af02190f8e27e923c87bb0f7425483e2a36313842df91b0a47b1abc379923b86621b9a91cc16302d229f21a7c4eb0d95043635686c90d9618fc2af853e820f041c007810c869b0d3c16a834ca46f01141b95235a35a1f92397c8190e5d414e84590530d2a4262919d23320a21a4c84852338d3a1a4482d5231866e1ba2917c55b06e148b62a4818aa45711741c75229853e4852109c08504260322913c5910c7e0a74342501384960bca808d0110d22404a81dc69d0d2640ea912c2450545488e91190cd219e1a4486b5223a446455c34a9168a4471a74349915ea44303a409446e98d5e1ba23c1c8030f05487e1ac8179008e009a90ec56107d60de290dc1c703e130ae3f887ff903a1ffa614cc2b1852133a90cc569008e0dd290bc7e30f451d2640f8748a42b18fc342474f81d2010c13a81088e231c443a74089828a0222909c58d0b2a086a908c4e7241f0f0c1f9520d82f606ba905c0e9024548260e3821ea40f1abc281860b0dcd48160bd8595035d1c7e408871ea4070c3c1a547fd90221ff2900c63f0cb12d2627383f28eef1bb42ee8b488e331c643bb51ff8d5a1b2a8fec81f0f3d1f4e41887d28ebf20943af51fb90461f9a8fcc7d3106220823ecc7eb0fb147de38987d6a3eb1e8c3f1874c8dc71abc37151f38f3e207c3f951f18c9e0c0c35d51ef8b5e17828f6c80d0c4d47ae3b98819104d47a60e3821aa3cf16142d451e58e2e20aa8f1c58b0d0120364178831100d1c5638a880ca3930c148e451e1a35a20828efc30d0689475618091d4a3bb05f40bf82f2a3b7071c0fb51d9878e133a8ebc6ad062a177436651c18d52470238dc71b0ef20a4a8eac6a909ca193c35d4733904a1cca8e9c18f062207c23b8c8250ee147461ae835f099d473e1218264a39b11ec214843ca39717040f151c989ca170435e51c78d520adc327833f0d72208c3c951c582ca05a44c351c384860a4a8e0c4e50d7546fe2b28376a37b1d1c8ddc81d0ea146e641d833f0f331c643cc47ed8e161fb429051b78dae20dc3b2c80f0ec946d619b832f0dfd1d8e4188762a36703a401351b18c4e1af44048823904a208a39dc8310e7546be41c873f8fd61cfa8d6c831105d46ae16b82a2a3530b1418583448e6f0b3c0f147178e2e1cda8d3c3c90811) (ReplayFast.packedGroup 6 0x46e025814d0235490e0ba9242a56301742c68459071d495e0bb9256a55f1b042ef83c307e6139c25152ad8eaa4aae4088722a55314ec29792a788be0e3a952c00f0016048a930c00b0249495e2ba80510351481e0bb80e7025e0a240d4811d0eae0a06401872c84fb0a0416b827ca0a713fc1c284689cff13e42884e7d89f61452330c5030bf21b82095c337240d049e0958017024d19761e1840a8bd31984293865c8bcb17a429285e49ca313a437a85149c9b20a43b0c80f0ec136763278651175903360e18210810b021428c40af853e0a740df40a980fe0292042c0af010a0ee41dd807500ee145c93f86f906860c2c82980a90c7e159432d40a9819a02a46ce40af810a0ee41d783bb00de01d403b8519015e49fa054c07f253602a2057c0af058a145c37d86f30df213ec28884b709ce058c72685eb0811393694b81531c9a08cc50440af8a2e49fc1a286f30df60cbc0574e4d943a28345108a09143e285420c82ff0d5646c2725c3330541366e29e8026819b498406a80cd1b3519060748124815f02bc06483cb249a13ec20486411bf3148c292860c815f02bc9264d9b9c96393434b8e50819b033434e86991cf9033673d869b1cfd02be2738641015e15940668df91b3603546e840cd819a036c92b8e6ea547130420551b784221aac8db426d84da040a6fec56123dd37e66fe8df90d3237d26fec69d0d3637f2949c70b0fe1498692b916722ae1a6c867418b82ea00ac0ef818aa4af495c8ae86992199495e34e869721a9371e07481089b3b367406d80df1b8e371434b8dca9b3b4a4c06c92611bd21a5c6f84d999b32495c6ce80d91c794a8603f80c8a53f13fc267470180fe02a2343c6af0d5a1c02341c6830a5e1a1a94ed0812106184483f525585a649544104085810a1462720c17b035f164c0d74085810a0ee403a80771c824a6e273924ca53306cc10d529782c6054c50e4e41861a39049265295865e4822949d08520fe1a5c83e4e4186b2190490e85691c814a3e259928e810b0ee49438085075e4a4627d8511251f12dc204464186b21902042c0850a4a0ee41ac80750a324934320c4e706f1021604283b90a2e14660b592928a2f14642598516810b0ee41d783bb00de01d403b864124fe0c3494782e123520d140db82c3010920ee41d878f85a61e6c3c7477d90321df26c8c66f0cd629ca1f3c58b0db61a021b7c3590aca0de2042c30d03f60d6490d8e4107ce0dbc08382e705da05f404292910a5e162c32f8d90a51f49fc1868641075e01bc03a807703e607dc0db818f251e01fc041816b081613ec949c16302a6286a947c30d068a0cbc90f80c9014e0f9c083840b065a0b8c16f84bd251d4a4629f842f08164a3e27f812b01e539060f981fb0392029a71fc6810cfe0a7c2354d919b22035406f8e411c7e1a2c721528d8dbe4a26197860ca50f05ac91c527f82d2058c0a98a10a4af034c0668dc2a49701fc0535247828a029a320c56106b201d432083789b2336440698e6f1cda1a5c73a52338802133a6c8cd9120fd366606a80db01be3662829d22301be48cc829521b82fa0724013519392f6055c4c75187a352040a8bcc28b0351454610189c4a1330cbc1a2470b8e1640f63d3837ea073006429f4eef8b020dfe1a9837e86e30d641b84e818986102a6ffc35300aa0e026fdc35900760de2387c24505e51a360bd858f0a7d191e0788457086119062b0862f1bf60fac2ee85610c5e45e41f585dd0ac218bc84c870f01361904323856100760d646aa868d075e0dda346d1430d1a44da65ec4fb08151c3e186834507ca0fb42ee85610c5e1b743878d3922a20dec205470f80760d6403b83768c8f19041f583e507da17742b08359013618bc81c870f197a191c299856d0b06163c2c68d791bfe464c81e914500aa00ec84c830d22f20d1474086dd01c6072402b8027028e3bbc0768407099d45e636f86fd09f6491a740c30d02ee37fc0e983450dba079c7fb802b0aa6062c3a3870b0ea2069c1018e811a73015c04246dd836e07c2323c09b06b215841f686410c5e17741f283eb0e1e32f469c921b0d5e1b7436f84cf22f2191c8ee81c90a7e10bc3b6918693a3492c4e8864d139d492e327865113fd461e6ff9187008a051c777518786b249fa8bcc4cf06220c343838511249637fc0a38eef008a03b40854cbd85b60ba417682f1099235dc0f886490b0605e429f470f86b21b6c2c58cbd2436050c0a282e305da130c0bc80470e1d40e632083eb0bba158431790390986339c36d858b0dfa14449258cd8a1331c1c37f86dd248d40e631783590ac217741f683e507d632f432090991bf7160c3b6c3bb0b5119061f583e507da17742b0835903a6026c3178641197a495c2b6858f0b1a40e43b690ab0d2e3554848476da0721db42a286971bf635548af4dfb80760d646fd839106ed37ee8a886231aaa14446fd870701ba0cec2ce823f0fea1dae408876aa2a31b7427d86fca27b16740d387c7a3761fc23b6c3cd22f245449438623073644f436e86ff0dfa0cec282823f084e1db43f187c6a27b45e401d83591aaa0ddc28891870a0e01dc50150398d161a449439289251e1b74348868b00760d646aa83770a22457489e903907221c1c311805506764a32947c6910d1600ec1ac86ff067635541bb915d227a40e41c8862300aa)) (q (ReplayFast.packedGroup 6 0x3df402a8fa51e0a16cc3a9881f0e52160474f812f240e00c407384430b6e04023c3c8310f0e0b4a960c1b51fb1223607392c0875b161c1d641cf839e3f640de888ca69f0cc4378834aa69b35547db534b9fba16b47ed52e982ee4ba29a4c4fb0a1d4d1631f867ea66f3f847ee92ed0d054c4e2ad855926263eda446c05b1f4a01647828057266e3f5c09b806f11194cde02d805700b23c147d283bd026622367be8fa51e0a0a247138a651f22080c99b8a408e57155c2d7862d0bc504067ef825d086e040228dc51b06fd16de2ac863f0cbe19643428245062609da2d9c28925e1073e7ec81cf0b6606f42c3835b076a0e3c7d285b71f4a161c1ad83b5071e110c0658f05268a3f5c09b81b51efa01e444692fb00a200ec01b8fb71d3e1cac28d9206a68b3e942c3835b076a0e3c221922b1fc24b9474f9343836a3df4028857f240d4b9601b80788b67073c7ec81bd1f8e3e949a18f0506a6032c0da8f7d1f2205dc02a8581268a01e41de83bb0b42169c7eb92df1fc216cc9a483810f5e1f8c3ac92f1034e0a0c1028fdd25ca3f8a9a4c4430c8116ce7d28f7d1fae4b7c7f08fb70b0201540bb8f9106a63a7c09e80310b660e043d487af103e1f8c3cf8759258a4bc40d38fdf05060abc158822d0c7e29fc52e8681268f0cc48d445b39fae3e947be92df1fc20154221869b1fbe18fc34282830b654d1601a80d91b694d0e0298353036a3df42c0828925e21d6c3c887b10702110c2238fd7077a127a993c68505064b8602a85b3a5c24bc20e7cfd90b66073c0de8fa4839f161c1ad83b5071e073c2dbc4671fc24a9c99341cf837a3c142c3835b076a321c7d293431fae04dc445869b0d2a3f7c7f08fe30ab218fc2d4853f036a18cc31883c91efa3e447ee85b7040a073c5205343876a48ac7828fa51fc20a340da82a702662992967c75b1fba1e442bd8205259d4b7e02a92dea5c34b843ad5341861a07c299ece9f1f4a3f7c13e825d14a916ce7ec81bd0b654cee0968e9ea65f10d44c551b5a6163a7a1bbc35906ed16ce7e391b50b654cb63168fdaa65304e474f51b59f4a06d47be91b5077a04fc7eb51b59f4a01540998f05027204fc74f8fd701d246d498bd2f122f20a0c98b8fe0a36b160402a83530eb61e443d883810f47110c24f45b39f8e1e8c2a08fa5036a3df47c893290b42169c1de83bb00ee3f5c7db8841107e15342a886951fb63f7c7f18fe10d8218fc29f85af0b663f74102897f236a086a994d3291e0a06d4996933c8f473f1c997933b0f463c1299fc4c5097e11a2973c68f1fbd1e8e6da8fa506a606d47be8055267a16841de83bb0b4a3f5c7db869b0d2a3f7c7f18fe10c7e4cfc3d1879d0fc620743ac87a725cd4cfe016836907ae4c047ed533d9b6a261c7c88fa500e20cf453a933d05be0b541968a6524160abc13b8a54a67b3e947c8833d14ea46a46e381471d3d4cee9948fc6a673161498253379c960ccc1738218a66b49c41c0532980a6043c7d28353036a3df40bb8581051206a43ad87910f620e042238fd7077a3e447d28a6526520cf453a532fa65e3f1a983c79f103e015498353338d1e3f82997c1b5265d4cc60d3823d25174a2c3a8532f9efa160402a81771f4a3e4499683bd1fae1a5434d8fe11fc63f7c31f932f25e2069c141820507ce3f72997c58100aa4b0a996cfa51f220cf47be898714ea0384713820314820cbc1a2932b85b20862994c32d05420b5c1a253278d2a3f5a975d2eb1fb91cae018843501ce0dac08e879d103a1caa992c28903514c661ac804126314c8e230829d024d4b7e96f92d722f14c861e1840ea2f305dc8bc52fb85160a2497d8fe0a63f16b42e4531d84e2041a953c58706b60ec4953531b8a6214cc01352b386a60a3c95992f125af4b5c3d7531987da0dd21d6c55b07594c5e2308128a62b16041a98283053a4bc4782875b088e1e443d88380a62710dc7ef522b86b616141d8922aa6233f74987c57906fd4c36274924ca617051c6da5309800602d2983c7a91ddd45e62bf9178a60b1a547f043ad875a16a21dbc359076d4c0e96385dea60318fc97fc6c10cb14bf62ad8376a5f7119c78252f982ee161c0d4857b1fba18c436d85a925ef0e1433f52f582ee15fc14781a8a5e70cf415e43b7808a0eda978c1770b0206a2977cfdd25db1b6c7f143b7876e0dda975c6311fc54ba610181a6a5cf0d4c0bb858103520e0414184430d094b9636d858102ee0d4c1f386830a6a110c306838103fa4b8e3d792d7034d4b863c887b11ddd4b7e1a9857d088a0e0296ed2c325a54b6e90a8fdea5874b0c3ad52d984e2042296bc7e30eb14b560bb839706a2167430786111fba3f8c96987530eb6207c3c887ef0f3e1ec41b48381256616ec2218fe10a42162c36d863d0cfd4b4e0bb81a9256a069c1418fe103fa162c36d83e725a314d4306445b88b6115c26752cf900a17c2966d2710fe14b2e10281a6a5931784963c5350cb14b161a8855108660daa961c7910f620dfa960c25d020134f634d8fde88e30d6c1d78d3c88df11bc25e8470a57f18fc2b2853ea57b10d41b552bb86a2014c1cb844b25660a0408e52b989460e1424e52b78aca35528dfc359237d4ad614792568f5b1a7434b8fa504e23f7a140c2810f594ace2be844b07010aa62c8805d071d0a9e15382df05511c0601a80e10e01) (ReplayFast.packedGroup 6 0x46d62b99292835f06bc9af503d8d3a3f5a10ac0490ae640f20d7cfa500923f1c0d783971f6e4adc98241af9f4a01247e38573035e3c1410a8fb70a8e46d47be81770d263f84949859d258606a414180490d323f7c31f8fe308c24d2c1f385231fba184497f8fdaa36b06bc7828fa5009220f697d80490b2e118405785932695085695b83b9267906be7d28e9f1f8e20f47be805b1f8e3e440d78e2701a60534509807712f506be74f8fa5107a3df47c8817b01ce01242b98353042a0ee403b81ae90ef4b342ce4215842a03848da483d809215cc95993250d323f843ad8fdf0f224adc3fc8fb70a8e00c4386d2d506d73f6c9808fe2835f3edc2a380310e1a20f47f08593035e085c7ee86190b3a1fcc3f8881f103a1e7c3d3836b070210dc22192da907b0a3495d470d8092151c2b983530356032403d837f0f521ebc40f87e30e1a1fdc004859d10ee08b441e42158092165c0df817b1f223e946438079267a00349b48a65051a3f842c9863f035e1a043428217042a0ac42808fdd0dce29d430c86f115194da60d580c8a6cf0f0c204536588be127a3e5c8250f954d8e360865aa6c318442ce52bd86a2151c95e533186a64cc29afd32d1fad4d76968867ea59f05dc10681a68a4301241a8854706d214842ce83cd0b56183c2dd8fdb0abe4b3a9adc35106d54d660bb81a8a64b05dc2ba9324a5c705dc987820d25c54d5e36d867ea6ab1b3c341406580ca05ec14f81aea697012434c92daa603157c98053438f62012499cc57306fd4cce28e859ca65b4cb402440c5818a009a998c44707014cb634e8fa4a59705dc96553058d323f7a3ebc44d09621f5c40c87dea5fb15d497452fb8d263f8297cc5470ade18642ce52eb903a1d4492b52e78abe16bc967c6c10bbd4b063458fdea54f19b454852318c1648c2903c61f0b393f6654684a30dea17a269ec0e702620472024d331009116de03392a68807100c26741cf86b6019c233838e809316dc7eb8fa5009234f2003c05102ee080c0d187550eae204440187230e5a047498b8007016901262db8fd71f4a4c147ec85590c7e3f8c9608f7d00923f642c381cf07220d6c02e838f08ce3c140288f910b52183c7d292fb25f218c499992ce8b6f3f64024805d24563f847d292e725823df47ec804900ba4a9c782805124563f842c381cf07220d6c1c784431f4a15642d4934322f23e4474f875125ca20740658767240e16dc1018e2680933f640de804882031d54408872326a1021e08c80b880933f1c043805b1efa160402c8f0500920d4c7ec8fa50b661d6c3c887b125d63f5c080858526594bae043800b00363f1c0e783911fb20e5497e8fb68203021c02c8f051f4a3e4402b8e271fb24bac7db806b256e04047ef8e9f04fa097409780d313014bae043805b1efa01647828fa51f8e160402483530b661d6c3c887b1265a021c0248fc700b23c1402d8f7d0b661d6c3c888050f62015c71382030b023f6497585571fb64ce47ee92ed0a4e0d4c9a9867ea67316b430a85f0a5d7021c0248fc700b23c1402d8f7d0b661d6c3c888050ea6207c3f780571c4e080c2c081770032006c1a981cf07223f642d492eb0c7a18fc7ef85510a423f8c999c6310c664d2a975c60f0a7e16ac2f892ea8ff7207c3fd44118786133a206c40d097e1042043cfd9037a021a390c81d0e4120064088800a66306f47ec4db5a51608ea043cfc7010e3e947eb8fd92672073c1c88fd91fae0e547db855b0b52183c9608f7d1f22160402a933101b236d498c8fdb25d64c4e2c0805502ee081498953319f4a3e4419e860f26520814975532982ee4cc2043c0871f8d4c4e2d681a7076f17c43ad8791100904062ad83b6810f3f6404385591fbe04047d281cf07224c4c9994087a58204047be8fa51f22160402a817706a6073c1c88fd9010e389c10181a70eb61d443c8881d0f621d9c98b92070b5216141c18443024e049407782a3065a0ccc19e8a3f0c824ca298bc0cb019e01e401a8db4810f4b040808f7d1f4a3e440e783911fb2321c642935501d200dc97293170ea220743b385b70b5214c42998027010e190422d8fe30a1a128a98bc055262d4d5696081011efa3e947c88055039e0e447ec8e9f26263f8414591790eb61d443c8881d0f621d9c3bf9355019616dc2d4833d027214bc2c182bd1fba1a3c12782051fc63f7c32d823d0d8218547ed535580f2003c2c0805506a604949a9c44307054c4e230849e911b1bbc394c4fd0a2904069608f7d1f4a3e4402a8353039e0e447ec8f05051216cc3a987510eaa207c40e88110f3e1ca43bf8723020215042ad85590aae3edc7ef8fdb111a3a7c97280cb2626389c1019351829a02e2989c0e11b6a04cc19e802d07ae0af4328836c911b15647ef855b1f6e04bc9898031111904069608f7d00aa3e9478285b30eb61e443d8858106a60404996cfe108960e0a080d2c11efa01547d28f911e0a16cc3a8881d0ece073c1c88fd90b0a16a40808e270406034c903c60f067a08f2080c1cf07223f642c285a925823df402a8fa51f223c142d98751103a1dfc3b382890b6e4b9474f812f02023edc95b8fdf04ba4bca080cf051f4a4b040e783911fb23df47c880550b661d4440e87670b0a16a42db92e5020116de30780cb01c236d419e823d047e08140ee932d1fb904067ec85852582))) (q (q (ReplayFast.packedGroup 6 0x1cb6357923a8e1b0d64917421380c2084a079c14301e51926358864883a305f40e846e18d5e1b82372c6af0dc91b9e35786e6833b05e40ce437386b20dca1bcc35906f11b2635686c88d8f1ab436346c58d5a1b121c7c35b071d10c61af84308d9b1ab43664465861247021bac35906e9118e2819230839f16440e7436b866a48fa0fdc069240907d61ac921881cf13ac8eb4087809e015470e404985ce0b84151400780923f1c04380551efa001c0d9836b1f49012600380e700924d947eb40e787663f5c024c00700921a7434886971f4a3f847ef8467244d03962af92ae800f001c7d28f050092039c02980e51f8d04760fa82d903f5040625b840e81cf021c0038fa50092039607287511fad0396996800783663c147be883d01ce3f5c09a8f051efa20f40738fd700a2021c0248575000e0e441d78fb70a8e3e443cf8fdd0b1a1a4434b8fe11fbe3f8c31f86db25ed001e0738fd700a2021c1ad80490aea05dc6428c87000e0a3c7f082a908ca118c7c880e51c4e0ffc20284cf1fba186410281a70eb61e443fc88050be214742d6859d1fb60e8c7db803b243903960248051010e01742ba8177262e080c08081a6800f014404380e71fae1c3402e835b0092495c7c8875710061cb469e811d1d3e039401b8079000e389c20280bd01863f74013820510f1039e0288087009206bc7f080e70d163f7c096931d1d3d039e0288087035e3f8414780491f22495c3ad87570f22200c402872d17f6047407280e71d3e00dc96c92c097f701240d78fe1076601741ad857508860e3c2c68fdd0c32081433585f2907b01247d2883d20791c361ad870c907b3c147be8fa5009201440438751835e4bea386c44308920aa47f0461180624af2290c01d01490da61d9805d06b61634958838f08a60ff4267850d2571085606180e2835f0ecc1ad845d0551021e0248fc7042a021c1ce83971fae3edc95b8fdf0d321a2c7d293231fc1021e10a8fc70092021c7d281af1fae1a4434b8fe11fbe3f8c0d9829d0c7e14847be41af9f2208540438fa50c223a7c0d780491f8e15cc1a9870d1fc21a2c7f18fdf256e3edc01887511efa1e7c5fd8fdd103a1e743f88369240e16741e68fdb0c1e4b9a3d6c5af0bbd1d4604387508e1b06bc0438fa5042a01247e385730366118414e8f7d0d061e7c9774087842a021c0248fc70ae60acc1b58f7d25864bc21b5c0490d3a20f47eb4215810e3c1499d8f91006e3f1c0248c87190a0dac1c8839d072e3f5c7db8359256e3f7c10a837286d73c147e3804906d63df49598fe10e1a15042a281af1fbe3f5c31f87ad0cbd1c367e38049010e15cc1a993430f221d6c978811707021ebc3f187f7236a3f8a1b5c75100923f1c2b9869d1fae1c3496681af00921a6434992071fbe0dac7f0470d9f8e1c343a847238966115625b840a8823158498c41a98ed608f2043cfc70092021c7eb839d0d3a1a4434b8fa51fc23f7c7f181b30c7e3df498a8520810f021c7e38049190e32140d48391072e3edc1ac92b7246e3f7c10ac49f0946139c34584f91fc2115420841a9810e06bc7e387231efa06a47d286111e0a3f8c10a881d0fe23e448dac0490ae61e7c2ce8fdd0c1e4b723d3c7910eb51e8e36d86828c2300dc024805901d24b647ef868b1fc20a742309220835306bc024857306a61a643498fdf1fc23f8c31f93011fb606a478293250eb61e443d887f90702167422186110fde3f720d4c1af009215cc02c80e908c206a43f7881d1fba1fc49b047238e461d460d98fa48e4706bc0248fc70ae61a643498fdf1fc23f8c38687af0fc61fdc9808fdb240e3e42386c0490d263f8434c8fdf0c7e3f8c2b983530702110c3f79310835305dc1a987510f4e06a41c085ef8506110c0944281806e49020d7c0490a82151c9a6408780923f1c74f81af25763df4043839d0d221a5c7f08fdf1fc618fc2908049073a15cc1a98283053a3c142238d3d05020e02290c04907ce3f747c8811b82ee15cc1a98619040a1e7c0d3851d0eb61e443d8880507024b4c2f74087a5763df40d78fc700923f5c2908391072e3edc2cd8f9100924adc7ef8fe30d163f8474f93231e0a039c043828324ae1d5c401872d0f460472043ce9f01ce01242b983530e1a46d43ad87550eae1e4440888030f622014391872d010e08147ee86db26a61a0a043ce9f01ce01242b9811b0196021c71380e12615021e1a980870705046e01d80490ae60d4c03c80571c4e046c7ee83830be64b4e221935482371b6c3418443023546d60bb81a7040a3f741f385271aa944f61e183f68e1b495c537875710061cb408e84430d061bbc2504521835e3f5c95d8f7d1d3e3f1c290870d1e091fbe2c593568e1b01242b9835325663e447f0870d1fbe15143cf8fe31fba1b6c9a187910eb6495c96982830c1e1a0c2ce8443266a1fc2386d2b71f6e00c4386479f82ee1e7a386c0490a8e4acc7f08573236a1c32290ce9f1fae05dc02485731f2214847ef85450d163f8414e84610d064bb47ee879f840a186489e463d8f8e1672290cf911fae05dc024857306a64adc7db854700624b541c087a90f5e207c3f187ef0f3e1fdc2ce861f1fc63f6c290855f0d8218f432c52d59f2205dc024857308864b5497881a7050619bc1029336a36b46d402451a78b5e469a96ac0490ae64b0a95dc1b3035d) (ReplayFast.packedGroup 6 0x3f5e1018fd69a7b035c903474180ba0e3c2918d548533001c69e8741053238a495d83991c4934f602d8c87036a34f23a0c741000e058480881bd1a794046916803b00ba20941c78079247a48642b680cb23e23a7e0a692068e83001c0b092cd255a4aa406a814d25da4b4c035874107323a7a3a0c33d029a0354099804b20223dec0b9828904061d048dd8176a5db4aa4099897aa59b01741548825054e48f490c92cd051204cc0a68a0ea5cf4b6c71052dd809e4b7477d4f078a820dd277fcf071dfe1a7478452e39df6013478192dd9e0a3bf296dc28925c14b6604180a69e1b05347838f090d223c3296ac6310b514b4e7c983991f1d4b367d483a51f4d4b260bd8026a58712fc28852c18f8a1e82916ce2700ba20949168fb907423f9295fceff1f463e9c2838447176d4af62b0913ca023141c7e44e0b807601747054fb1a0223ec295dc05d10494ace2c1840ca56300ec957c55b06ed4ab67d183991f4d4aa678383991e054a366408c83099d48fe0a68f08a47b3c1c1d28f08a477053477d451b8a3649ca91bc059024948c606b80d11b59058602c8161001e0492917d1f31ddd1f1e3e38eeea36b46d47e583a11f6948b61d2839f1f751b0e7e58e251ef63e3c7db857523ae46ec3f8859d1dde150c7da84111f99058602c8161104a1b0c00381b5037a3ddc7108f8b1f460134782839907263e9c7d0855b06ea197427d84a0a43b0a0c9104fe19fc238ac7128e1d0c463a5c4014fe19fc210943e091bb24e248747e588031f0148768eb8f7b010e4ce28ebc04d25f93f867db86231f023df49704eef8a8e167274ec58d071d058624f81609c170e3c291837682c31b0c0b08e0a9d3715cc311837f1d2f4a0c2124e0b80b2049407480071d3a3a5c0d98fa71c163a6a74ec0071f92382c74e4e97800e34f48d88fe11c17141c09d8eee82c31b0c02c8007071e073c643856d0b1a3a848eb8079024a032c074921d245e481474b81611c5248b47054e979efe48b474b522f9f263a64916c50702762a2a90ed1f1240a48640b082999c520e947154161809a080c903932902b605840938a490532088290ccf7f074a3e02903c04d0406069c95680b8a40b188c30d8ff2a3e33e4c1d28f94a3af3e9c7d8cfb10d223ea28e5d2d70c8d47269568176a3830f4c92951b587360e4c7dd51b1810e38a47c98f051efd40f60278f048f4f1e9c401503b8ac20dd27e3c5730c463f1a808c6950d3a3fda7f8c6230c423fc27f1c4bd098a102a7f0c0871d32382c7828e969fbf080c9944fdd8df60d3274fc83105563e4c714833d1d3d3f6e27385149faf02d495681a69a7b34f47e4839b1fc93c1640185810f63080c3d3c7b10f4e069a750d24d09f60402713ce271f920e4c7dc4e27873e0e647da46c380b2001c03c80cb024a03a478280e31c4e06d464386c302723a8474c8e0b1d463a7402786230ae60e6c7e3c37f0f561f147d2c4250a0a1282361c059190e10342c781b5024a03a415580071f4a2a2436185f90bfa2a440328fc714ea0d3437d84a10cd63fb27e3c33d1f2a1a4c7ce46c385562a347e3833d0c46188453a8ea31ff23fc42d7928d068a46a418686c314aa178412e855f1fe93f1e24f8f929f6f3e3c3118fca9f4b001c7d285fd00ca3edc1cd83931fca3fdc7dd92b70d1e3fd27dbcfcb0d263f4a7d2c2ab1f6e0e6c1c98f951d463f947dd8411256e3fc413e8ff50c423e927dbc2ab1f923e3c7e58e9d0c460e847da92b704fa3f447d2c25d14b9389e24f8e269f2313ec32e4e278556389c19e8f929efb0a0c0934a7d94fa055450d4f05855601640038507027e3c140df8c871ddd3c1623a882508aa2aa42428a8a9ddf11d400384551a7a2a2a74fcf93037e3dfc4128203009a3f242c09329034e18843aa87591fce4aac3d780b506fe01f41c98db708223ee271fc8010be1389e7c98e29000e06fc7bf8825040601342068fc90b061604994860f0c423f9c2ab85a89a7b0e941cc8fca990f16541c7483181aa037c70f48258b0e0e3a22ad24d09f6115208dc0550235207e2c98e3e903b1aa48d847778dd61dda3cfc5750f3d20662a192069023162c9ae480f8af24b8a04dc5af01351fae81d90108fd30c1c8e547e386b24afa3f0c055256516ce02a85b284db03ac13647df82ea48b2365c6a90d9512a625483e28d7f13cc91e436d8d521afa0c4c1750311061e0ba8186831b05d40c6436786a20d9a0d1c35106d905de0bb81a287030d4c1c041a782ee069a0d2c17703491b4e35586d28db31aac36c46d58d561b52368c6ab0da11f7635491c88f371aa48f846bb8d521aea1c1c35307051af635486bc8daf1aac36b46118746184239cc79b0e711e363f5878c8f7f1fac3f447918fd61efa393c7910e4d1ebe3f187ae8e8b1f8c3a247258fc61c923dec80f0f791ede40787b68f6b20643da477390321dca3c5c8250f151c2641287088f7320943dc47db90621f6a3bcc8310ef11f1640887c48e8720443a1471d903e1c72004c81d001112c63ef84b08fb71f6c258478d8fc212c23c5c7dd09610b4e3c582d28f131e3416947098f120b4a004c70900113216360855f25912fee29a85e0907b013c987480580ce4aa2323c05525e10aa61ad82a88317153c0c5435f86be191a330c6af0cc1200e02a8eee869f1ab41a7475b86b248da3a8c32f23bd)) (q (ReplayFast.packedGroup 6 0x38fc3d585ab1fd2200474b4c2b82c201dc04385f3009e001c1bd83911e1630ac74d8f009df7130c266840a9d2f081c2f8483d9fe6481474b883c9c3b4864784429f853e049a615c475000e06d40d980771f520354283813f08aa263a3d1c52d0bbd17ce04381610722001c77d8e1d0f463c0c2a38c2b0366188c7d186930d323f4c7e88fd50b2618fc71f867f0be63f3a615c0070c46151c043816107220ecc2ca8c2b03663e9a615c6930d323fb47f58fef0c7e38fc33f8fe90be71b3c2b782070be630ac2ce4e1d9df6021c70e8f0d036a3f2a786c00701ae021c0b083b5036601dc7d4813f131a11ec4c54e1d810e165c78681b31c393c360038efb010e05841d78f0c9eef012c9a84f0d8c46165c06b8391036601dc78684250f8a1fd434e86971f623e847d98faf1dde38fc2b78fac9e1b035c7854f039e063f2c1de8fc89e070ecc1da8fe49df7058477d8f8f07663e4a780c69d03663e2a77dcefb010d203e74f83d3101d3bee0da81b31f2a1a747c54ea389063bba719c331069538be19e8fde9c5b141424e4e1d9f961a747d149fd87a2494a407d2c108411e8e3d183b31e191e8e7e483af1f711b1609a84471319168619a82f282e313a4362411b8e464d22057c0512649021e0b08391010e0ef41da85a1037a02bc7bb8f7f0d361a547c28f8702363e22057c0af1c4238a4712869b0d2a38bc718863f264d02be02680af1f923c147c940af815e40f47d1869b0d2a3f447518efa815f3e3c7c592df0d363c0c77d408782c201bc03b8391000e021c7158f811f2a035c101903d1f960ecc1d780af0f4615ec2bf8ff31fee05c4715804d050648fc8e447a39f0248fc69e41718f463fe2057cfe501ae04940b88493091227f2043c1610722001c04380af1c3a387c02885750c46203c71287e11c623c0471483b91c46151c777879f0fe238b48dd925705061e8c7194f018d2e38bc08d8e32901f0e441d983af1c52388c34886970a8e38c47178e330f3e38fc71640af800e05840df808700ee0e4402580af101e3dd47bd80d70c4615cc1bf87ab24e21f143f884251dde3de41dc91b1088e125c4c6480f82c20e4400385751e02203c8eb86230eb246ec3d787f110063bbc7e48f0d87723ed2407c04b07223e3c3f0880f25c23bec7cc82830f463e7a780c3910d221a5c77d8f0323ae1d643d788031fa23a8e7ea811b9c7e1032057c39107660ebc0578f751efe3de431186910d2e3e1c7c28f890b2218fc71f867f1f061b3c2b782070be630ac77740af8aea3c042ba86910d2e3bfc05791d723761fc4777859d1f863f047e285410a86164490a863f1f7a0b049b140af8aea3e347ce8f9b1dde164490a87f105064baa043c1bf02c20e440038ea3015e383c70e8e1f1c4a15d43118087023638a41dc8e2325263bba08dc6910d2e38c47178e33053a38fc08d8e2c815f001c0b081bf1d4601dc1c892e3015e3dd47bd80d70c46013c2b9837f1fc249c43f88eef1ef20ee48d88f0b892e12044c64f078fe23bba057c007072202bc0268f7d0aea0e449ac92e123763edc7e487f107723bbc7da40af8d2202bc0934f03809a3e3c7cd8f9f101e38fc7cc4efb809a3f4c7828f9c815f0a0c05792e11fa53a8e037839107660ebc77d8ea31c1e38a434886971c62489c7174efb9df63dfc34886971f0e489c7c24ea38aea3a8c780cf931f721f1e8eb86230f8d3a8e2ba804d0d221a5c75185471dfe16743f987f123fa46ec30891d726b23a6490e8efc9dff185c3118f991f3a3e6c71f8f9e9d473c047e192271f8121de1bf861710ed1d0609b828d089229aa241c7f1055349c4401429989ce0fc20b8cfbb1fca03a49978ea282c30aa4003829902e20584707805b190e38940da81b31c56387c31184828e4f167477785450d3a388c71792b71c51120e70f8e2102660cf45448a8d14ea111c7ee84a11c510aa60b881b5000e058414c81710552016c64381b31dfe001c02580d50e82120c39381331f8e3ea23a0c7411f153bfe3a08fa29d3f00b48e04e3f8c7e1fba154cf0900b6321c7818573009e0dfc3d587c503663bfc77e80d70c463e920b8c2a902e24aec7128e1d02c2383c14c81bd25cd0aa60b8829902c20aa22a8c55126b51fe60998f8a855306f43fc92dd1c7e06f47bb923b055138fe0278f0525b63e2a3fcc1bd25763e8c7818741829a0aa60998a1282e305c41548e1c8d874d6496b8380855338ac70f800702c20a6441886230aea383c4f7807100d60aa471288030f5649c43e287f108423bbc2ce83cd1e0e388a154c57500a20aa474e8e311c5a4ad4102879f0eaa147471f4483829a284a0b8c4830532058400380d525c6012c4f780e3029a1b0c50981bf1606045c9708ae71f023dd416185730c462bbc1bf81711d2d1c9e003845502664afa241c00702c20a6402e8e9d071e15b47858f0d0196012c15484830e823e047c1923b1ef23dd430b820701723bbc39387f88e833a7c0258f9d1f320a3c106814d2391120e3a081610532017474e838f0ada0aa42414f0d80ba01e401a923113df261c4f781151341120e0038ea101aa3c345098b03160a120c7bf92071f253c2e7848efb1e1601341068617034e1d548dd88010fe24ccc2f8523d8bfa103214cc49f053147268e480b8a45b156c6aa5219826605344bd51f1897e1452808c0d71d3d) (q (ReplayFast.packedGroup 6 0xda60258d871b0a1b148c7856f0ae6467c8cc836922951b168b8804b21421b140da90430b0215ec8a591990b6e10147b48e8500a20a2410181768d8b1d5495586c5009642842c0857b229646642db84051ed23a1410180d71eed27c601581d924d120c602583bd2142186c8cc8855233d2006018825903191ec622183828f03014414493588bdf012c2a3854522424adc8cd4425907a06c47fe404b80961ec47fe404b8096461485081810bde109407091711c06047401581d91002452c1cc87810776463c2a486230fbe15cc3d5c7490fe616723c0d185009610948b885ef01c2060408e90a11c06076440087ab1ed21e0409d82811de9200601d83af080a4abc85091712332186c8c78635074a2d4a212d1711d0a17bc8c28507230a10940268830884b012c06589f1084a4ac48c744258096032c8c290a1074a188c21287c12376475c40049f1a1420e441d783bb22963a6c8c747ab821e46148a5846f088e0e645a84781a2e228ac1d28399231e452c2ad84708bdf17bc7b4918522e204d48909185073e17bc7b4804b0e4e0384742814d00ee284a393d12103024284701811d07ea07641e98a2c8bdf44840259185214201642f787271c0603847429171073e1eac874833d027e30ac3c089f11c1e3bd24f8c0330aaa27c412c87a50e220632707cdc72416093c14182bc985700cc2aa91fd0e9227c40c68ef5049e371a3d5d121230a45c41cf87ab0366410a3d5d0a107f61ea60de918e8e4f4284019855503b249a43a692170e4e49cc1e991708e4f383c8c245ef80e2012e8c290a10f56452c3d88ffd009600a401d8037006a448477a8e03072a10d40ec8e96809746143d5914b0f621c9c8c7804b07220e5495791208097461402587ab22961ec4393918f1ffa17bc2aa85532242466c1dd91be8bdf1c9c8c78ffd0f5230ac2f7912101d200cc77a89f10f4a1c440c682591c611ea6393918f1ffa093c3d44e1d80aa160496549f1886a4d6a3d4c05900f206d41dd9043224200cc0c682a90e8d17be02c89f10ea61ea40da904300aa160432385ef070127c602c91fd1c3a27c48904e1d80664d6c21a81091de930ae02c89f1877601e2393cffd0e4e15241ce8573214206cc82191710c46120c2ce47b19dfe46123d5d18521421eac014803b007200dc01a91211ffa3bd4701843503b2383c74b47ab809646143d58e8506b6016485087b1208649141c883af076a44848c791710a8e15d4311859d0b561fcc70191fd00fe20f43088ffd1dea05e48d947b1a1421ec40da9171231e101431183a50c6a037c4f847b1836643a41da8c2a8f57012c8c280b1248a0ed48c787ab1001044602682030aea4ca2025c1111c0600d4025914b00ba1ec48c783b500f1200670e90428f63012c8a5805d1002044470180350f62410c03c87ab87221eaa3d8ce1d2309012e7b488011d0a4614418804b214216043d88f0122e138760d98726900304447018f69230a3c1c4008831a08606cc0da8e1c90030e4477f8ffd1062452c1d783b52242463c4008575107920c60cf8eff1ffa160470f82a9037a1fc48c785490b3a20c48b84f078222380c02b8f03806a01e2780c44707320e0242ac58325a91f1e10287c722951b160da9042822346140888e850d8a215477fc1b70376387242ac85500ae022c8508ffd023a07644dc8e0f224200ec03c4e978aaa49a48fa935a90ab036485046c5a30a428406c83911ed24284362904310aa43a40db81bd1ffa463c01581d90a9215d43ef87490fe616744f7c62322e12156155813705120a9c4c146c5811642840d981b121d23ff408e813703b225f2088c9ef2142033c03e8f6900964614088914b08de1b12088c08b075e0ed4890918f22e20fd41a8802d07a63a7c42a89a313121e74088800893df4284067808b1ed246144f7846f00ba01e401c80371ffa047477a81d9026225f24f7cf6913de1264242898c9c6306f48744e2d861a0d14715c2e103ed38a641d86d29c4b00ec1b947ab875e1eaa710c4ff2641387e23a810f06f611bc223904321d20a9c09b828914d53876393918e9c1f0e7c8b84c2b8d3a463a41ec0330a9216743f991fd0e9249cc93483cd03a61c02418c623214120068b886170f8f10148cc47aba2e2448474283fb21411c9e34e90e887f715d43e343f587ea12dc1fd45f38b02015410287a68b5748bc74f4087810e20c4003416180a64cc204dc5932451021e04d808702c2001c2d58e250be6383c0298391036a06cc7158e211c3e15cc31192930e4d17ce04d85ab1c4a021c0b08391000e06d40d98e2b1c42387c2b98623067a1c9c3fa876b047a07f403286931c6116ae043809b02c20ed471583b31c5206cc34e8e208a3b0cb41a3451b805a0f4c21087c30f8247f4938851a897b188c30b8f98853f091413b40d5843e0b9c0e6802701e602e625e84c5081d02de05c8005016d026e04381b3000e03542f9804f010e05841c881b500ee30ac2d583b91dfe14747d48801053e3fdc2be868f06fe3fd43d587c51c5a109441e8ff901363fc2400c0d51c39147602785730c460dfc3d5927110021fc4777859d1f8a3e8428e85450d263a5c7e08fc31c7e3efa77fcf951f1a3e2c2b986930d320dfc77f92711e0d16ae027800706f605ec1c883bf1f4e3f947c986930d3215cc3118fed1fd63fbc1bf85930fc6) (ReplayFast.packedGroup 6 0x2c1c364864b00122b9c0d0c32d0695002690e8ad10bda3fd435588c1117e074c33686d3106620d43be871300122b6c07bc2c5069900263b8830104860abc384826304ca0a4435081c5005e03dc0d0859900121d1c9344e2d930e2bbc97884e506124bbc585830d25f61d441a28fdd15a23fd41968b070bda2b9c33686d31066208c35e85b91fee028471652fb930e2bbc97d930585862b9a97fc49316014bee4c382ab15de4bec50952fd8186086297dcfed25ef0b1456d4fed89ca3fb2978c9871342058c50952ef930e2bbc18692ef1fa62c12977c9872243059c50950e98fb21142313d1210c4e12b48748808a5db0b0c1a252eb831e091c13b52e789e23ec2417c42908f619ac21e882f0da94b8e27e86eb0a293e8e27a832b0cd63e8c7e752dd862a472296dc4e70a214b3604e92cca5ab071c061860b066e087a969c5ed0dad4b3604b8026a59702f404452c18ac20dda95fc78d1055493e0e0924ea577090c956c6532461261e0aa8986a55713dc7d84f8989ba1a8c7c486ba9f0f3e1c1ec52a98dde145a953c4fd0dd6144a4c3c98702a229d2918c3032461472627491c8a52713dc7d652758bfa086a05fc0bf04311f4639c87d0a3931bd48e452578dea145a91fc66b0da948ee410879aa46309943b9922f904e1aea916c18f244e48a636081f2a44f063c13c521d861a3efa90cc38b0a7d48560c781f28eeb13943ba4bb58ca22ed28f9c4e10b7e470618486bca37f018401351718bda448229ac5270a692e16326864f1709261e0a891b302a24704546830d1fa62a4419584f702a6261c8b8830d06960cb4532834d1fa613ec28b851508ea13a454391bf151d47b60ff8290a2e30c347e98a9122e21be454786d71066208c8f68464a2e317ac2f69171148147b63268a86a3d7054c4c351c1861a05448d986fb0a2e470454784e9239317548ff51c1861a1bec1a5832d14ca11d47ee934f152213dc54391bf8556467e326919ea367055c54551b190561efc284519f95224a9c7e38fb0a3373ec43268833104649d28ccc0a103ed463e26e879aa30b19b4149517181864a528a5c2710bd144868f686d6a1d31ee41ef50a18df639f27fecffd208705940aa8a129ffb29d40a88aee9fef2c1c2df8afe9feb0ca41958ad09fe70c3c7df477584860c0c32980ff04ca1dd43b98717104e052c1b6808b0b7207da7f7c64f01fe3be27f6c2430606193c3cd80f91fd747ac1324fe99066208c3cd4fe185ce07ca7ecc34505c207ca7e9c3310de60d2a7e8c4dd0c9a1aea7e7c64d08c93f2e8f086ba9f8f1a8c7e1c71310693f063e684389f7f0cbc1a54fb7885211327d9c6710da93ec61928fad8cda1b527d4c2430f0d3e9e17f84db01263e9607f814a9f47478436a4f898e26209a3ecc7d910713e1e3c8882a9f0b209c38986a69f0707c40e585de8a6b14d42ef4f818656053c36a810f0cc60a927bfc1ab04313dee2aa89f09ed30ed495d4f0d80be46ca785c581034d3c260e982368f1308443b287889deb15d42a486230b39154620c8ef4886f10dc2a846c388860a0c3614f078f0e1dbc1324f01829a267277fc7870eba078a77ad30724e53a163ea844c9c3f01041b94e0387560dca6c2c54913e12d062a4856f0c321eac4f849ef8ad2011c1bb445988b2114c26748778ade21da4dac045237d20c60ec823a8f8f154c4f8440387fe100a3d4c57b259517be12d85ee8d8b15642d445ef8aa60632212c24505490da602f80c880974aac7bb400380961b14212914b00ba00d41b490e9076601e48b881bd231e42844f781b3208615d42f780e11d0a475c8dd87f10b3a0e8489092b723361d5495587530e92013410181b71ffa032c7eb8f7700063da40c6845f04be190477a442586d243a421285730f5110961b490e90f5242842f7842500b6015c8218e8523ae46ec3f887c6884b1b1401a836921d2428421280790366038482191711d0a0e6c81e44258bde012c8508391077245c48908727084a36143f847c7a2e21c9e311839b0b391b16701836921d242840db81bd03663ff48c790430a9207642ba89f10e8e1d2c3a491bb0ed61fcc8eb8e8522e2188c06e859d04760e6c3e343698096428436283bd22e21c9c1b48e0301ba06ec4188ffd023a3da40ec85b7248a26e48a5803b07264482418c10f214245c41b48e0301ba1c9c36282ab037606d47fe811d20860a9c0ec828913690da6393804b0d8a0ef401a92451ed20da4916912086d31b140dd8ffd0066155439381b5208645c41b482ab2142043c1448781054e1d4c3a4818d0572037c4c14727a2e21b1485081bb036a3ff482188311d0a0384701811d03b20cf470f912107ea1c9c1e98b4505660ae459c8b411c630cb48d44e1f8d8a48b40254831819645c402586c506d2428402682031a7a0cf40a693291ed220c42db855b229644841c9903c9c1f01348de92e895cb053457246c5a31e1b148b84d87a4e647cc2ce46c580961a648cd92b7224242841b4862307423bbc3f886c50766452c2128d858552410a212c3a12142188c2d58e031dde1fc4938837f009e109474246c58d8a3ff46c281b120853616850804b0d32466c95b912106d20e8431185ab1c0600d41fd8e851857015c5a8c0e100f11b161b490a100961a648cd92b722420e843118eef0fe61d248cf85ef0066063412782b91fb1))))) (q (q (q (ReplayFast.packedGroup 6 0x7746a688e5004e0d641fc935d9a660f5c9abcca5040630429aacbd7179e2f4c10181db11c935363fb81dd05b60bb40fb87f70e1614ac26684c309760fdc2058d331a9a345a385c7f705b60bb40fb934b099a12ec1fb8405028605149aa81dd1a66345c1ea8359243e32ac6938027000e160402a852b03160dd43a383910e154d560a1814517d618849ab8bd303b634cc68b8359004e14ac47c935506e94d5e2028be717d6050c0a28179243e009c5f18d170726253449d93558bfa01dc0644d338286051447888f3004d345e68b83d507a22f8a68bcbeb07ae342a3fbc2db05da07dc0a181450fee009c6998d1717e605e464781d90a5635b4478837501224d4e03b88469adb133425d83f69a9b133425d83af07ee0dd2699c2db05da07dc0bc8c8f17e6076426684bb06c20fe469988f08fef0b6c17681f726962fcc26684bb06b20fe468b87f7191e07644798d3387a635323fbc7f7037635b23fbccb706b634cc02a858106b2345c1cb85470fee1ebc1bf47f78b021fdc3938d4ca69713340a184bb028a05ec013835907f24d2c5f993530362323a9a9c1d911e64d4604888ef91de06d46b648ef90920d6c69983591a2e0e5c03b88eea69712ec266835907f24d2c9a4534d8f561f7a9a5c4bb099a0d641fc81db11e64d2c5f183d117d54d2e1ac934aa6930d649a481dd11e64d2e1eb83d51a154d260d88bd2a6872fdc5f9854305b60bb40fb8bdb02860b8c0a28bd70436081447281db17a605e490f802717c60d6c5f38055072e1e7a472c143028a23944718026a67b076c5e945b58d6616d4267533b839a087a99bc35906ba0fc299ac52f0a46197a999c16b02ae267a992c1ab04393ff6060838d081900260048ffca60b11642054b0986562c2297bc2f904464bda110c60b043b0884170821ca5ff030c2fe821ea5ef070c0f152e38dde46be2fd91aea5a3198c15151eb821e02c40a751cf8356012410d51b38cd647228d7c3370dcd467e4118fcea2e313a49714ff789d23fda73fc4e71cfd428637d8516948313a4520504389ae1e6a5dac64f17693fbe21680f29dff13fc1c6865c970b06ac1534aff89a21442577c2270386170c546c09303c5261e4c38826951317b4543c32b09ee1b5a532c3310dda0d2252ac3051f4e194c39c882d2615290637c91fe945714bc968488f89c21af2445c1c31dfd20ee355866d048620ec36a40fd89162a1a06ac22722e1002654680fd00122bbc57f8a55065613dc0a88a2b1116223c98c8a8f0fba20848d686d70daa3ec42f585ed0cd629945208a89065a030c718822101c610347508107035a00d422f80d494ab03f457f8a8d0012054452a4ac386160d2252aca2b1116223c54884a90de62a3c2e087dd105220ac3b087171cfa0c142738a85150e024c7d3931114aa29041858fbe951b03f40048aff151a3fbc0a88a2b1116223c548830509521c649a7888d151e2a1418584d10b8e2b0c5c28a8706da47947d34a8d82a22a327f7c0fd09ee1b3c57f86fb0a2e3f7423a82ab208613a47f782bf14ca0544547919f150d3fbe56181070bd205445478fef150d410e07e90a115fd3fd63358fc3a4f21192585c6a31f861b52584d1af029d1ca63798728960f0cb49764b058f0e1d740f04b038a061cb257fc15123652bbe0a891ea94cb05445324ac382a229522ccc77d05a503f68218aef0b322c1c07e82ab1586284a573c4e71cf903f607e8a1295b709540a540fd8b322c1c8218aef01fa2b0e0b38fdd1609268698591e502951c66273888c81fb410c577930520862bbc2cc8b0725fe00245618aff16120c1c4d092f701fa193c12187189343198c337866d16062c2c28083310de21b922ccc00915862bfc584904315de16644d092f695a320d44138fb1094a1af24d0c2ab0b820c1c32786b9104e1dcc1618a1315ce473c07ec0fd16011cde1ef84ad0a11166657f8b0900122b0c8218aef0b320d14197832d06622b9c58587371066208c3ee47378cda2b422ccc599161600245618aff16121f74414876110421d8c8d682d905aa0b5c2e0830715b62b9c99282a30cc62b447bf821b018617ac4d086d30466023c39b4ad195a23fd4998c5ed0da54c960cf81ab15a23fd40e1822726494cbe0d5821a95b71664585904315de00245618aff16121f7441387130ee620843bc830b15b60c1c12183250c9e0abc33682630d420a440c08597033e06fa2ccd04315de0d343798598a65b090c1578262a64f20a43b0931095ff0024561830515fd4c5637b834c95ff410c577931515fe16627d6c5ed10761b5a57fcaff09d639f257fd04315fe3eb45828aef26331be4987c4e91cf93eb698787e71066410c577830f09aa2c0498c8b0b09e2122c2848417160e1bdc7df834b1fea0cb47d68ae6a64b17b41075319a0862bbc98bc30f0dda38ca7d6c4f11f594c5637c8598a623070c11381e2a61f002456187330126138c0a58a1301f62c02985c5c709c20db2365c4e10d954bee1e183f0a5e30b440ea8262a5df0b3413252cb8bfa030c207523f88f6193435151c9885211ec228512189f214527fbc6f51cf9002682180089c5b12ac21e471984ca1a8c38c881a930f1f3421e45d187964b2a2e6c5d10b9a14fa45fc4f3247d00264c380090b33448458241c5833e4bf2004c98725de2c2c577830d1c5a2c2437c91c909d2) (ReplayFast.packedGroup 6 0x514600802691df03740a181450076009c4778c01801230040ec9352980303740a28c8b0c4601dc06485fd10c123be1c892c08edb067416d82ed193e07c42ab88ef0e5618b43b6926a89070dec26684c317ae2f4c600926b09062fbc1dd8c290811120e1cd84831de930060a18145199a2f8c2b0803b06ea009c1c885390be6178c5fb862f180133362c083930be62fdc3958bef0c463a8a65bc2db05da327c0f880950052067426684bb06b214a429b83f30bc6183c65b8be317ae0e4c2c085f317ee1cac7518bee996f32dc29b82db05da327c0f8819d0a52133425d835907e6178c04a82e324ea333266ec1d918f9333629b85290bc60d641bd84cd0986051406484090c5e348c1e983931a9932de266837b1d01327e2668143098605140bc8039004e0d6c2058095028a050c90f84cd09760fcc0bc8039004e323c0148c9f17c62f5c1c98cb7198b01dc00448d1913e05444684cb78b0201540a280c903fa1e9a64fc145028605e401c8027243e327c0db82db05c60d14677833d117a03460a880d0993f03741e983931a9a2162647c35b17ce341c1e9851b918a054444840958286051428d8d2706b60254067c1790072009a04acc8f0a36349c5f5802910923064067809490930bb417181450192101410d451b97d600a406c851b02860514647921f1092342a647cbeb00520bb40a182db028a07c400381d900e2312401388b102a221d2624c8af02a221ca424c1bb00ee352438ec3970011146e6558143028a025406481fd0a36487c685858100aa069c3ac81bb0f5e35241cb88028a37160402a8beb00520bb40a182db028a07c400381d9108e21240d380270ea600ec3a48f7b1a1502566558beb00520bb40a182db05c6051410c8c19040621344258027007207c400381d9136100161c9802d0842146c3e180050e3a0252614c5570c5a496a4f3c1f10bc920c66858c7d0c3620c24e2c62d075926de4e289c9136e089c4f349c9844608ac4df49c59362272411889c497b7155c2f1852d0b512a160268fd69293494404a493ba37a069a3e2c21718e51e8626684c308111e7e02a879e87f316bc34640d190e2055444440298052034466c819d0d22339c34b87a08053034466c83f9005200ec66483a119a100a60688cd907f21f140148bdb099a12ec01d8039006e332463b8c3b19a20fcc74f83d30f4a1c440c680f900ea2a123e2c5470a9233240238c768f43338c9808cea87f30fe466a44278286051429d8d9a87f3034466c819d05da050c16d814507f2009c0bc817b0a5614e40f88c9f0aea35546688bdb099a12ec66483f3074216ac30785e287f333440688cd917b6067426682ed05b612ec1ac85290a6e33241f983d3118a0fe430785e30bbe33ac0f886c119c606dc34c8cc487f33a7c3d087c507a60e8406d8157084d03465ed819d099a050c25d814501a20fe4013835906b633246668cd107e60f4c1c9893b12920ef466a494986b2332429b855719d618cc2ef86c119c610cc4a443f982f20b6c17681f10a720344485819d0aae0fe42d385e3077649aa1fcc55707f1303614186469217050c0a2931a91df133426185830b0e102221ac3930011034601d8cc9005206742ab82ed05b6034466a88ef0c5a16bc01c803703e231dc61d85e30aaa10d41e681a30f4a1c440de8801198923be01d8cc9006e00e448540d1807633245ed88ef0b0600e401b80d091df00dc0ce8c0d077a23ba606c03900763324485cbdb01a3334493583d318ee30ec17682db05c60ba40a28071036a06f410d8cc504ee032412c8c0d01a227321fcc3f90b5123be2ab862d0b5123ae32387590f5e0e0a1fcc63319d506761fc8bdb033a00dc0a38c3a91cb03741e989ba87f30fe40ce80371892051c5f9470b80fa033c04a43f985b60bb40fb819d11ca00ec01b83f9028e30fa1fcc4bb099a00ec1fc803703ba0f5c0a38c4501ba1c2a472c029099a0b6c25d82e9007600e401b83f917c630a45e988e517de345c0de8a2d17be09dc15c8b3891cb1f7c3a6921713fa2faa3fbc7490ed11c2e03889ba833b0b6c17681f7099a050c25d81450e1623940bc8181243e1fdc01383f9033a23ac0ee934926864d72475c4bb099a0fe417682e317e635fc0d8821b196e0814049890a833b0b6c17681f711ca05140a18179004e14a40ce82e3116246a40aa88ea91cb1c2c16d82ed03ee050c171814519ba35b46148d3311ca086c0bd802706b2345c614935117e523966148d33028605144728c8f1e0a35fc1028207196e30940bd80c9004e032c4774f0591ca34cc2668143098605141ea8d51081208141ad92c91955323e4728143028a2fcc5fb820517ae05ec01383591a2d30a6614933d17e530a60ec81dd191d30266048207040632ea604c4cd098612ec2648c09040a30a266ec2db05da07dc26684bb19ba3c145ed470b85b60bb40fb84cd09761c2c66e8bdb0fee3c161fb8c7703be34cc1ea8cd08fef2f6c66e82db05da07dc2668143097605140bc921f004e0fe4664835b07ae3334479808f10b21fdc6a6c07712751fde1cb81bb19b11c2e16d82ed03ee13340a182e3097605149a587f70e1608646a68179243e009c1fc835b26aa2f5c5e78be317ce0134782839726bb06ec5f7535583ba4d744724d4d85c60b6c17681f726961c2c10c87f7099a050c25d814526aa)) (q (ReplayFast.packedGroup 6 0x74c2668143098612ec2648c8f004e31f42a38beb251a001c2b987270c461fc44318c0525420aa43e2840898fb13342618d071a1631f42b986230a92167443187f1184a0aa49508ca5042e1022647c17b1df64a840fe8c730a922fac640cd070f4e3292639c4cd098612ec264928d18e61e9e02a87a697d700cc5f54bef98ee33240198bee988b13342618c30987f30fc0378028987f067426684c3006a3024618c0e108152f4e5e98cd08f430ef40ce8c290f41309668580d71821301600380d718093056019855524d130260a280a51803175c0534bf7828a085c03080c897e7006c81c4bef833a051405380a5079a074c0f68c770aaa2fae93991f524d12f9e0fe87a78b021e9a400c5551001260607f80fb13010ba626182e305d2132432486c10dc92f8e2a3927297bf16bc36d8bd78c5e18325e9ccab040630625e8c56106e12f3e0a68c64938b27146a4410b82d6042a4f6c153119927360708028938b33346974267a4fe099a4dcc519232502360a18145011926ce0a181450a6e14e401348ef899a130c932802891cb26cc04989cc833b133426188ef081606745f988e500820d640a1814500ba0ebc013852b06ed24ee0a1814502f601a401348e591ca12ec26683f1033a2fcc17682db028a00d40f980ac921324ec93448ef91ca06745f982ed05b607cc07088ed899a12ec0a280ab014a01041f848e5833a2fcc26681430976051401f8885243e0fc492380e1033a2fcc0a2803f099a050c4428179004e0d6c740488580ba1dde26684c324f906760ce8c2501161dda067c143028a033a0cec0b1099a022c261840b00ba06723bbc0570339042e3bb810a906313948e047ab910a054445c47a587363a6a3bbc16d02aa26a23b6cd850e571fdc11d4725840a36d43d4471182a220fa2d5c0330aaa1c447bd43fb82a225f2085d33313c902561d18008805b02540168397074634aa04acd071a260e74687402d805a34ba046c5290a56009a016c3951abd00a6046802d005206d46a44029811a05ec600802d1a16151c5f5819d07f616bc26684bb07e600a4176814305b605140d881f1000e27c43a487f3012a009c1ad85291a4e178c1cb85730c1e3bba04ac037028e3112016c4cd097602340bd8c0107e600a4176814305b60ba40a2810b01ba06d40d981b103e200b41ad8027006e01c403a8277137216ac1d08095187e25f407c89b28b57344c64581d911c900b62d58d13191634bc1e9802d03b2155493483930e2347d493945ab899a130c25d84c90c46120c3928e9f0b561e942b987111b0a4a32392cd0718fa15cc6c285490f55120e1cd83a11a0d042e046817b18022f8c01481b5036606c45f78bdf17a60e844f680330a8e050c0a2802706b62f9c2b987270fe61d240c69243049e042c5e843fb811a05ec600802902860fec0d981b10e4a120c5e98bef17ee2f8c5ef80330a920e8497c87f30e920634921824f17a21c7e01b810a890700a4046817b18020fec0d981b10e4a0b6c17681f1099a12ec1f984c3081203740d8817b180213340a184c3028a0d6c013807100ea26e420780c903fa1c7c47283a109051c965f58d0b1aa2352467a800716820e8c1cb8d451a4e06bc3498d588e3f344c63e8d1b10621fdc6c2470b86b61022241c1d919150fee0da808c812b33745f1400587a60012046c2ed05c6051404683fb012a086c3d080c906b6050c0a28071004e02d6459815110f10256046819d0052025464f82db05da07c4241876d01690fee046848305b60bb464f81f1012a00a40ce871f0eda02340148095193e0b6c17681f1028a07f4064870b099a12ec395820518e607641fd83f30e4a3292395c4cd0976324c0ec83fb07e6346c392c3d300e234ca38fc0b50e161c7c639820519251c7e0ec83fb0e3e32cc6528cbb07422d0238fc2051a3635c41d086230aea16aa385cbd7040a2fda1fdcc49180102d626684c3097613242028be7251a34bc0ec8d850c461d3490b8e9f1a0e3504600862f11f1023624182db05da327c0f8809500520674171821907f6023460480b5075a00ac0ec872b1b0a1d2c3a6871f242e1c2c74f93568e1703742b0803b1802211c03b8375079a1c2c60a803b121630042b083af11da1c943178c308e5730841018cb28e4b16bc2f0860d11f2188c115841b0eee35ea1d6cc730406301205ac4cd09861cac316926b075a102a046c09500520fec06e82e305da086424182db193e07c40ce84cd098623bc47181d9012602346408c73180a2424026926b081e02d43928759138a31cc8eb8c8a91df025401483fb01ba0b8c176821909060b6c64f81f1033a13340a184bb028a30041f988ef191e009c5e78cb703b231f41d08c8a996f01c44d84bcf899a130c5e74c01828605141ac803b004d23be04a802907f60374176848305b6327c0f884cd028612ec0a283f3191e23bc0134bcf8e56103a477c07500e226e21fdc2ed09060b6c64f81f1012a00a40ce84cd0286130c25d814517ce2f5c5e7835b081e3004013803b07e62f8c477872b07f62fba600c09505c60bb410c802917ae2f3c06b820301c6212a477c4cd09760fcc5f1872b07422fba241c4cd09860dec2058cb706f60b6c1768c9f03e20254014819d09061e843b688ef18020e6c666c3931a25300660089ed80ea00224dcc9ed012626e2600c0dd0286) (q (ReplayFast.packedGroup 6 0x2eda300c6010c0d47063368fc683c70be40f151bf80160412021c27b008609e28cdc4eb22792ece8cd849909262eca8cdcaa1091e2a2a874c5fd26412c8e08b8113164540f62e08e4aa07305f40bd821a9fc3393435c4fd78a021ba27d9d0551f16077c6de41e59c9a0792301c6030c1214fa7c4c52d0bc13dfe2f58a869ae335c410e4f7b807a00fc13e4bc589262f12785c7d908993c1621684ce9deb103c20683c9243111f6279867117ee11f4214811721d13a8e8f08d169d3702c42f58e209d2f20847e84e81895e10e2725c30703c639341b64e41856626ca716c4e10b7e0db2714c439095e0f620e8c1d105e5366e01b81048c4f138c04886269aff35fc35e420b864246b43bc820b0f0d174e19885d284230ca42f682108e6b1cc439a91ad0f9a38b436b462b8b3618aa6bfc4a50dad35ee2c88680974b0c841948ba488a319bc214847b023211426b8c5930d01174e37885d29adb12ac3e5843c8c4f106411683290bda189a135c2e704d607ca6afc66d0d45356619086e69a1f0c440cc8d0e804b004c01281048b1f163c30643cf879e10e26a8c1bf0c660d326a6c66b17413506416836c980330040f84285904246b45fb419b8622066a104c285041134ce1c28d2f89fe1022695c2e703e1349e32c827e8337066c2ac82789a4716143404d1b801a032268bc329117d0826190828b041238a2094c0590251344e2c58a2b0d01343e01a81f08dc7066c3714d0b837e016c7204d07806e09f22a8c5550066154267ac113052533be33686d299d7091c074827699cf0b9c13f4cdd85fa1aea66cc67b0dd133563318c088dcf19b4998420b84161b4a2e9c5f90dcd0d3e2e9834e99a30e142064ccd82fe0f12664c3d721651b9e28186e684170b441058290818b031c06249b38c9a124c7c442978ace19620fcc58f02f60a5c29f81cb05e607e401e89b299772aa408c8a1a996f0b9c16c827892d729b45d0811515d525a64b4896b0a7d0f16123802683a30f141e381d0996712ec26688ed07ed32be29385230d09324e649827e99570bcc8ee81cb0a7d1c2e1ae870a994b007409446458c8a14fa303c6070a7d327e3b092f6911f16fc4474c9385ce07e2647c26903f117d62fa85f70a7d322e27f840e990f071c0f940d5865203522a8c41d0aa121262c0884889070e6c24147a581ae1e92640c2ff25e131f6278919a90ef0e6c43b47278ae61c9a5f5c32925a527261e18bea8c7b154c31e422984522722639c311244d317e0198e9698b301349744c0989ee30225fbc32517ed311627d9320987f139c89e410b8a0a042a5efc58b17bd30a602a8f0a94cb0c3c5324437806210da320c0590c813096183930a983b13a4953409b88c2026a60cc2fd238d17c630a8579040e16b42f8493b86b624ea520c30f148130461dd870c80d301a46434c0986561b52602c1ab1c952fde2798fb297df13f419a86e497d74af41f94be789ce143a5ebc2e117a70b540f94bcf845649ea5dbc6f7240527361998f7e92170b9c16b9214910b086c10f807f237d1b8e1888fe104f10fae17e8fd0866f0cdc2fd86e287cb0f941f584ce852f157c1fc4295852e0b3414a484d80b24882424c16125ae1e023e2c499092e12245db47a18abe4c0a31ec25f0319130e12785e88907015443b41a7a3fa2f8a037c63d034d00b6016806f075b015c4e6406f833a120c016806f00d60e4462284cd05da050c26182e30976051401484110a220eb41ad893b004e086420787a10f8a33246878c11194a141c101890e8f8b0b8c176821907420e7c6af8cd5183a32bc3168203121e106c48847a185c60bb410c8bd3121e055c45943ad875a34ac693839f1a0d0eb61d68d0f0732342a1d6c39507263512037ccc5005b31140ce8143028a01bc014924707da0eb40bd802706b606d401643ad988a05140378029014a074c0ce924707da0f3464987a107220eb4950884903fa31cc3bb8c80875b01bc0148c45033a324c3d08391248e0fb45f78145014a074c1e682ed02860b8c10c88850f8a0eb4425884d004d1f163d08391033a311403780291926491c1e683ed028a02940e98bef110a30240a187c50eee0d6c1da8d131a16009c3118860910b30943bb8c0480df01bc3d047c5828a02940e99247079a06746498bef0eee31f23d0cc45110a01e2016d247033a051405281d3079a324c6048483005a2fbc3e28c8b1a261dde2aa8bea8907120c622805d076601e4241805d07660d6c622893b028a050c0138029033a1044485838f08be0b8c3bb89b3099a0bb426180e10432103c6148c21179e1e824e2c0a10bbd1e860ce84bb10da059c0b288cd117239f43948bd68eef00a462282ed05c601e407082190f4233246088ca518b2080c3bb47a18f4223be1d080088f430b8c176821917a6317c60c8777829a22ca241c7a111de06743bb8029082200242418d27072e342a3d0c7a111de067426684c324fa00a420889c5001123be3d084cd09860e4461f83b9188a23bc66c8d2f191e2f9c659840b099a130c4e68bf708112f9e647814500aa40f461089cd17ce0322647c05b00ae32cc81e8c20988b002c01a802891df323c62288ee992705146494c4580da311401448ef833a05144778c9383da0292647c8ef072213342618c4517de49f43e24c7d9a0e329481e8c108f8b051405383cd014a) (ReplayFast.packedGroup 6 0x151c3938caca7bb1e9c6848eef0c4634a29ecd3db27b233cc67885470e4e33da9edc5730aea32a29ecc6b30d5e20649ec858b0c1a183c7778d1917be34929ecc6931a4234fc2a387271ab54f5e35986b102f20d642b4853f0b1617ca9eacca327a71a4c66045f38be64f4634e86911a0517ce2f98cf91a064adc9e7c68b1a0117ce34c85f31b171a4c6b445f3a56e1a4c6c945458a8a33cc69b92f90d321a746848d3b256e34b22a2c54519fe1a646c585f31a3a4adc34e8d648be7151c3938d528a8b15cc30c92f90b3a15149e785f3194d4f3e2f98ca3197e1a7495b8cb0a79b160462c91bd18294ee618793b880df015403753cb83b649a29e2c0d302214bce026820300dd36de0ed8db6940b076c60a87f78fee08fa4fbd2f3140a171c4fb52f38b8617044fc406f8aea01ba945c13325e5445688a913521f60e7c89f516180aa08143d4928b047144569e29115072645829e2c37b07324f129e4c05700f137fe2c08dfea78f430c1ca90b2a78b44241ca9134a787096c0ed81888af315e43f653c184b644125ddc25f1d752d7e5af85c717754efe1859397068d4ef654c8093146946fe003917b04b6436200bc017237d4eee050811ca7731be436451fb89ca14248fd8464a76f0d3419886fc99bb49e466e53b584620cfa1a7c30f0dee0d3a9d9c32b117d3eb635581c31f59261e8c78653130d053e195814e9917322c206445189ea11423d2c04f0f494db6191936c8c7b00bc31e442f849a10ba81cc2ed005a16e416d81f681cb4adc0724f8189ee3e02442d03911094c1627f9304905f13cc417483b864a20ea916c31124594ec60ab816710e14ebe0b38a208dc71564371539f88be4e7a9d3d3a701594eb60b38a0ea75709e44da8276a7530c1c35d53a7803a04129d2c015001602b29d1c4c10996103a9d0c63108194e7e033838ea73b005400580a4a737165429f4c8b99160e3a020c04106e54e6618986cca72f0b7c16a8278a72b03b4082538f82f24e3a9c9cf7b24954e4676e81471bd5485618882c5068a0b8490a538f82fa07ca9c6c5b900594dfe9bf9080a717076c0ec8deca6ef07d41b8875b0aca09f2963d37717a218d2023c55f258e179a020c04700814e260ab85050a32059c4bd426b862209aa9c3c5c718f900fe01f80ac813f027c01353858a5614e42f3400d801a002c0644cab862232aa664ccc921a105b60ab816d02ce28429c1c24704fd19d619a86750495324e24b8c92a6f7278c32689e8992712049bd45a18d5e09142d040458aca1962020c311008201146494431871e14bc21853818c9a3f0a9bfcdc307ae417a1e2d1dd078a0bca9bec52f1f27148c32c448b892e122c50b4dc59b8a077c7c948b1918a22c436588dca6f7122c54f53798562260a9bbc5a70e194dbe15989d4994b00546524ceb831e33aa9b6c4f50232053a315c4130c5546e618f91b9117d4b4e29d85290cbd38ce71993109c97024c7255203906635627f6cac902a228ca719d2d30eb92dbe4d48151131d07fe0ff878985560d320ffd37303fe140c19886e50e5a17ac09592bd24064db43c4815115651e269b6866326ea38cc186878916de3fb4524535399ea090c9a9877a8f1305449b7878914654dd6592815115611e2611381c306020c8412186a905a61e243be814d052507fe0ff937395be054452d41ff869a0aac16181fea6e32fac8f0888ea66b47845f541ff83fe4cce55a90af82a22ca20ffd333061e0d2c7df8317266a13dc9b7824302a22ac452483010cda17b46ac883b106a1df414881ff215d4cd65928a1b15d62b54180866d1ab248843288b1aa6674db49b7815126664cd29b7c15114d94db650d8aeb1fda2c9a8fac64f23e94dae3be8290a5fb06ac97e5369a3c21af2591c24326a525ae591896a95870cc4561533d8b36002268dc5670cb52f1e68d8bc71725346e327933c97e74d0c5f9853e9977015c68d807896472c8c65d53638c3a42229b0c33125ed4d7e00e8017019119168e88645099d2fce5f9802101914d5e20283be9f4b0c0426f8fa4a4774d5c91d52a7a6661b2a561c2c51585075e17f81d704b6094495353518b824d42805c20d20154d7617e86bca6af0c0c10553559fd60db25ffc59117fd3dfe41c8f7ea6a7070c17f8708a6a3193c35c4cf584860ab467a436d86060db212bc75f0e12095c0f051efa3de16bc981534b862a0bca9a4c1f10b5e158c2ef5343803e00640644fa986423ea25e3c651178d4cf63268b8ca66b47545595333a3c24aaa125c24b0545040625981008c9306ac19991e8885f10bc3244d4d8cda3532256c01d014d0f7e1ef84ad0da94cc62f586d0a64b1bf490e420b8486082a98dc303111d4ab60bc817b037d0b46168824125594c2e01a80a6a607148c30652ed861a4bb2921c08b030220cc92181f0a5ef0c341a5420b8d5619b410550afa152344c85752f18cde0a52974c833117d336619a8cd8a5af03fc3288264a5a746b45f5463f8c7e4cd434052c98bfa4c9295ec2c30699205e41382b9102d4ab6151819f041d4a9e3c7882d0d7149ae12482f2a4b74754928d1e1117d490e0e08708a463157408e522789ca03fc9565221848620cc41a87710efa1c4c132829302621a8a90fc4e51fd24aaa90cc5590cb547d62729230a38f007c00880a6897f12fc1f9403f807e00f413b4607865e)))) (q (q (ReplayFast.packedGroup 6 0xd9e35686af040a4ca430786ff1af905de0dd81b1196a058469881b719f60b9417582a118ce16cc14487570f06336c67d86b105ba0b943568345067a4a2c5cc824f0c9e346c6ba41618376336c0d88cb5036e05dc0b08cb519f6319c14482eb05ca0a841778367080a086c1784367996a33ec633828905d60b9415082ef06f905de0dd81b1196a06dc67d80af07220bbc17282eb039e35e4151828b02ee0d9c1bec21905e3336c67d82dd05ca0bc21b3c177037606c465a81b719f602bc1c881cf1af20a2c17582e50546336c17782dd080a086c178c345067a2da20bbc1bb19b606c465a8161840a0582057c1b7036206ec17282eb0f3a46ec0578cfb196a336c1b38c6705e234c40bb81af076635e41518389273d0bc605781bb0f3a06c41548cb482ef02bc0dd879d237606dc67d81b1196a336c1b38c670d621abc1788c230406013462c817722f215b414187f51af10bc60dd81b1036e02bc66d85f306b61e748dd8cfb196a1acc17784cb05e2130417284b902f2101410d8d730af608140d2837d05162ffc6bc437d9ae634546b08cdb0ac6159c6b78d750866185431a8b7886cf01442d982890f5234c40bb816196d635ca057c79d24e246ec0db81b105ca0bac05785450fe647f41be82a1070215d48eb843706ce01443c087a9181e33fc67c8161080a33ca1b3c6b109821abc2638c571806318c3088c6f06ce317423580550d121ea42c58c6a86cf1acc26582f1098212e40bc835b0b222ffc2a585630ace316c6348c6d06ce3182308cc6305164b7c3a74437a3ae15d421b8c5718061844637828b0c8e1d3e0d28c5d040a10146354611835e200c62e44378aea1e0495a8d03035e200c679438183620df43ce927118a218449ed8ca900a60dfa1bec1b1036e1e7405785450fe647f41be856d0aea10dc9ed437d836206dc3ce80af23761ac4357837d0e9e475c9ac82830fd60e042c887f588ce1a221c0d27123761ea49ac82830fea1ac435783810d12162c4018d368703110c2308381109b1a7469647f58d621abc67f858b0d12110c233838119e51fae3ce91bb0f5206dc3f58c0f19fe10141548cf28fd71e748dd87a924e245e46178d8d080a200c69f474f86fa06c43ce92710c220dfc6544611836206dc651879d015e15143f991fd0c224f4a21bc1b106b600e435986b102f2152c29f8ca70ace065c65f84371b8e30e2308c35b0d66132c17884c1097205e42c881af17fe152c65885630ace329c6568cb906ce32fa1bec1bb036206dc3ce80af0a8a1fcc8fe91bb0d66132c35882f1098212e4357817900021fac1be835b0b2206bc23381cf17fe152c34480770ac6159c0c982830c2232c465392c5197d18468eb81a503fa08143088c1f18264b14616461185ba0b949ab86351aa60d1406f89b686fb1fac00081b1036e1e7405785450fe647f48dd837d00aa305c308874f040a34dc2c5854b1a122f8c62a83cd13fa3a7c69a8be903da1c023a7c0551ad20b7417281a505060d1419e8a3f027e04e46968c4308c22132308c2ef0d620b9435781fd043606942c582830a961a2468484611a5a18449628c430e9e34ea1bec1b1036e35a43f580010f3a02bc2a287f50ed61fcc8fe927105de0b94654804f18160df40fe821b0b16152c6538be3079a0cf45ec862319592f6611e823901b2074c3808bd886fb32a4004804f1816016403b935f06fa04923f5c1b1036e1fac9704c17a3ae015460b52e19ad24b849e9437d88860df2970c0550d2634fa6b4ccf300aa328a62accad00aa34a23f5c1b1036e1fac62a4c0d8c9616e435b47eb85ca0bac15187e10fd61f846b48c0d1a0535a63f0828b0d3a35a262ac1b1036e1e7405791bb18aa4f548eb8c2f0d26303a62ac2eb05ca06c40db82a30f3a46ec97081a518aa328a970c1b1036e1e7405792e1198208142028d8ca5c30bac17281b1036e0a8c3f08c0c98ab1f8465884c1097232b42888507027e29b2606c6930d2233e2057d1bb015e32823f0c45f024d02be66380af18aa1abc3498ce90d3a335c0d78461199e3034341479d836e06ec356879d19b6331c34c8ce50ace1a4c9008ce88f3b1fc43ce81b7036206ec17282eb0a8a33ec65a93d71a62015497086630fc20a2c8bc82a318ce1d643d78dff088621346238cfb05ba0b941a293d9867a04e453152e1837606c40db87f10a8a1e749eb8d3125c21e9c65a52e1837635e49eb8d31036232d435886af040a35cc970828323c5152e35986b102f20d642b4853e86cf152c21983d106cd4f5e0dd81b1036e1acc26582f1098212e40bc835b0be634549eb8d7917fe06bc2a085630ace35846b78d7508660d9c1e88d4aa7af06ec0d881b706b633ec35986b105ca0bac0bc866305460e2429f85670d1e35d25b5c203080a308a1c4ccb505160bbc172858d043635cc1028b6b07120ecc5b68a3d1ac2112409e8c67109a311a2f9c35b196a33ec35982ef09961ac417884c105ca12e417581790ad20ebc5ff853f1af20a8c2c6828b043635cc1028b6a8a8b1acc26582f1098212e40bc854506b64f5c2b48bff0be54f5e9eb8ca319e215d4777862319ed4f5e1ad86b309961ac417884c1097205e49eb8bff0a7e16349ec86931a414f6697c86931b194f5e2b1856727ae15d434c8cbea7af206434c8d828a8b15149eb93db27b207f49ee8ca9194e) (ReplayFast.packedGroup 6 0x34606888bd02ca21c21dfd2350a1108e61df823918da145a1dfcc5709f608e42cb85370a520d6c00d801306ba0084926840b0e1613a427385eb0bbe029c064860b1162146c1df890110cd22c60dd811c877f23cc1df8831104246b462e88fb1162189262ec845150e21aa458c41911f50efe4038809235a208c1df8a871161315e11c85310a52255603b85a8929b006c0099247005124060a988dc877f25543658900847308e41ad8359077d23ee0a988d691e723cc4a685c711f523ce2df85c111e508e611c800898a3178c838489fa0ea3e3c0ef8dc091130c347ec4507865e4a0211ccc5706b608e4654839507460e7c896423998ae0d6c1ac8507072a0e7c0dd81bd1a364f1c2aa8033047217bc0c69133049e4b4a11cc39118ae33842838395073e06ec68d835b20de0d640da90230a6214a43a5876b0b524454628860f0c6644c4897820503b608e2283c35b18ba0d640de90b121de338462b83910a6214a4283813f113e22247ee85a898bb0d6c1ac911506b2315c1cc8c5d0c66440431891030c1e417c67081bb036a346c80b81db22c1338662b8d2d07323384654835906b606f49e3833d20bd34d619e905c9a5b0d64670835b18ae32a482e81bd067a42c2670cc57072a0e7c1ad8ce1067a41ba670cc57073e0e8c1ca835b225a06f48614ca986b60d6465490f3074a43ba654c39d073243fa62bc35b06b234d467081b51a5a315c80c8d7b222a183c67086310c6632a4989910c9b1706f41a64d7b9a6a0d6462e8ce098af0d6469a8ce1072214c429485a91a6a0e4c62b915906b233841ad86332229315e69a835919c206d41c9902b00aa06f46bd81bb1a3634b41c885310a7635a43a391bb0f52191c8bc915b0506457c62b85f90d0135ee85a8393219935a60ed8c149a6f076c9e648d1a762234269ac35b06b243c469b9025036a34d23fbc7f71b0934de1ad835921e234dc86281bd1a6934de6b4835b1a6e41c4155835b1f92067c0df8d7b01be44aa6bdc35b06b243c42aa8033227e183c3188633227644e410281db0e564f2a6b4c35b06b243c41c885310a5244ac1d085a9226d34fe9cb91a89a6f0d6c1ac90f1037634d689b83a1225534b683e839320c1346e1ad83591c4e001a681c30d269d339e0ec8df699c3338487e839722ad33861cd8393221532a68ad8393221d328e28084ce98df47047d84c6d8c621c2a635c4e7266d1c2e27d870a98c719ac0014c6189f6133a62ec39118af14c429485a898a30d6c1ac90ef074644b423a9115072214a442a4c438622063c67391d2988313947c388309873063c08e4c178a1a142c8e84c0b8d5e13f48e845e3a122112c79245c98a4614b42f1451f98b2147c2e44c03851608140d24bff8722155c8f34be3867a4f1235ec3070b82135c35e45ab87a616aa5ecc55304b60cf43fb81889733153c9e54b6f869a0d1418786fc96d716bc98185de961300cc9ad4af789d24ee23f1c5910fc529f6682869d1af90bc61788d7c93cb132c260927c90b316e417782dd03ee2f941ea81dd16ad21366ab86978d161a5c6ad86c31a8d200e26592a28feb196468f47eb8d621abc2c9829b0d011f866be868b1b291ec643385bf10b11ebe28c938916dd1e766988d150726352a3c1c619009a1c921b3c3671a021a5c67c47818d661ac41ad939a8eb3188c30b8ce08d871ac435786c28eaf1a2c65f474f8d621abc6bd46c38b22117433f46899aa634a42028c1a8c2316346984569850615a22f9c4f7161115a68e58dfe8acf118433f44378b02015435886af0cfe1b0c34043678d3a1a646b3417785ba0b9435686af068a1bfa0b0c6b10d5e348a057c6b105ca1abc17581b1036e02bc0b0817705420d9c6bd84368a97152c68883a11a8d10de21b82eb05ca0a8426086af098e11ac341454599f20e746794437872206bc4f782eb05ca0a8421b839719e21ac435686af0d321a047c98d1e886f0bac17282a10d621ab43578cf30d321a047c98d3a86cf058405781b70a8a0d9c2b38569086e1a4c6794437872e10da2b4cd3f072e34822b3d2b70ace340c34c8d928acf1a4c9e7454b87460e94686454582c202bc0db8545074210dc2b484708a8b356c3498cf6886f34843498cf08217042c91c89a902aa27921c4c16d070329f40a8816515ed0bc668286931b2d05de0578391036e06c417282eb02ee073c15187e105e10a5e9e8829685e306dc057839102ee073c0b0829702ee02bc1c881b7039e4f440b04177836206dc0578161072205dc4f7805905ba0b9417582f108c20a8c1a2920b07120e5c6798ccf195234fc1c08c4287130b74172834505d60a8c6908ca719e2332c620838185164f621bec37d07360e84684437d9a520e5c686436786ce34b41d28d2886cf0e7414bcd8b19f105de0bb829685e30bc41cb839d1a210bc669683a31a110a5e14b839d0736351a14bc84d19e505de1c8849e82c302bc0db81b103761abc67d8cb519b6058469880550b0205dc14b8283051635e4178858b1ae61ea43ac87af0f621a0a178c6b10d5e152c1be8688852f33ec35886ad0d5e0d9c17891e31af21a3c14b8d7485e3336c65a82ef05ca086c6b9820505e10d9e65a8d310b02015401c82e505d60a8c1c0858b1ae6336c67d839105ba0b941a2833d06ce032c92243818d621abc2a5867f06fb345423083951ac1)) (q (ReplayFast.packedGroup 6 0x21622c2c14d240e06cc653454d9a2a1ac435685850a9a1fd22c2c0131a2a02bc63f8d1903b6153c68686230972132c1f882ef05ba07cc35986b1169e2d4c1ea863517ca1a342b3c701194e4bcc609454d86fa152c361868b1a4100c625c84cb07e206f40578567006215ac2a686110d12001c6ab85850d2e0df2344c0130c22187c05786b30d620f441d08bb10b0a24e431a8c990a7e162c3458c9a8c23004c05782ef05ba07cc35986b1191a352c0ed83d10c422d3c5ab88f1072618d4308853e8a9b004c25c84cb07e202bc17782dd03e61acc358856d0a7e15346468d4b03b60f44478454d82f615c42ba8689195a0f4449c4031837a159c25c84cb07e202bc17782dd03e6153401885710aea1a2434883d1169e076c64d87eb18e91a466ad87eb19591a261d0837d0a961b0c6ad454d8c9602bc17782dd03e606f415586af191a352c0ed83d10c422d3c5ab8b5b073e18d435385eb102646b45438ac48063153425c84cb07e202bc17782dd03e6187c01883970742001c06880330fbe1d1c3a591bb0ffa1a241eb8bed0e02306c62c81b319591a26068931f03661a2462c8cac8063187c2a680af0b0a001c1e880af0d5a361c018914b186d161630f854d0066076c9a64567815e1ab46a78c911ade188c01985550742159c2c28eef0fe61d24261818c8b0b15c42ba80030fd632e22b3c0131ade02bc35986b10ad6360c2b3856d0aea14fc0bd8cb88acf02bc648855500663bbc3f991fd0e922c24328818c886f07745ea4347815e32540ed8d8085e3160402a88ea82c305842b38d7c82c30bc41a38d4302c20e6c6ae4377840a2cca0b0c16106ee1fac66180af193a15241a38d43086e162c6c7879f19d90dde6cb8009068e350c2cb83970e9e34921a3c0130d661ac434883471afa161c2ad853f00220dda1a3c6910b0a35ac1a38d970b2e1d3e95b87e08d23002469285671afa0e846ae4585868e365c2b386911af9159e0de8160868f05841a381bd1af90d1e36182f19ad600241d28d5c82c3341417784c105ca0bac2638ced02c2015c02d805d00b230cc10c8cc31a8631c415082030512235c6cb847308962db20b0c34705e205840da86b105ca1abc17582a3054216142b346958d621ab434a416185e21ac435681610d2b156432c416182c2365c682868f1b290bc668282f1015e3274356824f04b617a46ca42f19afa0d1c17881af1a8615cc0578c9d0a9233b43568695256e34940198397031a1d343a492170fe649cc2ce8819079a183c3d08d888d2b35f468286991b290d1e1a38cc3036a29f46b543479ad634141a38c710d2a350c46288488d2b0b94175819f05421d3c0cf80af0982131c2368825037d0d1e6b58d05068e073c34a43479a0a33b46b5819f05ba0b941a382ef1a8623444648d8f04360814462833d16e1235e05786b10d5e348c68548d19ad6341434ac6951b2d23262c58437118b0e646ae48a9806e4912451c3311fad225e18480931341224617382d904ed1db60ec876c90eb1ab435786fe90e346d4003409f8026026404f43f98026158c1fc40cf8026033a33ac00f24c1180600986750c0121ae43588711bd20f446ee487187aa0f5c87e486ba2b237dc1e9910c90c7055c0b38a08905f193426e882e90bb12e42608514908b0c240a54537865a14da15fc2bf244921062788bea8f63391480590a88e5b0cbc8f4470ba342411c10290aa877f0efc97345518dda1cb229bc2bf084914a61948fac86b7077c0ec90808027004c46840d1815e001c0ed8cd280430bbc636401380261c2a00dd1e10d95004e468801b09ce004c635862f1cf9006e00988d101a21bec00d80210a5248741ad80c901c2004c46886fb25ee0b841a6830d0db914a62a880d10a6e14a42f3801311a21bec1a681bd0c75154600988d101a20d7637d930e86b70d6c1ae8cbc8a77436419e90888a63367c1e98e8a8a3b433c85983972185106683f905f072e41ba11cc30b0a39085e2a380331b0d00969b48a868027085c11c88d122e210643578531182e15440128c6b22e2004c46e88c9118a21c407d85bf1ded004e0688c6b22e214a4009853b004205444548891112e16fc1ac864d015a21d404986591c01154646b8151114514c625d872901a1106629b85290b72177c273802d18150d661868fd2842f14c429b860d042e0d64061886286b30d6c1ae8840842f106429885370c1a07f4294835b06ba1ec446884fb09ce31ac20585b9042e00b48e886ad0bc2074c42280df015e0d6c1ac8ccf18f2332c2a88ca0908b02bc1ad8359195a31546868d29000e1604019855512111ec629885370c1a0d6c1ae87b10186210662e840a8f6321040a88844883314c429b860d03fa08e4294835b06ba14ec4a685df11a213ec2058217018632a41c8849b0cfe218c20c886b0f62318c42e44198a5214dc2ef890106b633842df8419225e1e9c8174ce1918a0564448486391ae218c0ac88a29953006c009807898db02bc0f9494d929a317627d88d0929b1ab429885370c1a0d6c1ae840b018625348e884e911a1315e37e8fbe921702bc17782dd03e508e611c88d091f719b400148f389be19448e646c7862a175436348bd8dda07fa458d1e1150d147615f851c84f70c2c13d43dd911e16fc41487bd07b9219e4858c7284f7091415f827a8a37091415f832d0541) (q (ReplayFast.packedGroup 6 0x157c6b1418d815e3224019854923fa1d240c6854d0abe161225cc6b109821abc263881f052d0fc61be8031015e0fc434e8c7a87e31a241d1837d0062058435986af0a8a33c466385ab07e2183c30c858f19fd0fc66638cf10ade0fc467f854b16822f821f8ccc719e202bc17784cb05ba12e43178cf719fa07cc1f881db07a22d3a2b7c6b30d5e163c5ba8cff040e15bc5a08c0f107a2f822d5ccc705ba0b9425c86ad0d5e33dc31185ab17c2152c2fe85e68a9733fc9d1856f1079151634e837c874700c41be86890746192c1b343a382f6152c67c85451a020e8c3c0856519e1152e34e8d670a96004c0bd86b30d62159429f8593052d02a601a80a88d1300c4057837d0c23165c0df45e7868a493438145859ac627f46a3454d99f2096c6b34437886e153459c85bf167915362e385c1171110de5c58b3f0b862e5a1bec37d006202bc16e82eb086e1a5413c443786fa4ac40b080310a9a0b9416e834510ea18cc25c84cb07e218c42608409015e0bbc16e816110ea18cc0f986310996161c02e8c8b0e0210dc5128b3702b62afa2a6c2e505ba0d1435886ad049e486443a8013049e153401b86b30d62167c2d1853f0213008c084454d815e153463d8c9904ba30da2a6cc4d04b6097c61e45438aae0fca21bc0af086e31e45ee81df19bd0fce31985e086fb00c42a6837d188e02bc17582dd04ee336c67d82e5068a0cf409c8a5286fb153405781bf006e016c03c837d1a2a336c67d833d05ca0b741a280af191a0bbc26584b91a96150c0708bf103e20fcc0ec83d31689150e6a58d1519f60b941758c2300120d1c1cf80691ac2117422f8d79054a319c1468ae486fb336c67d833d05ca0b741a280af191a0bac24189b504f22cdc2a181db06f915360578cfb037e016c16e82e5068a336c19e80af191a09646238037049e01e42a180e118461c7c0748c6702660534508454399b60cf40578c8d05de0b745f881f103b2371c514813318cd0df62088d6e86ef218c7f64045858a17a2018c009037a00c466d8031037a011466983a519ad0116669804b07421b0c6658ce906ee1ac4356804486ef1a2c672434786fa1e72025ccdb19a60e6c6674031806200ec960804a85532fc45f6839b17d1012e00484cb098249940de8031009600ec03c84cb0982102c01d84cb097203841fb837280970aa424182ef05ca06cc0258d4b1ade32d40ed8621068e101431a8d7304360dda1a3cd4b1ade18842a781db196a308c101804d01ae08ec3b487670e921c849849268809706cc0258cad074a32c436192b70eae3302025c2a90366120c35982ef05ca1abc1a382192746163474e860d0c1e012c2a1820318360e9460f86c3256e30bc3458c2c8a87004c35986b111c614fc2b28543183630b41d28c1f0d861a2c6174543a3ae1d543b5823b01ae2132025c0d103b60e946138d6301ae080c8eb845f0eaa012c634434785de0b9420286350436150c1a387590c3e353a2a1c0e125410d1e26584b907ee10dc5ab8b33040a36046a983d517f10aa624180af0996130425c84c7000e3234154928d068e0e9464486c3256e326c3458c98868f131c26580af098212e464682a9251a32442a180071fe20bbc17281b318ea4bcc60384050a9a18d41a3821b040a2dd2154c0af000e0e6c64885430e4e1fc40d982a918e9153602b80af1922001c26584b90b0a0fdc5ea83d5169d03460688d4e886f02bc2a68437192115360ed81d917e9120e05782ef05ba07c42088020806306f42418d4b1a2a00c417782dd015e07c40e98c8d0aaa00cc0d98cb524d21d1c8dd85e70a9a34c22f3c3930551153601a805d00f20384611800918b20e7c2bf8d610d8635e2018c1bd090634546a580af191a00c40b084cb09721ab43578009072634c42a68567274632ec0708bf107e607641e98ac502a228b22b3c62f23dd153617782e50ace153410f456785de0b942029298890700c40b080af0d661ab424180071a1a00cc2aa854d1aa615bc30c85670c224be410b87f3079a1d242f3818d0abe2ed46ab461186fa1ac435686972492355a2b3c619015e001c686803305de0b740e981f10fbe1d2c3a4876b0fe64be41be803500ba06cc03c8cad0196081411d454d8c5e153405782ef09960b7425c86ad07e6279a2a6c54d05de0b942b385710b0b00d45a845678d5a1abc2c291ee8a9b01744f2448382c200c44778623015e31fc24181d303b22f940d98ca7015e31fc2a480350a9a4bcc60980e10151153601a8ca706fa017403c80cb01c2304c088833b10ea18bc9d1448385de0b74057854d03e231fc2a48623006a159c68e81b3194e120c684805d00f2032c07087831825159e17782dd015e07c431785850366159a2c2c6b309821ab4357860d16d6163432e80a100ae4a822b3cca7015e31fc2a482ef05ca07f410c84051a120df4037454d8c461acc17782e50d5e15341be80df0ace163431784050c1a15c60d982188acf06cc68e80af18fe0bbc1728ca7043608143c189b10eda304c0708be48a9b0bbc1728b530c5e06cc68e8ca7043608145974031837a02bc17784cb05ba12e40f983f10062343463f8d151a32188c2a781db0a9a2d3c1ea8be50366159a2a6c54d0a4634540578d191a1a188c25c84cb07e20bbc16e81f306fa152c361939f1a42316c06f85710b0a304c20287010c6a) (ReplayFast.packedGroup 6 0x196c29c868d19ca36540c186fb0bc223e46c186211aad060e8d4852b0a7a01bc356865b0d1a23f435788ff1b2a00c447388f70dfa135c27885a70f364ab441082c3235a3ec447440a5858a4ab2037c06f061e02941628344821314cc03b86c4814b01bc0be817f061e0bcc25d802d0b721b34295853d0cbd01be295853d00de0294624818306160d0c32d81090c2206f42dc863b0cf23be407c867283073124052806f02fa05fc179825502f214ac29e865b0212006401181830586048c344825d03b630d40968c4e84bb30ec0968c5284ab14ac00880230a7a05fc0bc81051a4d07566e581471d7104260088108814b01bc2dc85330a56004400f8345014a23f495681d511f216fc12a88f083ab0c2c47388fd255a05ec0be817f069a3f74378863111ee475447f821b104213c447191ad06524b9c36a92d111d102961a2806f05ea0c2c1a6825d0b8214f49569219082214cc295801102f2007c38085a903aa01dc05244118a7a4ab490c817b02fa3f743788631043610440a4891a88230044011810308221b8444d82b901f23afa208c167115613c40bd817f0d1221e423281c30652208441d91ad10fe4b4436a425da55a09747ee896d02ce229212ec5b90a6614ac008801f12e2170c4a782558b5201dc1dd80a507e907560ea81df03ba3e6a0eacdb903b6372a0c2d0ad03b63ffa0c1c0230022040c0bc8ce31896325c0ed868680df00b48ee830b04ba06f4037414982ce21ea037c02d23ba0c2c037825d06861c7c1558011004601dc161918708e214ac29e865b005a477417a81850292060c0bc8ffe830b23f434388e909ca090c3279354829305240c1c68902a2193c46c414983060614295853d0cb600b48ee82f50a7205ec0a48eb9213e401c84b85e1270a15d430783cd210a07548348411028e372a0eac3a11b0d0526295853d0cb605ec0be81d503b2381c07082191df2095407c88a510fe21e40a486a906421e3c6a0471f8a560044011853d02f2007c052884f108e461c41f865b0d9203e46d28ea703b23ae21f9cfab20aa07646e9425d869a14e42958011004614f40bc825d255a0fcc90c810321ce3eac75e825f08e321ec0a888b484bb4ab41a685390a5614f41f992190a6614ac008802302f2040c12e808508e221ec1de81670b523f7448d425d82f204e443d825904ba3fea238c1791dce021409f887a810b3af4779825b1d4901be008801f01960294037871f0022007c06580a50a7214ac00c85e10e4e036c238905f010a01e2238d385079a14e429585e10c1e11c41f98d8a88e305e40038555005605ec80280cb0022006483f857508e2361a393c0cb0a7214cc295817b02fa14f46cc872704362fca393c62f1b9901be3938011003e032c05285390a56006406c80df0e9e17849c2860f079a36643a0862d1bd61d5c0fe806f08e30e4403c406f82f636ec2ba8179000e1524295821700de376c2388de48eaf032c9a1474181be05ec06c8dbb02fa086c6f7820502d6243a393c011003e032c05287410e4e1d3e06c80df1bd91d0629c852b0bc24e1437d8ae68e4f004400f80cb014a1c7e6e480db21011c0e0be817f061a4e3c9c682f28e03247432789708dc3246c327896c8d932194327884e8d8703fc43d469d861a00440be8179003e30049c742cf905220b43b0879903c60b3c19f469781961a440b488b88d2b054c469469182aa054c4294673923e170448e46118ce6184448f46738c9e19ca346c8e70c9e23f2344c87b0c9e2292343c8e701f221ca33cc8a10b822292339c65112b5184632689168c0b06ac912437393ee26ec4df85bf1381029e78f906b20961d048304021815e0bbc01081f10c5e0dca00ac0150016029a301c4ff070a19722fac119055e19bc19191c28bcf1aa426e878a87b70f6c257843a8b9b0d8c26d84408b57088c93d458f89b60d8c1f045858ab248022bcc32f2351043608686e4825319e4339818c801f04a4007924487f3071c904821923b60fe40f8457789fa1bcc19886e486271404370428d8dd60c4c36441eb8c0a17fc0c641e783ce07ac1794289851a0a24804456f9e5a0a2c788454d9fc6414a2a5c39b083e4a0c99c454580fe00f4009453f80ae0384972410d8b1647fc2d7810c898f071c5e991e8898316bc2c6818c8973140c1e485ff081d12a62bb8c028027004c7864483802632aa210c01319990f1600983c487e3004c30143a380263bd21bec0130be9031600980c483f3004c0fc4373802622121b3c0130b990d1e00992cc85d7004c90d42e580261a32154c01309510436009810c831b004c29f40278026009a025c3530af100c6018837d009602bc3084177a38a29d40b189de82c3014c43b40d7806a30aa025c00902c200c41be80d70b2e06341a38483256e012c0bb860f015e0b7417283450d0e200c17580cb01c20aa41b9839b19e6320c1b38d3a86e702bc67b80071aae0d9e0ec8bd885d700ec0548373258230fa152c429052f13744c3418d852e01a422e859702f61e041528561031a0022152c63502ed0a5e175806908ba0b942ca939f054a07ec2fe8176831b06343498cf1074233da0c6cd210742356a06bc37d00621acc344817b01ae0a5c1b387e30971035e1d1868902f60df401883f11a2212e43c0818d0f861fcc66b92f91aca10146a38c1f0c46035c210836707a2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x193c93c879a87f3050c1a39038835b0ccc0e38219035a1ab418a83f9068e050c93543f9862a1ab419981c72072404c1fc435b86b6370a0f3c0af03cd1a5627188968d2303fc479468d86664bf215fc32d057d053e27b814e8cf302bc63c425785fe095a0ebc1df03ad0826106820885a30b3416843a389fe0e8a020cbd10081181617f93508bc3155c37145d7864633d2238c50102521b921a1c32d176d0436280830f06621bb40868550851f13fc87440b5862a17748cc402198920084052c28f0cf100860528c4902f605f4238802105aa0c3493a8342804314a40088023016a3efc19780210bc111c60528c4908e21a1c0bf868d1096054c459447182f605f416a830d06860864061817e86870d0c483428f862a1812052c0a5189105fe348834311710296294830d271e16e4016828f0baa175c05284710c6605f40bf86b90d2a0bca35cc077006111c6186938f051e17542dc802d0d860d2c32f825d065a11c445b815110fd11c607b865f0a5614f432d835d2556085c238465f91b20544452425d9066208c41840a58b7200b436181fd02f62c1c32f886510d2215c42884e10d724d0c42186e104ba18b454388331046029436486b68d731bec42f8c7d10b5197e0fe80df01a6197c9a18e790c661a561a092ac8cbf05ec339834b0c5e354c1028cac851f0c349c785b9005a1b0c14786870d7220c441091ad0d2a2c1c32f4695845a1a5232fc8610cbe21a2370c25d1d0e080c82246c382fa05fc357833105e51ae634e8865045a25c234bc6ad26951a360fe817b002205f40bc872d0bc20c34283890b006207c49258391079a0fb4202817b02f21a343d38c750eee329a346cc830eee3422344c33125111a1e29c852b02fa05e40f889c5271d00ae015894924d119e6147852986861eaa147c28f0a5214cc29586790682255495646798d5a19ce381801e851f0c3c1a583311fe60cb429c85330c1a19cc1ae83170a7a03dc1a6868105560a3c0b38151119a22cc45b88b515ee1b9c33683010c964882147c879051e17b48d1435d86ba237a339c8d30a7214cc295853d02ae4c3c4b4465f9ab22142294c5290e22210a302c5d5271d178619787028a5314a42b7c16b13d915361c2854c8a87126c9264529a61e1be434b44118b3646421dac41300110d0e0b2815510d90b4e1608604851f19b443f428989fa4b8a12ac20d040e40120c2c4f10dad0426008801900f1034606886c31125034607d80f9122d02ce22e840c803f02cc162801e80df01bc068856f1e3903461478289200101be82d82891e59007e0bc806f05aa02cc0bf82790a5614f432c80b3014a01bc16a817f02f209e419783310a7214cc2958019003e4c5430685a902120ed4064840c816701bc196832f05a6241448a8331125223a41a182550d6a0344299852b0a7a196c0c28341255a10442d4807701651046956818502f218cc20882b910fd10467d7905903b6439a0c2c30702f605e48569049030a081445886b885a7095435a80d100de0cbc19683310a6614ac29e86810cb60b4c2088903055e19b4875834123491046169852b0a7a095435a84110cb6034403784718a7a0cc419685330d0205ec33691a50e160d0431892ac85a7095435480d100de0cbc1988317124223fc48983030486070c15782d30ee6099407c88aa8823104412a86b501a201bc197832d066214e4299852b0a7a1834340865b08e223fc489822712e911c629c852b0d6a178423888e31222170447d447182f619b4385441184aa1ad4068806f065a0cc4299852b0a7a1a0432d90ab02f6401c00c8023051e048c795434384aa0344037832f065a0cc418b88af116a237c45b88b30486070c183886d055a1044183834284ab0344037832f065a0cc418b8255115e22d446f88b71166070c12182ff10da0ab420883438ede0d0a208c6ab0f0d095612a806f06620d760a888aa8167008c037832d0032048c197801f01920cc418b85330a7a1a04059885102b221fa059c17b06ba02cc208822502b221ca208ce351c860a3c709435d8d56213c423883f0cda4d4a12ac0d100de0cbc12a88e3065a0cbc482890304860c5c43c8113055a0d743bd918486bb0cb41978905055a090c17f8771068703e4132425584aa1aac037832d062e0d0c208931906b9104698c891e86870d0c0ab891a86871aac037832d062e0d0a1aec8fd1646249a1a1c3431646104212ac06f065a20cc12a891f122a4b9c6ac891b06ba247212ac06f065a0c5c295853d04aa11c4419929288e3249c32f8af684ab13dc0ab88f704aa2492208c8f702ba21ca1a1c92502ba21fa12ec5eb0f62081c1028e3a8307090c294414983864952068c0d111ce194447a40d18c2201bc3258af7065e0cb4198818304ba13c40a482ff0ca22434068892284bb2484328895e830725bc4668925121e060c48d425583860bfc41d42178c9e22d20c1c2ff09ee03460e1883a80df14ac29e806f0d5e1ab416e91a90cb6060c068834b0dfa183c308803107221ab429c817b02f2326465f8ce503b2076c5fe8d83270a150c1e683ed1aea347c2ba821681a301bc16e834b030646a4295853d00de1ab432d85390df6178412e825512e20344310861119c90976295853d0d5a196c3088d8284ab14ac29e86ad0cb605e42e087011932076c6724183a35214ac29e806f0d5a) (ReplayFast.packedGroup 6 0x1d5c274851708ea1cb4258895312a215dc35486630cb613d446144b189ce1d5c274851708ea104c314875912f212c447047598e5a15dc2e9866312e61aa446a84f50cb51d5e396852912ce252c20985d312c51cb632f88bb0cbe1d5c49b832b0e591d5e32f875722e224d23abc65f117618a4294865f1262129c4958479096313d425846c390461eca314c65f0c5224ba32dc35706a61b0a314c65b12c204242bb86630c52257435484a7127a14a44ab835706a6121446384f50d85196e2948957094e24f432d88c68e9f250c46d865b8656196a3a0c2b90d451cb62948931094e196c495470f906a3022343c6f915cd15be2cd869e8a8b1aac1ab835306aa13cc33587d68a5315bc29484750a8a1a1c0a8853311b51a1e29988a68a8b151427c84e90a2915be44a8151118d151629485450df218a4379847506ae0d54299856f12f21f2435587db09ee236a1d3c35106a60e9a2b7c4df0a8a14a423a835106ae10ec21c80fb0c962bdc453453986a20d5c29c45458cbe22ec0a888868a534a6c32f84a70a521c3c2b7892b125a24dc2098c1d0a8915be27c929b0a521c3c2b789530d0e144c4bc4687894e1a1c4a2470f8e1e145c38fc6fb0de625da387c65f12664aa449b45298a521c3c850931912e6129c28b86fb12b21c7c299470f89f2197c253892b12661c3c49a892f0e57123c299452989f24a6c395865f094e14a4495892d249a104c27485458a8a24d2289c4e90df2144a294d29b094e14a498c88c300121a1c46d45298d5613dc29488330e7a0cac27b84f9249a12d436a8a870cc617ac23691eb1d411cae26885130cbe1cac37c84e312591cae27284e312a118461ab83530c21196e242865a8e1f13a43874727891e002238fc48f12811c3e37a85128d8714a474246b98076017403c465f82aa197a34ec66f21ad0e9e2cd83a68a8b0d441aa85448d0f16fc1a8835508263102339c49b0a86145c29ec4e90dfd129e29e84a70cbf0594437465b86ae0d4c33588bf09e63c2a322c78b25d118a627284df12b9184629487d5089d14f6253853d11b6231c299849310dd180637d92f68a7b4c6445d84a7894e13a429e44ad870a4cfc69944a782a212b425381550c02145c37d86ef126e13dc3084601895a0554253929b09f6191435484a706ae0d5428884d10fb618a441083090c02223c4ac46118c2224ba322c4a70a2e13b427a8511096a12dc32284f71159191637985af126118a64a3861186121806354835706aa13743ed8e968b5f34cc36d9052895b12b4253924d0a2e12d4268895d02aa129c1ab8355126a1bcc4bc847b0d5613dc4b2878b20a620cc66a44ad895a18044b284f9094e0d5c1aa8aff02aa24d42d786f312f21aac27b8385249a1e347bf928e8c0312b40aa85af0bce1aa41ab83550a6624bc37986fb0a8625844ac84d109ce13dc3c68947105647ca299c35106ae193426e85328bcf24c44ab86f3096213dc4b345af894e145a2a2c5bf188112b627a835706a61514355866b089a1f5425685288a8b13d41ab835306aa15142d786a90f161f54226866309620554497857712c116be253897902aa24d42b7c6f30a2d1516268853d894e4932256c53d0959129e23a849b02a2129a258c4dd096114f68fb8835276514e632684dd087114ce21c87cd104e3f3a258c35106ae0d54354864d1f8212c2253c35706a60d5444c889509ea129c3ea844d08a2198c3358881115a2fbc2bb86eb110e229c35483eb09ba4afa253c4df094d14ae3258af6894f0d541ab85e7114e13a43e583510a5210e4355864b0ca222b4146887c88830c2c387443f887e129c220452986aa0d5c3c544c18666473a256c4a7094a19ac22644718c522034543440785620acc1578a5287f3018c41243f189d21b321add38b06b50eee01d83bb255d0fbe01e84ad02090fb617c93b48747135c7f492e686fb0ccc16191ce86cf0cb46028b8503560b9c331933104350d764038809235a208c6bf434789f64d9a0d6c55f0b62040a008c01103590d0600883f8821b004408642a9802211c212ec0110a89085e00884c083d700440f54129802204a204fc011013d0846008860080270044009418d80220fc20bfc011074505f6008837c818b0044062417b80220d9a0bcc011068d042600882a8820700440c640278022009a068c05125e9029e00885af0b16101c32240a59d3a102a011c9e102aa268a010c1471b79007e098813d1e39006619491b680230044052801f0a5100460be8179042e05fc00f8211061a074c0f991c7079a0fb400c82c502120e44295853d0cb60044011810302f203443088ea70eee3b3a00cc21702fe007c186817902fa07cc2dc802d0d8608448e383ed079a0fbc0e9869d0a7214cc295817b0032008c29e81bf0ea20d14196802117e609742d4868102460e442a183bd014e1ddc043425d8ade217c0ab8842842f14a40bd817d02f2007c18681f30d0e354400f830d0d0e340c1ae801f061a1a1c35c867306820b140de86390bd614ac29e865b003e0c340bc817d03e616e40e980210cbe42b412e8a87042d08460be81792682007a03ec1c3042100ae03e802a8e23135c8d8918e8e173f2c9d94703a17a438c1d090d4859b0adc17e8c1924ba0b347f547018326321a373c19908411b9636087a08dc709247f746e19732076c39546c989ae)) (q (ReplayFast.packedGroup 6 0x1e6a002c0050643059c3df400590d200140b6931702ce05b4190800487bb18ac00443218662174c4018157141e287c50e83210d520c2420b91f30b7e2084413882b0ee646a45068243055e193c131922723ea1e1c0a381c30e6e0f7424a8c5e9007174c19885050f7617ac0ab8a1f143a105c40192ed06ed00160b380050f7f055c50a4005800a21a23c8c5050dfa45ca39bc4d50f7e1e4439b4005800a059c43684f109aa055c50e8417101a2102437c30926e10016002886982ce49b22eac157141900160b3816d000a1bdc1a68bb705c206e4282837710da070c5db832d0dee13c40ab8a0f060a20ec07b8a0c83731bdc18785d503e606e431d486581ee2982002c00502ce2194282837710d221b60ab8a2090d3055c50f8a0f270e285a432c00502da14141bb8e3102ae218650f8a0d14aa285a002c167000a055c50b8a1f1442129e50784a71f9d00160b3816d02d6074c30785051c6217a40838157142e283450f8a210916193407f918f09e247ec774882710564ae43e687171db210fc0028fa490bf171c5e6485b861e4d3a42cc3290d562c8a42bc2e1176d125e0e1822720790dae378836a891b12542464255892e095471e82051c71214e9a386fc8f3b063c0bc8c390f3a19f2428ca350d962ada427c5bf0b8628da426c5bf0b862b32425c59b0c56081c312484995220d8c553406580ca11a2423cdf910a9210e048809313851e7e1948a0a892f420c81882031ce503f624b849501f908a63769360844b08940658228842f28ac10b46b98c421e7a154c2a91605176e18885da88830c44975407d844e01f218ec32d08810c6618e8318875f0ebc705458b875e1ae2199c1c713990b4e19982d28a9b0e5c98341d78d52075a104c6ab04110b3e17c82ce8a5f3344297858b0a9920fe2df935c907b39e481a82032111134e26a84d31525207e1118a34903b29348f98a4a9033166c1b183a8901b20e43df848b0a1116ae17c85aa90070c1c113881c8feb05e407143bf89e20efa119c66d14c508be5b285bf16cd08961128b7304662cb2112c22d044a2d2a114c235045208bc59947eda26245941cb91028bef07ec90685f70819085e6fc82168fd7161c23447e9807200dc4488d0e8f630c34583424b8cee092a297c3851df60e1427f8cd10f623f8c29747e38c3e45ca3f0ce5d040a38da3efc5a302051f6e2c0838285530cc415447d784b62eea3eac5010db611ca3e7c651163d1abe3578ca28f93155c91842eb85ce03cc17547bb8a023362032c06508d51ede0c786868f630e1439147ab8c2a456a371c11f0dc51e762af879c8b9f1ac42e7890a8f47148c3d147a7a53a1e7c8b1861922d91e7e30a861f22c91e767c1811c8cfb063c65b91d28b6b3ad4828812f1e4914be2da860c85cb160c297817e83970b8417681cb0cfa0b940244371a54a4902020c3710aca0102189c12906250c6618f831915d91e3633d82a6891b2c042468a1287fb0ff422c478b82863c123c1c981131603e44e74759a6f226123a7c2bb26dd09361268fee880f1d3c20387588f03048408f80268eef0acc5b4475985760adc52847578c9a2e1a3a7c40714c60ae45bd47419b3a2e0c3268b808bb70b9c64745cf8bb6173c081472d885611ca33ec2450cfa120a21ec64d08791cae2fe86488e3f344c82b470f8bd6198c451429789560a5a361c835033e4daa343c891245209f232fc18f23a604743608cb68cb7324c5e28aa88c532f2c3368ba28c23149c5fd45ff8bfe05a425845ff8962054c57a45e78fba39343f445458de246ba1a8c3510fd914e633185eb06f914ce29584b102a62862290c521024914ae0b184b08a531bcc573425790461aa412b927689db124c3268f851f9d137e2708cdc896326340a889a6895b3f44253d1e125cd113e379812a86a30d440b3815710dd0aa62ff82a88877024c988435186a2233c0a8889c87b30e141e18d2e874f1b5436b86630bd612b20a7c10f029d0d5e2eb877d0e1d0d56335874086a7017474e43518c5214a42538353127e123c1a985290e5a13b44b3810912ca18a426f853309620d441ab835515ce174c4a589630b7e0f643dd8ac30f9a246407f843a86a713b41d384f50a7215141a9811511590d4e31484df0e5a0d441ab8353089e18443ea86a90f9625e429584388a8b13d431484df0e5a04242bb86630cb61aa40a888a68a7311ec31443a7894e0e9c4604479893e145a1d3c62908f213b4258872d11c2042446d85390f9e174c3db83a711a913b6253800909da18a426f84790a8913b631484df0a52129c49f86ab0a661cb41a8835706aa123c395896509d22bdc32584390f921f6c27685148a671cb43148529094e1be42998757127d14ce25885330c52137c3ac45338e5a1bcc37c86290a52129c4b3894512f21c7c23c8fcf0d860e9a258c72d0c5214a425384b109ba14cc2f386f90e9e25922f3c4b109a239f2299c72d09621344394862909ba136c4bc868712a512c639686290a52129c25886f90de6179c4b3894512f211e429945e78e5a1be431485290cbe129c3bb893f12ca123c2f388ca8eef18a43acc47b0a8912c629484a70a2e11d4258893f0eb215144a247598a52129c258893f0a2e11d439681090aee250c33186a90cb613d446044b19cfa18a429484e909621d5e39589648963145c23a854509ce) (q (ReplayFast.packedGroup 6 0x493423a84e302aa0bec51085ed03960aac15882b7141e2834122818f04ee30e450b80f501161cd40a541cb845649ec8dc879514321c4c2a1933d0d4d012611586ad062a13a498783e70d82055417d8a21064617b415582b1056e283c5068245031e195413b8657245a01ac84e8bd703f2072c3f7804887cf055417d8a2106460aac15b8a0d0cfa063c13c8f7b00d6025c2104323845646e4238927a83c7055450540b382aa283a052c26707ce035405f80a50646078c5088a3f14520c1c35a884f09c21f7441087d3018602cc08085eb0c16009454140b38186493473e86ff08ea02cc231860b14f6198c20684f506f611ba0f1c0a50d6a213c19184e1107e20a43b081551412282c118809303c60b3c0e082b10d1a283a191c0d50d6a213c1918a29060e024c988876110521f72191c4e1107e20a43b082fd0d6a213c0aa829588762822052c3e704ce0a5405280d485f3136c32240d58a722872052c0bf0646035417c8a3f142213dc1958a290b8602fc27486ad09f6493406184e307da00b40718873274a020c98280a5081d0fb623a84fb0a8629ec53c866b117e10a43228835078247dc2a8840a85f313a419180d502aa282450580c305f20ac42a28a0e85f3170c11882f9063e14641f645458f221a3206ac0d507cf29dc1eec155142903561338323052a13a41f380d507b90f9e1f3881f14fd0f9e1158227145103562a2853909ee0f9c06a841319890f7650e8a1114120be42e180931c664c44279875f143220241ee45458a72170c1f3453982aa29fa28cd1b908e31e5c50c871507bb150c1ee43e782aa28a2191c32315060cde0aa8a2086470c8c987829486471bac14aca810437055450f40bf94360e2405f82950436340c55a8a9709c21ec453692ab1066208c3cd8a5b043f063c16291a917ae30349cb421b952e0e2405f8a33060e171c27086a9066e296c327821b184a2084413882d0e7646b43b9821f14da0c8c157824319021e3a10fc307065a0f9c58382c3156a0b5c16c8f81004a02c410385eb043e29221f3c6f125790cde1858e31269e2264536421b860e1aa43278c25104220b48d68779043629b419192ab048617d455a878f1552070c2a28a488437193c6128821235a0c1c2e384e107ce070c524821b156a009429c8c0884370cb437885fb04360cda1f3c5c709c2392a14ac389017e2acc37b8bb7069a0b840dc8ab31466286c1c480bf262e2ad427b8bb7065a29b437b834d05560c5c3038a490cda0a5407b8a5b10b2090c419877b0db208141484295871202fc51986f7069a0a541628a5a852b0e2405f9317156a2edc1968a6d0cda181c52481c3143613dc35586f7062e2a5c17f8859048620cc3c386d90eba17ac31b85b9151902fe28c838906ce2a5c2388751055648740e3832f15624b540618a1b156a4a54283832b0bd6067c5438833106a208c3be871323e62acc0088a6d0dda226c33682950d4a13fc148810f08ea09041f380bf0d2d11c61c48367143629243618ab509ee2ac42f68327061a2a2441a88370efa1c5443a8b0714da1bb423886250b72224c90a8a5a912719b41578897048647b2376c59b0dd921d65588a9708261bb603b8a8a8d872a5c558836707124d843768ab323e620ac38b88270ee62084184833114360c9c36191a914b63e9455046c387120d9c559808b11250d9e1b385198a32263a1b3ca33152e0c142718875156a22b41c4832f1562170c0618a1b0d862acc01285eb06ce087a361c875156a0e2450d832b09ee22b40618a33060a0cbc1879099055615e45838a5b14da090c41d866d03823024361821890eb22b41c4832f0c16030c43a48ad94662ac45248a970b860e24182809326221d743b091ad1052286c4568a89156922b655887dd262e2aca455c2c31fb9229e3358a46914b19ac55648a194722aec5308a55154d0e9e24d83a6913b2f44386863a8c8b1aac21486448b9b03fc2e6489b94da2aa44b592f091334a9c55a4897860220ea313c627141511be7db8a7887cf11ac237842b07ce35c2366c3150bb2156436640bf8682002c0e382e3068224ec05f4895a182375c1e990d891270c341a282ab0d5246a41618a5b14da193c1218263249e1e1a448c091012625f2443c8231fa22a4a442c7bb0bd618942cd807714e902ce3058463249a030c05948038cde1b2214dc0f901f62e1a01ec03d274d086e7df834d05b20a6c10d4791839a21ca260c5eb0981089611289b68e6f2b5c1188abc8aa30dec22644d5882e46c2246c117022a26721dfc2b913950d9e16c8c56864301dc0344005800a0c820b5c2c306cd00160b6815702ce05ac0ab8167000a0efc280848d143e182c2a8448d82ae059c00283bf0a8a287426a8a090b86105c35e80931056123439b44d5800a4b541dfc15702ce0efc0b5c16b12f50efe0b381571442200c3c8815702ce287418780052132059c0ab848b082e13541df88798586283a3c8c15702ce200c43c85e5143e287420b85bf0f2121e600285052649200e0028607000a059c0ab8a1f1442200c50486cb104246b42788fb110f2283a440cacb0b8e2caa43ec0c324791236246860b10f921fe965880d81c60f2c406487d8186334243dc0c300211516280854490f3030c964487790060cbc06185fd10eb4cec439c0e3101b00d40564803865e071c97f47bf9f0a) (ReplayFast.packedGroup 6 0x2a2414a40cd909e28dc50f8a4d060a024c27b8e328093006c00880bf263201241ac8241153a2ae455d8aa709c216fc32683091c5a209c41487cd0f7a01940048849091e086c0a3843e80cb13e4221839109360e142a1928f096a37e45158b6b20a6019432c91e3208215a48a44049a632012454c8ab9156e1bcc0958517277a11d41194049a63217940248a9d145a2a6c54986f304ee0aa42e0864d233a00242ac841080934c64024832f089e46a44504049a63213e402485770de61ca47e9834d0a2e12dc16b830b26461174083806b1fde0bec2054049909e2aec51c8a4f044e13845538a39149e19340e18e4a8037004405f80cd00364c640248287952a285454d8fa315250126120931900922aac50e8ab7065622fc270830910661c2c411864f043e2972120c75103c7030c0d9850680934c6427d81e3048201242df84e10d9e17ac4088003114e0c24012937109e62862120caad143e4ecc41988350f9647dc55284510d2229c47188a5e83c74c643678b6b09f601260f182411432012450542418d9e13dc14382bd1c62049c3418241023219c47ac8f6d0c363cb215ec4f709c20c249b88a3b0c9e1c2a143c86f148d09067d18a6883c722945568a1f154a3024279832b09c611ec2148645106a0f048fb85510811006e0668011017e4c6400d8a95145a285454d83072766221c419401b8022033405f931903c6080412780cd0196004419d801b155628c450c87dd104246b49558e3114d5006e1208a0902e6285c00d874508f619341928785057a3fd2120c32b2766006c419919f145d080605c832b04024944059420194622a7c52a8a5883c7179436788a5156e2ab451b884f060a13cc04980031c661a0c52680c30a89033600880bf019a0d6455c8a9d155e4c645108abb23e6208441387d30f9a2a9c228869114e638c453040cd817e004498c80cd15322a5454e8a2d15360cc42bb86f30fba13943318517104e2a4c23a87cd0402051c0cc40cda63213ec06681e3157228e4427809306121f7441487612622293c19780c301c621cc040808304320c8420541e38de6145c24f86f30a2e11d498c812b03c608ce1198aa3145e291442791f306124c9a119c5770cc61bcc19882018c9a17947e18fcf055620ac1a4871706163e942f484372339078e2f293bd109e45cc1e983b92245033698c8ab7155a2aec51b8a1f109e024c18283e30aee1bcc09584f50bd6198c5268aa5064e089c988875d0ec61f4c066814d23910666214843c8023004413340a59be6387c8844011814a29dc00880bf03c608045418ff715020c2453c8fd110521ef441387cd104246b41208a290c9a138c50884f706562a1c60483a70bd608cc53a8ffd06c6123c21c843f095e03d40a380ff0dc6163c52987f502f216e405e811d0332009a120c5c7012629e418484e30c9a1b2c41388290f9a1ef410d8a750a8612dc6998a110bd6009210dc363091e3a042c741e3814a02fc0f180108037006c45f41e394f63fdc5088a8104022a0c7d18a78814b029413340b389c21b2c3cd8a24814b0f7405f8011014a080419b831f25ba086c27082410c9a0fac4108827235a1f3445f81e3050e126c23a800906c610e421f84ab01ea3ec436b80b30bd61b8c7fe82fc850f080419b92dd04360c7c12083eb104246b445f81e3104e1c4c3e6864d050e0cf403580770012123c1b186a3087e19b407a80b30dc60bf63fa82fb817a0be60388026850f01dc004848f06c6423c83080410bd10806377888d04024aa2120c155142d08062fc866102024a3c31c80c12455029600880a5017d078e0aa8a188173218450440a589f602940f180c310fd02967fb821b02aa28242e386cb0126327c4144011817e00440524049861213cc9b8401184ce0354008804914ee284427085bf0612080454184f7004a20c49b885eb105628fc38b80c301c6482405c840d043a3a84045809d012e0b7c02e85950766052c013939f01ea03ca100c049002229dc2df883110521c54413871310421cec27e830914221aa496a8a3f064e0be400484130b36072c315884b0bd608043c3824105f629ec4428a7914c61934247869f050e1a9a17dd36d090a298c19a86e90cc61a9434f82ab0c96193c6398a5285f329dc2df8831104e1f3441087d309c21ad453c864d04ee29ec34891cd08a2294c07a8a63062201ac16084410f3909de2a1849b096a12dc2d78516809300441ee80490d6a1bfc17e888f10521c544138713104246b42df851708ea05545108a17063e22fc3268a190ce600242cd862b067a1a9a024c2fd111e20a438a85bf25aa078c115862b198900460248a77150228448b88a8309ee0cac27184e9249a11d413b8a3f018600441f682330012302420988350f6a206453c427789d2493423a8a1122e22a0c27b832b09c60c544418a89106620d43e5871304ee16e42de85bb07e2192c17c80090b3615bc35386690cca19b41a8877f057a173453c42f988ea2a0c3398a7914f610a41e782f884ef2a0c5088a89106e1c542f68cc50397104c2cd86248093086c1ee91710092078c18a84e90186493400880e308ea0c64059808b0562138c0aa82fb144219b40e585b907e2192c3518813103646b43cc86d30c2a0cfa0e5c0770012104c2cd86a5102620548d687b907bd012602485b9062a13a41f8864b0636)))) (q (q (ReplayFast.packedGroup 6 0x6e642b81b8841302cc008816b814217748cd40b382d602cc1c486f701ed08063c5809e82d70ddc10480b307120d3c18786f710b64ccc9b983250d56004417f82ad04863efc336926f03861e1c100876f02d508260598389069e004408080b306860e22100c2430b32175a059d37501660e042bc8377070202cc8d48317058a299416593330402286c5248a6d09ee2a2411381c30bda0c143368019106e1d940e5c20f0412072a100c101056619b493782270bda072e38f905a8203054457540b386ee0e04080830f21320aac197931726e64ccc17f8b0701661aac15580c300ee00240d9859b093208640e0815115d6090c192866d0e12205435240b3943629b4121866d181220cc3b880b315410406080837683070ab410041018702072c98b9373059613ac35683c300d6060c27f878b05f604020c1d3330306049c4b586831a9a3cb4113926e83070bfc50d8a4914da13dc0c141cb87020d9c98b81cb16762d8c1658b430cda0d5c56441cb8702084c187909905564c5c1b382cb215e0af40e585eb018606cc10e41cb8b8633140e5859b0932201c40591ad0e262a1c352866d15d50b2e1c0830f160d0afe0a88ade857b05445884213857a0e0415f8ac915be2b54594830f160e084a15fc15106cd0af645e838085530c145774233844e222a109caeb10b2480a100c2b916f907ae165871a8393122432d4129878604a20b5c0b3163504a63c5810189fe388432e8217071a040208cc50109d61ab41e193210cba1e2c25c838d013e0fdc4e481eb025210ac17486ae81e7140c06180f28203027c89e40f38c164c8205fc66b1f8e345a05cc0c1004d02ce18092d6814b0adc5e740658392174200dc6cd10a9004605f8011003608cc05c80650df602cc2e98ff7214239f442e8049019a11d424d800906c61934079841522f6029488485e900822242079c64d097625ec7e78821104e46b43e68a8718124aac21f85eb0cc6260c3c18101063a084c15f4065846602e403282a9016605ac07982bd019a16fc08c921d05f905ae154897b09ee02cc079806501720af406685bf02d6080215ec4f9029d03ce15480650df203342df82bd05fa15e407942fd82a6189a15ec0cd09b601942df864d0d6e20848d6897b09ee2a1c60492ab040217ac331837d13050aa6032804902121bcc06685bf26c2046214ac2af24750a1e279866b239247e47e840b98172428423a8287052a14cc7ee82ab016619ac9c042958ba60122144c32b0f3d0a1e05c8ff7019902e605c82339312054c50a421b8c9e0c0c385420190de25fa079c4db02a62834048865306da47947d240b980ca4c6429980f3017105ae90e81198bca02ac4488e0481734c6405c8e7d09a214cc02480b3019a15dc32685bf0cc61adc41387130f1248fa05cc53300ca02e4079c4f30166136c33580cd0b7e193435b8821235a1f4c9d98d1717ee47245058a0f021e05aa066c99302a6287a05cc6f3009102ce50b81531315019694b8990809326540a98a208037004405f801b00ca012437d84f91ca2145c24d834d055611d400480b3142a2a6c54984f70c9a31bc4558a66816702cc37d851709f2145430082e105be0c3425b834d0dba03dc083806b02f23fbc22f8c3081671bec27c85170936227472880f301ee02e40598821235a4aac45580cc81e72a941b180f7154a17a40838a5f0ca203fc76740498df613e4728834d0556012454e8a1515362a4c1ac828906d64d3c35483090c9a28b45218a6706160c9c0e18a57048603fc78340498df613e4728834d0556174c5538abb00920c3430082e1065a29cc3ba8864819b29c45138a6914aa2942032c065017e004400d931901e6033414340f38df6145c24f806d1cfa12d41a6830d0c020b7c170832d0dba049c0bc80f301ee041a066c6fb01ee080452f8aad146e033455240658022006c03280be819b1a443e88fa680cb174c54e86fb1cfa174c55384b526322aec5108aaf069a145c24f864d00da0124186860105be0b8419686dd024e1a0c5398179023219bc079931d1ee1012607b88a08037004405f801b00920194066414f89d21be428a40cd943a2a8c54c9319156e193406682411f9e2084413873b235a1f340a792ab001229bc24783631c6210fc07f8a5c819b2adc551864d143a0cac27b8a9909b628d442885c71042209c41491ad0f9a1ef41d38009277a086a032c049002202fc0328a1526322a6c27b8a93019a28b41208a43266a3f3a066d31915362a4c32684dd0b820c1c9d48025104217ac2f691ad14863024955866306fa299a032c0490036004405f9319019a0c3412080650b7e287c5268aa5151220d441c87b50e7e053c00484130b360d8c24783a8829f1b3c27c849b070a150c29784b50162053c235406584660194505881d104246b49558b071479019627086cf065217b414a8a17061219341ae80650396002214ac5ed06120092119c6cf09f2287c5268aa5151217b441b871503962a3c24d838500ca150c0918651096a28ac52f84691c62478a091c385251e150a066c049002202fc98c801b09f2179442780cd065e030c0718873274a007404080830432102c1c28009082615e40d58e710172048c0a68f56819b213c06684e10612223c4108827105246b43e687610f7a08cc5058a23148a13dc19580930c9a0e9c10d80088467) (ReplayFast.packedGroup 6 0xc340e391d3056a064c063810a82ef3b1c0b7cedd072e3b52085ccc5021605dc2f581ab036e0844339816f0a65031e15a819106660e4406180c700f10ad614286490e56095c18681c723a60ccc08e87ad0abe030c30586ff24fe0ab64e881070f063be214bc1070dc6127a0c2c9af02d22bf20b7c005002205bc0c289cb02b6266a0c2c18502b60ad44d789a3135a1224327866b09bd06164cf89eb13d206144f0416f800a00440b7815924ce2bec56c8af115fa4c6c8f086be852301fc070930a8513059411442858666030c03f930a84af071c9a491da8467126c73f42318aae1eb2114ca8102a22bea081c6b10d66040a10dc2d51c55084e02e838e84130fcc0ed81dd1b5d07fe1ff845883ab0adc11886050b820b340a382ce838b4b54569418589c2086a0c1c18315ba193457141838c9e1f3a0b6c5c315e101860fd80612419059e23d92590331055e14286ba823300145c6410d96be17042df8b54816b19ac10440998b8216fc5a2401983fe001600c80b52712001404c8213021902d60ab8167003205b412b8a0d03aa288419780b50a0a2dbc1d188788033060c08c8167045200649c48005016a1ad40ab84d90a0a043414483030c9e20848d681850bd60f6408385e90916285c25180ff1dd1060e08c8167045202d40ab82ad141504660b381d510d902d69c48005023214141c4834f0169046608c938902ae059c0ea8505071202d4510832f04ae0c3c278834504660aac1808b0703060c9412192e70cda20ec41a81c10efa0714148411982ce08a49c4815703aa14141c480b51416288408c830f108220cc14b886310b22c1c9d6431d86aa204c40a91ad0ee24bbc36a43038f36287a152c3c3253d03260a280c883ab07540b6429782d600120eac1d5271203cc002423382ce17520ead31702ce02d400c8233061a0cc415282292712001405083450556410c32788270e26041c2f48157142e122c0ea80ff0d4e188c14b42a58ba60462119c2572712175443180b50c9e33142e981190d7a20a438a88270e261704119830302190a3e2c482a684c34e74781421381860a3a0c1c157275902d605a818282bb0d8c004409982ce026205ac15d0169026604c816d04261752114c157066d0266002844302da08a41a786f10132060a114c16d09b208a4130886d065e13bc2409043054a086c33586c91042283c15591ad21320c743684261845221b4144925a845305b4002834f0307055c50f4099849e14142f48c93093a193c8c4400582ae05b40b38323000a285450c8a17013213bc0c18a1d082e08a42848a1f0fca1f9c98b91ad0e6628845fb8beb141e282c718887b141a3e9c504418382ce001450c816d10ee285c19b8261143e4c5c5db86f7065a060a19bc019141908a626c82288173019405c411982ae04620ccc4dd03310cae26e92ba859b193c16642f789e646ca052c2f7014903f607e8bb28647134c008409781823bfa032c09700c90c8618887b6863f0d6c003431d8bd60b64997423389de08ca181c49506050a5e14b871086330c646e281dd1b6d0c667f38ce721190c0e2cd841b0d3e1c3c312426181fe098217ec7b90f960f6a17dc5c117850ba68b190ff07ae37aa165c2230e6d0afe42189fa857b43440ed904e846711fc11942ad9d46410a152c481055e200a130c4770549095e109816c84a31934385422f81624db2109c5790031074626681d0839b08bc5ad40bb8e5a196204cca1708ee2862044c1cd01760f1c04c8088832b0654683418388861a0c6c88505093a324c8c54019803221a40ab8167030609445108a1f065222fc184883310463f4450b418382ae059c128816d0886141451084810cd6060c37b8e31093a084a0c1ca1d02da0c2c583818284a7164c9a2418389de288419488bf106a47dc50b91b3021e19ac2408429089a110c282849d0f5e05b4341918b0306282411385e284a305b419891a902d9006600c810d82ae0942073c0bd002500660ab816d10d20064002834f016a0c2c9a793af1c62059c2538a16816b059c50f4019a71200647188167143e283c1848a17095a4d1c5104019800a1414275810d0232006443180b505c2039a08cc167143900660e193af09e2001411385ed003202c408c425182ce2862115d37d0d8904a605e840a823313fc35684eb023204a2111c2510456088c565425195f2089c560423389ae1af420d91b0845313548f942138d06462a105c091011e2ce2104c66f13b907961598d5e81cf039c2ee82132775074626581d083c703ec50041e1977a19bc5cd41b985fe0c9c0dc41d789ca1aa417f809303ae1b2c410882b0f0e1c5c56d41d78b8e024c0f286ca8043008475741b98386170435481b904a2075c11941b98d522c141298fe103c1040612b879280c30184206406780ce0492039c07300da009a059c0b302d604041c480f7071204040598183862a063c162865f0d0e02740c182470209060e162922d05c246a2080c389020202cc18a832f03c60d12080c3890596082c9b986f701661b1c1048d030c7e041c0c1820901664ccc07c81010cda06e4760420b84120afc11482cb0166082418a82ad030649bc5d280f906021aac08082bd02a2090c10584e3164a1cc43b78d590296490c13042ad841242bc114c0b304520e22137c5870819084e1378b6e841f451488d843522d1)) (q (ReplayFast.packedGroup 6 0x104c25f8010813b0f54664401b81c2006a017c1ff093d006e017816b002205e40028315013a4c6403292dd00d601dc013800902ee12fc25c8c87038e273420981b7080e006a0bbc077000a1404926931902ee0a5c203417780ee002400292dd02d6004498c84bf0972104c280924d08ea0c548ff86eb07e2192c00d82c70dc60594269401b8a020c548ff90d109e2187c30a90cf0036434a017c16b00220014280924d02f20c5404e91ff07e20dbc98c92dd03a61ab4127826b0caa195c13f854302fe0b94004806b031e0c841a08bd703660ff42418871089a05dc2b6802f030e1d1c8dd84bf0972104c20c8c59205e187c8164179800a140412f8005062a02741f8826d01c205e4002831507e21ab402d81b1020e2f5c32a865703f205fa0bcc00525ba14040028543020e09c432b827505ca06fa04ec36f000a4c64032816b25ba1404065831503a61ab42dc85d903da07a4016817906f21bac3608291249a09fc2a181072482041400b800904de093c123809d04f20b040d9833903fa08741fe839310e21134266855303121d1c3908f7684ff0014280825fa49a01dc24f4179800a140473e81ed00ca0c54360817904fe01ac210417986de05e407084410d8200142dc802d03da176498c92dd0a021ab403b800904de493424f829709b20b1c20383fd0e0605dc12f887082f301ac0bc426f90aa09bc2d44441800a05ac98c844109d300440a88ad889b305fc206880504990de6987800485cb0b94362436f82d60dbc2ec837886df0c54002816b06de0fc21f3c0050f5d084628084e90f5d069e10883e70f8600040d340b5816a12c21cbc89f072e36cc0ed8de6872f07640ee8fcc872713642c78393072e459a2c7d1050736446207ec0fd094617a408383df0a8a3ba22b8c74f0eb115be6f28deb072e376a226c44d1caa398c1cb8e6e8ad312ec6e783d11ba107ae24981ea89e71704080431d8572122433584f30639079619281e482af19340ab45618c0a193c40b44a595ce00420f2c2b30cda07945858815094a35b22a8d3190009082e10588e4811f02440478b548a6314c4747453da09e413421a904a82ef14f40bb454586360d0c07f836c863703e418d453d8a7a3b5c1c98eca8a7b0e6c29e44cd899a15122a5ce891d1e3a4c74683dd1c1115167aa8f3d072e3d2a29ec3a11d8914e61eb83d51d8d14be4f793aa83d70acc32681eb0d4514263119190878f124c4f14357878e0e9a1a8c509016502761a0809c869f0c041a883570a5e00441a7928686af0d5c297c351059d0d5e1a8800523250d460a8819102a2058c002835086030c040a88356889b113472c83931ccd11361d0839b1ca505be0b7851c8113022417cc06b05f10d2e001844d0c2a184c84342d9865e0d2c16c834d018615c2266c4cd07420e6c79d451980060544176451182a2060a25ec4bd1f29142632786511791141e161832f068a0b643464505a126184c84a450189d20012104c2091f6513fe07884f789ce0f0c63042bf83a6023c15f44f58af64b3a00fc5b5003e3a2409b8eae89e3413c09c8eb289df03e405944eb88321fb430c902d1c3a44b226fc59f0fbd13668a19133074243e2156c5e90559135e3c189d11df10bee0de81b5201d05be17d816f1d8e04bc79e416f872e0e840b7812f1e950c6e07d811882030c6c0e181010b5513560b28af28973054425c438d89d21b321c3c38d070e127a269c15115ea2bf405f8ace899b3d547a683931e81132e0048413097f05940a88af8897742e486883d31ba510c622c84308973059457844ad82a20042255d0d71baa0f4c85f44a7896e47c224ad17b232a23bc893448f896e4b0a245c4e7097e4b6a17bc49305ed12060b1801088ff00440a88b1288ef26ac0a88990851b13a4146447182f21f22237c3a7044e0f3a228d0a326c6426a227c5170a7a1442226d0a70c4245da17bc2b305ed11060b28010887b193426e8cdc85ef19b4192864d03ca07ae4d981eb1025045608a93b30fb20bda21dc4f90df63f6a214c10d16c10f1e0a883c688470f0c27d8f91042e103a20fcda31ba604f46fb435589120d5220dc49303c9105e2918f888747139c97d438187022ccc2e38b76870317042df8b3085f73d54867812f1db907360e683810b860bea1c0c85f17810bb64268ac50b822c52166c881162507ce1b98a4107020b342e183a28017050c1d680c50016033e01480cf05da0b6c01685b903e623b2208cf850d6d0ffe23d836c87d7001438343c58ab6158431d409d86220bcc1e286e7013a0faa1f9c6b90f4e186c311918c87db00c43c542eb885a3fbc17582d703e50fae16b8d2a869306440aa834881672b840a88a5c800b00140594011800a00421f3c0050a950f8e002896a87bf00145e343dd800a1e921edc00517410f660028a1a879f001451943c7800a2b521d3c00514910e8e0028a02870b00145df4381800a27d21bec00517710dde0028b1a86db00145504173800a05ca1b5c00516210d9e0028aea86bb001456f4357800a2c921a8c00513510d260028bae8687001452d433f800a2e4219bc00517250cce0028b9486470014554430f800a29b2181c00515690c060028ab0859f001455942cd800a26f215ac00515910a160028b5c84af00142114211800a107a0c8c005164d042e0028b28818f0a14324872b04ae) (q (ReplayFast.packedGroup 6 0x2adc8ea882b0e2e139418484e70296022c12e41558c421422044c4fb09ce197421183ab25f50126510804902aa2a0a024c04901122882024ca4f00920c0c27d80110aa23f6c55d86fb09ca08d455c41c38386089c2f3423580220c0c27d92db09ce2a9c326825d0116028411a425da41e27246aa408980220f0c18184fb09ce054c4ca92db00ee02241f6849e84a318249098346846b125c51c421f85aa4caa106c7270731046e9d0811a82eb46f4400416189f6197496c8cbc814f0d4411a8740813719bc3358ba68097160402a81750a9e062c2d687472376012c3339358810f16b4173857b041a0eda03ad29b0021000612882650936001c10f8f9507720ecc0438f8d1f1e151c2b9807507221fcc3f891fd24e2000203ac25104ca126c043805707663e3c1dc8f8d0136001c10f8f950cf231dc17d861d1f3e3e5c285850d00ee01d40d985331eea05846d6807f004e029c7ce844b1dfa03c491940a78fde100429380a682c3153474f409b843e3e5412883b91f1a151c1d98f8f04ca126c7c58007037e1a4c34c8f9f1f3a3e6c04d8e3f1dfa05847cc400186fe3a7c6d6800100a601549298efd1eea0f3412e81b300223a6409c8f8a84cb094403b87ae84a3087c7ca800711de0ce47c68f8f256e06bc7cd868b1f39087e10f8f8f077a001c21a83bb1f19087e10f8f6918ee19e422984f7002216dc77e81bd0ff1087e1d884a2840f117437441d782aa2b120ead19f1065072e07d8166838b07140e5820704063c5a0e5ce11040a385a0e2cf111e5208347094131a3de44f2095c4dd04a1042633a939d0a41040603e89a502c6285a052c5a1058232da03ec07d15ba04ac574824302022c8419280bf163a042458f80a5158e170417f818315a20abc33687730efa1c4c14982651abe04c450b412b817e2c740808b2102122c7c0528ac70b820efc579807d0a0e2b4c2f682270586060c2f490a5069a159c84f4109877e15445794101814a2b1c03e8add017e2c741bb812b15a6089c08486eb0de62c7c57985c1056e0402084c37709fa0294563807d017e2c747ed8b0d0b8607145798109030617a42f2919c838b02fc58e80a5158e04ac569822700fa2b741bb82b709e645c458f412b814a2b1c03e8add017e2c741bb812b0dd61bcc58f81d515e5029605f801b06ee072c1ac8af3163e01f456e8b1d23aa20b43cc80a50389072e590801b077e2bcc1208ad3061a2c7c272807d15ba2c1c14a8ae880fb02fc58e81d7163e0efc579830b23520b145838579062e0cc45748ad3164219b46ac8833106e208c3b2807d158e139410f407d8bda0c1c0e18227039601f20ebc37707e61be407b40bf86ee0efc57986fb01ee02fc563841316420ddc1df8af30c020cb4574824115a64b7458f84e5052a2b7205fc377017e3f741f940bf817e075c1df80f715e5075e0eb8376817f0ddc05f81d78df60fca05fc3f305560ddc16c8ad30a2e11d456e8413017e154458f40bf83862c8419483770c9e02fc58c843b03ae2c32209c3bf0ba62bca1f9c4d5142d0efe0b28a16875344bc18a910082cf059c7e843638f8a0d8c191428da2e21eba0fcc64b0ca219344e5828d045100260ae800903f21eca1d2d0ff17b644021d0d33d08ed09e61cc827913490e660a9839884df008c0b4826e873f054c0aa937a82bf1d040c1815f13a10e7619c871d220904a627d81288737446415f917e873305a45794391872216721bfc39106fd00261d48008872b10540044393893200221bcc41d00110d961b2800886df121c0044363890a00221a0c39d00110ce61cd800886430e640044315872a002217ec3a50011066623d8198830f210c0c341a78736069a0abc4dd02ad0bee90284bc83e716e40f942ed8c62211a174c3a1101d02a607080a885cf013427a42318c5a08c2172ce5100090b8692b8004851b0a341f342cd84224e620dcc22703710b2e09681391e650b1e33a8dc6857f0e7c00442a183720c020a4c3090d5205243ee422384460b2c56742978922002213fc0b310ce2d2a13cc15513c509d60aa89ea84df054c578426d8be62a1a135cc51088e1114796423b83b6153c101823b0ed21d9c3fd91bb0a3d091e7908c51089241e20fcc4db05f9066641781990c9a137416487cd245d07de17682cc83cf0fcc3d385050f4e185c30e909c830f0afc5ad41778b0e05be0ff838e82d70aec1df40eba4fe0594068c151133d02e609c81331d25006e038801b01c61ab4280800525ba0dbc0bb930f0d8245c4068801b249a02e4061931902d60c5400884b900ee12fc81c8009093e104c37181ff067203ac9c182c7080e3aec0a38dd081d700240f381b7037603bc0b740d1800a4c3c0bb86c10036140405c903906de13ec98c806502d64b7418a86ad002603b407584cf0806004420084bf097201dc004841301a206dc0dd851d02661332068c1f105c200242098007030e06f40da8bff196e0a84203853d1ba2435417d8f3309561f1c8de80d0830f00241c984cd0ade106409987c70a3a1d1c0d991bb09d505de002930f00360dbc98c816b25ba0c541f8811d03ee0b9c0bb8275020d05de0bb8179897200420bbc11d036e01dc0dd8009043602e40bb84bb187206c420380110dc60a8c25f8e3f08261e9a0bbc17705d205e40a3853882f3376c6e18dd106c6187c19e8baa82ef) (ReplayFast.packedGroup 6 0x1694011847f010a02a4180839508ee038422a40a98ab6155c0c14085836a00142d185a5004611fc1ca84770aba01c42ac85570ab60144042854101ce03840e380a9069a448c8368fc505720cf40ed827e81530c0428680a881cf156c2ab80e3013a04e4099855b0aae075c1ea8da701ce36820ebcecd01ce3d0a054c47701c2071c05490f51cb6419480e858100aa38ba0e3d0b120964034723858100aa065e1018d3d02b64ca2054c0a920063de419e81db04b609fc0bccd3f016502a623b80e1027204cc0548f1f05023ac2054c33d015208f43b487670e9246ec61493c31f6902a618081fd0406388c3f081db04b60bb4394827e810b0e5488f906921f20f540de81b51bc242f480f80e1067a160402a8fdf1cbd014600285a30b4a008c23f839508ee0c04018855d0ab6155c2ac807100d606f40da80d5011a0e4c0428f6900a242d4081868f08ce444a028c5b708ba02a485c904b218240347d08f310a1a076c02883fd0e4a42ea054c1330d1e3d1a042d0bd027e04cc88885b71e89008e2ad85a3000a02a418040058b4a15742ad85570ab2001435a8023010a0fd49dd808b02f213940cb883110561c5c42280f501fa09f41628388832f170431082850e4e1934251908e82f3155c2ad83a3010b02142d28178821b075c5a24085800a16941da80310aba156c2ab85590b46065c0e381e5010a1884309810d0e4e1934856908f19c641a4852850d086a0ff483b4085837a34fc008810705363bcc042875683cb15742ab8bd7037a477a0e3c4ad06d5065e2d283b5032e12b45874197800a0c242d283b5032e00440e5837c832f008c00285570b4a148c29381970cfe065c35a83b5002211e40e3834b0a32090417641c78cd6054458b41978de611e2011c0050b4a0ed41bc8597032e008c3d789f30e4e19347e78821104e46b438986a70d3e0aac331857713f619b44eb89a315122a1c26089c680470ed41bc8022832f1ebc2ad80a98aae0e8a002c5a5076a0de42ad85570ab2065c00287af15ee0e8c4fc40058b4a0ed40e380a9000a0e12054c1c70022065c2ac8af7038e16941da81511629020627d85a30a4a148c03881bd036a02a4056834d0102020c379840f0c1a1a2410c41c7832e16942ae855b0aae15641d181c3800a03f41628d3e832f065c3d780050691065e2d285570ab60e8c0bcc3b502f1060e1c9886a826305940a8813082fb057487f417782ba0e920b6c1511581059e2f4916f030639c40a6812882af05347994131958205b457c409b813618a204ec4bb013a15a2095c6df05e504a68ac912f273e3d5a084c70d1d91034693f80d08193032471884e70022084407f850d1c4a04a425c8109002212e425b910921f60ce488e8d2f0e4608c4070912307aa378a094c0c909ce03fc2868e310422134422e845f05820a9c21282d5002206c40da829f272e03d4325812901c6022c067c0cf051104a620286390f42079c25f40ff8192139c0088e31097203fc08f81210a2e084425984b5072604a4234812b051212e425f86ff0b7e0ed43dd9159080a1fd42f2412b896612d407f80c909ce004471884b9072604a4234821105120b0408f81210a2e04ac75080bd00e21e02095c4050c5e1fd46cd812b0b8e05440b28ac082573b9c09c90dc8253032428b8e3109ce12dc259867b053a073c2279377252221f40948bdf0f0200d443540ff819238c427384b3096a11ac236867b0cee113c07f8405258e0b04008812589720e4c081810982ba01f60a8807c82073cfc09990b481ff12cc25b8e31089e4b2c28b84e7002208442688ea101c62f7c318817d1c4a022c14482c1032e15ac32580cd019f211439c882d08c9033609c813b025a3cd2064ce31071102be86790b30e3a430a044ce41020101fe24981e480db17a42a281071dd10086010806d06461ebc008830d000a028416783d9061201fc39e88231fa20db203fc0e301624db4583830e80db00841e78089074e01fc00282cf07b20c8c05780490ba603543ee81c31042209c045873b0f9a03240368342819338c4071822f061d02be010807f000a0b3c1e7830507b20c8c095836c8113008403f83d9000a0b3c008832f0a0e03cc1878303243e46a41a1407f8f5e0086008802115cd019e03181768043004427386f30092097c010405f81c20972010c6fb00421be43678533019a017c1848a1702ae059c07f8a0f01ea283428d853704a609ea02fc6f9019a14cc0a983090256262a010c0d500be01fc0028067024e0f6471882c7059e0f3c2838343074e11bc0e182a101160b0c010407f80be26e2036c69106d9019e1868b07024d017e00884e709f649340a7805f00ce049c2838109187e48444e48611082e37f41af81032642002c1f2406780be0044273872909f6053c03684e7021230fc0988423068e4d7c033405f8022033c2738729249a01b403f849f09ce4934044805f0192049203fc06d0022033c2738729249a00c404480af05de0c340f8807f06d1033e008832f038e033c12885ce819f01b40088059019e049627b80f1024901b6008806d006248dc0a184fe80db049c00884e7249a0974036809f028603c427b82dd160d03560088301044e012429480d4844f0c0427d8aa301aa0c0411380b31c6229bc0a78ab71f9e20848d692ab1439089e55180ff00220c0496d80d5029e))))) (q (q (q (ReplayFast.packedGroup 6 0x75c2db8f2280674344880902f035204e409987471dbe3d5c09492710c82110c0c14023874600440da806b0196001c011815f03b61d1c3a591bb24e21c843b58099006616dc033808524560ff40fe8255016e08dc15d81568133004404c900f0c8e060c14181170886049c7994099867a0ae402ac22904fe16fc04c886716fd00ce00381db0022430c899833d04b608a413f85bf0971003e02a803306f6148c2d285590aae156c00281bd02ce02942ae8007001e020437985a30a8206d40af8747237649c43ff81d7014e039c22186db0cf6060c0ca857082bf06a40e381db20bd029e0da803306f6059c04086f30ab2155c01181bd000a15742ad85a30b4a075c07386db195e103414180570c8e4b94819827d014d039e019837b0aae156c0b383a301021bcc2d18463044a1f2401a829102c1015601985230b4a15642ab855b000a06f40b380a50aba001c00785272166413c0da8d69201e1d1c2c08055237649c41c1935908860a0c342869c806716942ab855b000a06f40b380a5074600cc86185b700220b2c75d805d25c900ce29185a50ab2155c2ad8005037a00c40b380a50a1a1574003800f0746020437980230b4600cc0739133073e062c0af81f7272605aa0c5d13304fa057a073c50300ce0fe420282e3040d00ce2ab855b000a059c05283a301ce398c2db80331c29039e0b380a5010216942ac8005037a157437980e682d7176c0cd40e7836a0884073906f20460cf4069915081cf16dc7b4805d0f1a4b9413e8406801f0e8c23a90d122de003c094803382660042007d101006617bc3a39271237606d481780e70b66191c2218f570506003a052c08102ce15642ab81bd000a156c2d185a5014a0e8c011801102f245bc0b590d082f305440fb416ba202456418a8137225e1a3c7ab81cf000502962a085a50b4615642ab855b0aba00140de808102ce02941d186f3004617840bc89d121aa05ac0084179837a17840bc85410b4a168c2ac85570ab61574002808102ce02941d186f300d60044083818b072643320c5c011080e05ac371847082f3059c2ab855b074605e414887c882f33da422a40a587461bcc0118179031643f48ae90cd1a8a067423f835102ba0c440528bab05622e720cec00703a630543a692170e961ff4866915d04b600cc8ac8d45033a068c347864d22be172c36d85ad22b506762df815d175a2e3c1588311014a2e7a0c5c6f3041905e61d186f3019602ac0bc831f021905e6435809104a202720b3c7af0b460fac2ae85590b4a070a073c1830d1e039c8974081843e155c00280810a4616940bc81bd21a2156c880855d000e15648b780330bde1d1c93891bb15ee168c10c869b036a40bc0b385b30306191c7ab84431ef9059e8ac850d033a00c4897806702cd05e604081bd000a15742ad85570ab2168c38286ff059a001c868916f0746096c840833d09d102062ad85570b4616940bc84a30746020437f838d02620042059d105047a37c2040c1cd05b6155c2ad85a50b4615640bc800509460e8c286855d000e00c40de8af7061a0c2c1178081044e0c7c0c58747237602cc0f980911b3206d45ac80670c9e4a140eb40b38102168c2ab855d037a05e42d280050946156c2ac83a315ee0734185822f05b6143400380b30062038c10a81b500ce0bb40f2861504b102062ab81790b4a128c2ad83a3039a0c3404041cd8aae15740de81790b4a168c251855907e21bfc7ec85a30aae15642d2800502f2128c1f886ff0ab60e8c0de855d039a089c040c081015507362ab85590b4a168c002817909460fc42ad83a3039a1bfc2ae8007016606f4292852303be08641a2822f065e1a2412c85ed07022cd212cd17504b6434a113c6ff000e37c46e8825b1a7e08ba0bcc5a30ab2155c2ad855d000a06f40bc821f04b21bfc1d180071a7e089c1174259a61a087a129c7ab20f9094634d8df0843f168c10f41798b4605e410fc3e70df905e605981bd000a15742ad85570ab2168c2d280070746435485990cd062a10cc0da90c3209e0af430a90d305da101410f817907e210a211ec3d7046b077c086422f8dfe222421b40b3837a15742ab85590b4608bc05985a3060216940de80050aba156c2ab8559000e0e8c86a90b308fe1f5c1b2809d036a14fc827900f1c92034c10186e0845f168c0de855d0aae156405985590aba00141278007044f096c12c81071dc102ce0598219859a4e5c8d486fe83fb392473a868f1ced07962ae8005000e06f42ad85570ab207943a987490352417a0f2c1bd000a156c2d281d7a09e417c802906f062a01542d9864720fa45e47918283210e11846574195819640cc811903104b617c430a8e39016606549e441c7835206249e090b2835300cc60a82bd0bde42140ed916e830701543ed4179843e1c02053c0a713a102a62df8288810b01ac41240518726193c3df40238dd605c2002c55d0ab6155c2ac85a30b4a0014011847f00a206f41ca8477057e0f4421a83d306ca02140ae81b501aa02a48739183056616dc0d782a7173902a60548fab1fce1a3c073c1af000502a67b480d501ce04cc34780a91e4e119c00140e7a1ba02742db80e11e6e393c0a68b1c81530cf412d81791755021683a8fcd2292379c0de81b501c243248138e69067a17bc10181a90e95014600285a301aa06f402880050b46) (ReplayFast.packedGroup 6 0xbf44779110811f023c328820a84eb09d44d74293831e011a0a5c293053a0c840a5429da1660c54861429985320c8415f905c853341bc18a905e852b039c8454293a18a433421a90b4851f41c483e843520c1046e08d90fd21e20ce4885411b823644ac38e9156823710d447791368033046c00c4285894a0062119c23300310a0621d801884ff0a6400c427b8a52006213bd291003109ae65e801884cb13dc00c4263a242006212fc48b00310976253801884b7123c00c42598846006212ac8ab0031094613b8018829f053c00c42498a260062123c3470031090e7c88018847b4b6c00c42379fee0062117cae70031089e7ed8018844b0d6400c422197ce006210fcfdd003108668b88018842b290400c420d8e320062103cea1003107f6908801883ef13e400c41e58a1600620f1c49b0031077e27d801883af1bd400c41cd8dde00620e5c6fb0031070637c801883731bcc00c41918a2e00620c1c51500310606287801882c3143400c415589ce00620a5c2bf216105262e4801b0f45046622881550fc645aa04bc0190786025c07e405f80324a6c02f921101e6038474e8c4482171c7489840fd8032139c2a18b4907ee00ec96040f9a5360062068c0d1002201d41dc83b301e70064273920f01c23e42068c0190022139c03a80d1012e0972068c01101a201d402fc01909ce0ebc02f8f9081a3006400884e701a213ec90783c301c2103c1a9865c81a30044053c01909ce025c907407580ea0062050c0d104cd027e1fa813901333af404e829a80e7058c1b9406da49a006202acf3d1e961c747aa400f801e072c0ca401980e6006402a806d06020f9c08385e907be0c6c7768eb90c463b82039c0990711006603683890132006403983d900da0f9c37e809f01420c9c1ab4073871202641a183d907ce0b3c03683010f5e0aac1578073061e0f3c28381b906ad02861c4806d07ce1bf41988021013e0d5c053830f0f7619ec2f580a10f620f9c1c4809906ae0b3c036830106864754410876308de0b0c16840a187ce0b3c0368301071202641a191d5104e1dcc410864f06121aa400887af0f0e028413140a787ce0b3c0368301071202641a191d5104e1dcc410864f06121aa400887af04863ea499680a1829207040c083cf061a02840f8409f802203cc3d74099858a0262037c0050b5101560da81bd00aa01cc1c4405580da0c041f387af00de00140de80770b52048c29685830b0e105c02a80a7013e0f8c09384a106c63d7c30a8f60814f01b41f386fd069a0e2202ac06d06020f9c02a809f0dfa428c85486132111027e03687af0626228c1f54055824e128402a406f80de01b43d78005037a01dc0a5406f80da0f9c3d7806f0dfa0fac19a8005037a01dc42a81231146027a037c38900da08e400c405580de01541ed409f8546092491b409980da0f9c429834c80e701b41f393b723bd01b6053807302a2183c036834f00920db40c1830e80e7183c1a7807301321192039c06d0c1e0d3c413871307b2054408583670132106c080406d871238c41f3809f023201b403984ad032101ce00880f902a20582036c3e700da1ebc1f380fd020e180c37180bd00e504661c480a706660d741618b0705ae12b41ae83e7066e0cb408c8fcf1f46208419f873b235a2a1c74d8f80813f1ec41c4409789ce0f0c27d80970a860fb404f41cb876a003c23b41c98286009a0e1d167220a02548ae41a9a67a499c23b41a3863221ac086419b800a052e091828f0b51048e00291e6818f031c00881230296031c09180510336277450082b3065602044e9419b86b21eba0a5c0810f05048e23b819523e620ac38b85bf00a20c2427187af02e202ac2f280931c0a052c37981e2818f014400885d3011305444d7405180a20c240088151133a19b40444051804a11dc3d786fb04720ab2012c309032a138c2df8051004a048c0cd89991c62266c0ca80c702e22954080419b832a0c24028888f024620a43b082a90f6205c2091c19509c60c242df8025111e20848d6899d064a33ba028c1950612223c41091ad095a014409184b117ee2672091c051095a17b42f581950612223c41387130f5e048c0cd8579133106763c18ee0833726744cd933d0cda193c15786a080a312b42f581950612223c413871309c61ebc0cd8e310246266c99e8011057201420cdc4b11c6200444cd864f06a9065625689a2831704e40998edb11523d420c1c1d5255505c61fd899682d70c240e5416781d600420b0c36b056a193c34a415fa1ca430438e90ca82af080c6da41298a920622073c0e7057e025483f40e7a0be0bf483140b7a0c2422c477907c814f174c1c4406d87be127403681c907fe196a052c15d1c5102663268100811b001442a408186160b148d4818f272e1e847ec407f90521ada033c2f7025a01fa02ac26b048d00ce01983a9057e0c8487a4033a2b2443421a91388047008c0199141086a458a019c8ef0e3a44ba011d11721ea0ce4880400f86f20e5423f40058aae156c01983a3001e15640b880230aba001400381bd0b460d348b991bf03b614ec02a40338aba003c0de85590b460e249df80188047003c0029088801f06f4002855d0ab6155c2ac85a30b4a148c2a080310102059c37980a508ea143400383a3001e01ac0da807100220234019815f00461d1c82791bb0266)) (q (ReplayFast.packedGroup 6 0x117c126817e808f07945eb80530dd2117c09387b10dfd004e20681e5035e004c5eb86e90dfe46a40834013831e041a001c04700c600440018e2500c1000e3868047002205e40098123002200b400180e1037606f4115827d013e02643478ef280c300b4030406382c200c403183ad0805018e0b08031099200ba009c0c103ca05840188013098a132407684310811004e3ad8047017a07940b0802d006200dc1d680130806004402c806182f2008a023c02d008d0166091925e80a70bac24f404781c2047410d81bb03ce00440db91df097d00b601885b9016e05840f28053008e0184031802d00b201fc1e5802701de02041e585b9005a100443980e3003601940f481ef02561bfa040c053008e018c15e8061207602dc0a4939f006205840f285b9005a01fc1e585b100221034070801301ca049404085e518861442040c0b700a6018c02382bd02924e7c206801b0382034a03fc4cf08b603c491b406380c249140294061808e014c03081c10bca1ec4952406180e2099a023c053016e058423a85b90062072c31981d70c5e00b4030808108b6099c20683cb00e22f440708011002601f414480470bd201fa023c0110972136c5e885b900c6011c03fc64d0249018e02c810f0596310c155864b0d6e209c39780fb0281018605b936500a700445e880530c5e075c31981cb016e07940b08061010201fc05f822900c62ea432681250abe4c0405d406380c2014c0e581d7016e05840f286330c5e2f4404080bf045201fc23a85b900c504960d4812511de10d48a14125a1f20ce488c406389c201f4326926302ba209c41487cd0f7a10fc21c80f5095e018c1f040bf80fe11d405f40c3a0be418c19c905c817f056c20480bf098a11cc33182bb087a0a2203fc5b9005a00c422e845907820f2c0ff838b05f2038c04585b900fa21cc25c828902ba136c0bd83e1085e1ef4325807e80c7030c096806302170b3c76e406387a6018a061c05507a63cec04dc3391e81020624f80b680c3014c0e580ea80a72f4403080b703ca469c04080cb02de074c00d85df0ac6014c04d80e101860cec032810b067223bc6ec8fb502ee1fdc82e410b800e0364085823f0ed21d246c28c151bb5042e06c81250c32042a061c011267a12fa04dc061016e02040b7801b081a3f8c03286ff0faa127a032c01b0135014e030808102de006c0298065081a004416a809b837209045b540658022020403080b7057a030c02981e502de006c29a814905aa06e41868b6b0812131416a8b070d02083c239809b076a05440f0866b161d014e03080b703ca469c040816f0036177c2b1806503a60af42dc802d02c200c40038f55225a43fc83f8053029a0044099812d219e3b740d9902d05f230540768747099e46ec20087a922c9053683f90ff000e032c7378185029a06cc8678c1502660cf43a5874302e505be0308081057a17940e080d3101a09aa06cd06f0e3a417a069c0c3002212fc16a933d20fe12b411140818102018406c840d011a003c069816f1caa4cf4157847682df1c747a58e63029a04040ae816e81a73d5473790ff029a04040ae819501a641fa0d4d167073a44ca06cc00f00c206a40f6805703764b9406c9390835306a4186826683530a4469c81f081b306a438e906f01b237920d4cddb20be036606c83a0833b408c38e9016830b43fc896907f205a4f3473740818bca070413340639d960ce4762406180c205241c587a30b0e1644299800f03820864031818522d1018e0e081a880c302dc0b085b9006201842f281c1010200b40318213101a11620bbc6170c46419a0b7d33d08fd0496881861920bd020600785b917a209bc0d4817704f1018603780610102003c5e8826f035205f413c406380c605ba040c061016e07940b085b90062019400d802d0dfe0674071808b006a017410981af004e0ff400886e905be3fbc07a82d500fa12e413a84be80c301bc05b81e502c216e401881b9038214d4092824117a200b410b819d081e06bc0d687b1002201840408107040e0a4c16088ef1da21a2c76742c19d263ab47068eeb1d6e15ec808429389de0ed414d4207820e081c99e8f55025a3b72103c35109de3b820cec0c102dd04962dc802d001e070405b81610062017410992e503fe3c0c37280811b3227440ce40b7816e072c0e087a300de17945e886e50022070c0408510816f099c5e880cb05b2183c31981d70c5e096c08d801103be081c965807d09720e4c14480bd016e0384151815d0582443c16d8213052640640d981fb05f2047c092429380220e4c25c815d221608143b6864d1f720a7414985e885b74df432681c285b32f4400882d7897201f415182d5899612e2168cd3521610b3e76a871d1d8d0b2e18887e919d6009a015c3d300550b1e8ab907d1cda475c81542c19bba23bc6fa42bd8c66052403742a382ba0a5c87e42998396479a08dc2a302350a3e14c828e84cf03ac13341858cd606120d0c1a1065a46aa13ad33d0e4e00220c2c27502a6061215bc801237a12a2154c6230c4245f20d1c11d03450a8e15482fd05450aa61548321057e43ca154c2a921fd0ad615a90b2854b42d447790da839307dc15081c905490ad6867809521990abe069905e85530c5489642a382360d0404a90ee854305540a291d8853f07dc03781230fd5070e0e1829d8736) (q (ReplayFast.packedGroup 6 0x222023c1310036011a015c0c3012a00aa07dc1b7036201a45f1819c81e7001c21a83391f7503c647790150aea01340cb40ef893e046a05bc07f01a501b67338e6311de394a00cc0e70a6602dc00880e706f60dbc077849f023606ec00c80571e0601b494786310c5a362c0d140ef9c4a02de073837b03be197402b93c9007602da066c66b050e066409789b28123072c110408f8a6602d44e8848d1ee101ce00b92e4806b39bc72a871d1cc5007e0318246801b0d3429981b90d060704010800d016a122486f82b3027227644ee819913b50036010800d26160fbc652801e801b0d3429981c1037200846cc8073068a0cbc093800d26be041400fc035003e033406f8eba80e7087c17a830d0616041c03980910416061c047829b063901ce2f28073083d03b6216849e81cf127c00e4097823a025a072d173229a10d489140978412025a059c3f5000e02cc8b740db839618e2046c22f011a091a06cd135228e23bc87d40d380aa04b401940c98316432a060d12722a610d48bd40b781e63c0c0fe408787a2403485d80871c8d026e7ad88ef1ecd015602a80b701363cea01ac011027200d205fc139006502e69e482428027004c7a840b791de10d47a6409b81360152057c30d00ee06ec0de8fd9005a0d32054c1df081100ce019810a80d301a4057409fa1f60ce488e409d87aa077408640999f7a10d47e64097813a043204ac43511de41ca03dcddf086a379a032c07b00ca0f5411a407b9b7e10d46e04069812a10d447790c6806f00dc74e807b00d1025685b833921610206168833d067242da03dc02d0c6901a67b48e9d0c71019683a843520c9017e04b849e80a301741fe8e9c807f26bc02889ac807346f431e4035802204cc09f8e91006a0ecc1de83b900ee3a3c01c8d9f0a62036c0ca40398522152a01ac011026600d4746805f1d1d00d600881331d1e004409f81331d22018401f82ab11de02e42c3806f043e00e401a806480730aac008813f02663a44030803f11de02e42c3806f043e017403c803900cb14c425c40618076380a02fc339086a017c05c4039802204cc74780e100723a342a5843500bf30447454039802204cc01a8e8f027e3a44701803f11de00e405c403f82663a2a01cc1df006a0174008801d035e00c41558005037606d40428587054e01bc172821f080e09f432186591fde109c013808308b205840998e94806f017402f403380660ce44778ec480673b5c21a8eca8057036483f401d83be007411e8e24803b064401c802b00ca0074070825f005a21ac23f8037051e00cc310806304a5007601c802b003a019405d809e807302dc015403780ca02ec015c02b07260342015c11b003a0194015907d1cda455c07084050322097c8ad802d0c3201ea015c01d00ca026401580e10322097c01b402b9cf623bc72b401d832202c4015801d01c500de01682a900f500760348039036e0184068803700da02040aa8105020e09a400e818f04e600fa015c02b033e01a403080370132019406880f900da00b410881bf05520b5c162804506a2070a034c06500d201ba03dc86b08fd01a6058807a80c302c4030806900f7161c959406981520186015803720fa080c068819f0162032c8ab82c70aea1d543b59207150a03e403d887302b63c2201bc061006e01a4068813b1d8d01a6030803700d20c54068813b00ca02ec76a4069806e0184068813b00d100de030802b019600dc05b811b01ce017405f81cf01d2009c03d80c1012a45a42bf8a84818300dc08d805d01d2009c03d802b019643fc2ba8a84817f018406880bf026a3cf205fc061016e034404a81351ea902de05b80bf01a101860688061016e02fe0de813f029502de03280ba80c3018401b82fd057e034409a80b680c30bf415f80d100c204ec765406186420afc03280d10056067c05880a90b0e160c147821d21ee080c30d806081530194037402b805602a406880bf057e0bf480d80c102763aa2060c037037a490480681371e2502fe0689017012a40b405f8eab006e06f4920900f026e3c5205fc13b01a102a605482fd057e034405f81b51d9604f40d990b6817f034401b81b3036a42dc09b80b7a4823d02054c0d1036a02a403481b3056a04dc01b80b7012a49047aa40b7806e490479e40a9827a06cc15a40699d8e025476e402b815200ac815859500ca01bc03481b3056a02dc7a98467244502de09980d08057032c05b88ef01a202fc81b809903623f940d990db005637d401a8081026649047ae40bf80ca02a405dc58700dd00ae2aa81d9005502de054901900d206d40d980b703f6034403680810192041a05bc1b301a206ac0408371020502a6032811b016e02a480c40b7816e046c03284350152409205bc11b00ca40ac054c58900dd027e72b8e65086a39b204cc29511de4182032c065013201d2032c25b032218cc13f80110726019204cc06d02ca046c02e819102aa00b431a840505c2072c74e85fd00fa183c1c980cb045212e4151815d0c9a41848858e57053a04442f4901901fe07ea040c2a502723b944778ec880cb096c0c881cb0c6209dc13f805d0b0e06ec64582910345018e2c1806e80c30a5c5bc4047897202a425f40139e9210d47ad40038006079420780e3010600d401680ad081a01740f2840f01c6020c01a8027035e004c0238193093e) (ReplayFast.packedGroup 6 0x1ac22f81bb00a603d40de81b50b2e183c0458011007611d4144807d0972138420880870011001e00b8031003a0584000805b028a02f41e58051081d000600e8001000e01bc00f81490046085403180d10076016c20680a9017a13140de81bb01c20be401c80590272011c16a80e91dbd008e00f801d0002001c031805b251e000c0c1401f8002007c003c03b01de029c01d801700020344003802d008e008a003c03b01a2001c0389241017e01a402d814f058a17a40194007807603440698055026601a40838271058a00ec092801701de034404d804b05990006000803b01de029c01d80010052038400b8031003a058403580ef00b60044003878b05f21fd40a2803d016d001e0088001007600a4070800700da005c0e581d700e200ac30780cb0106026c09285e9049e02b403e84b903a6063c0ae90f31f6a43bc09480f10e9606cc3b58081047d001e000803b01de005c0358029006a008c070801d0396075c03884430056183c02d84750196001c19c84351cb2013c32e826b0796004404d81250bd2093c056807d09720a240e9818f09ba171407981890e8e1d2c938876b070608fc2be833d19b900d6018801d02c2016c01683e90401001e02f871d0076000401480e1006a00ac30780cb00c201a419e8065205a06c4502800680cb013c2c08fde80c300ec000802901c200ac0db81b3000e076c0c2405f8076000401480e1006a005c015860f019643fc2b980fb000e1034317802303b6017c19e80690366405c0ab8c5880bf00ec000802b0052038401a80170c1e03ec003802303b615240eb80cb022208fc0ce876903661d2409484c3038d00a6000803b002e03bc014804b814e00b2014c03b000201ac014801d002e038c018816100e2016c31a83f50802004403f84cf272a034a000c0170396075c31981cd003a165c01d8475036a06f40dd800100c2017c07183f5023a00e41ad80b100220434099813926fe026c19e80b3168e2d34560858502ba002413691072202405c02590ee80bf017c00b4061802e017c00081bb037a005c0e5863300760fd408e803900ca0cf403081db03b201ea030c03b07ea05b400840018376005c0e5863300760074000800701324e84070806107ea0474086809d07a236c2030c09903ba0e5c21a8db080bf03849d0403b8076389202dc1f701cd00ee02f801c80730fd404b40338a22049200bc19100ee039c009805b00720d8401d843501b2005c0da9028802f004c230807100b600ec01c843506c203640dd8fd522aa0184307907b0196005c8a7862d01ca0f4411d80331cd5005e21a801303763f541b081bd2482005c15b8eda80c310d483d836101b2004c03781bd00c615b42c4801700e2453c8149241040a0a2c0d281751db500e601d801300b6018401c809e80c300e4009805b0076018401980cb21f641b4730804f00e6095c3e0927101ce110c23083830afa44a2039c60f0c36018c8924061802600ec02d83cd182243ec24f844308c244a40de8017036a408414582f0807700ec01c91088077004c01d805b88be039a01dd1350e3a45ac01d91350e3a45ac0dd800706c24224065805b1be6038473c81b5093e0cf4027883d206a07dc2c093cd1a6e089c99481d301ca183c5ed405b8026051c0638ee28067004c06b849f04ba03f4008805b11de10d48a38033027201c49208eda80b7004c06b849f04ba03f4712801100b604e403892411da5016e87d833900b64472019c36103220ef40de8017a19610d48604013850a00cc00b8013025a04cc03081bd00e6017497280c080e701cc06940619d86430486c92e5086a01740644033802e004c00e803300c21014070825d093e03f400880790c7206f41a68133112a12e203cc06104ba007424f80e101fa00c401983ad08b2084400b80bb017201e2060ced31dc623bc7784079803a02ec008849f00f21e8404d849480c3005c00980e30116018205cc01d093e07dc113801104c60844060834c80c3007424f81f7044e0044131821109a202e40de812d00c2030607b80450a22125205cc01d093e07dc113801104c60844268834d025a018604d80ce8067039c00b801303ee00cc03082270021018606c8133037a432a019c1f7002e004c131822704220044096813300c200cc0af914b020e0b14060809b80fa1934144407983ee089c00881190c7612fa030c05b086a00ea02dc1bd218100ee0de90d8802f005c01cc0e703ee089c712401780c2162c01d93c900f2016c04d81bd0172005c01c40b98076162c2b280b906e900e606e8fd51db640a47359153228e00e483d40dd81ba0ce473c8ee3206a45ec0039089007300e48eb40dda32a3a0c81f8ff91de2426c31e85811c1d026e01d807900b601841dd81be80c307d401d858b0171004e7ad822f0025013631180dd05d1004e0c881030022004c0d780611ee63d2404d80ff03763cbc78781050196042c6d580e1036a386c78d804d0afe065a085c55507a6095c3e1874913e1041600980611e92026c79781af1ee6017478181bd036a36ac79c82a71e3603741e9828b13ad004e7a88013067230447b3410387723d241de83b31ece3d4408181a707a636ac79783dd0522386a081c6231e5d03fe79781df0c1e188430d8f6b1ede08c42c1821100de0ef40c040c780e24902061c155012b031c4ed408982c6)))) (q (q (ReplayFast.packedGroup 5 0x321413f401f800227442f481071dd90076000800903c608e40098461020e1e0c778806f0b12003200ac015046638c40ef8001140201244e982b9003900560ef8001003e0004258804902d62802003c015000e077c000827b0092277415980030466280400ec01d003f053c503401d801200040248477267a13b2003c00113aa261400e84b1022e00544f5866f043208a44f182b3000d00761198009000200544f58571130a11dc99e89e3051a13b411440158002007405086cf000608cc0188001046603e465d81df001200041e18155081609649828453070e44f465980a3002900760ef800900021b3c0aa8477078603e400e8003046600c499e800b08164c1405d845d08be30846bb8c650cda3c02005c1df00020f0c0aa878b018a002c13284590856091c0c689c90146098200ec0010141006e00089ad02a2264a00cc0010676099a001c001016a000a00bcd4908b100560aa81c8801b0b0c0d04005800a0a62004c00d001200540b18020802b00041334009801a005c00a800d0012006414084808033058c531401784aa49fa00ac169001b0004004800d130600544ea815b133900560ef80010012003411b81cb0186060a006c00104aa099a004c0010012072c10f8237008a0b1408384d703be00240e5818302aa1202004c00d02d20022006c1df000200241588237001a00444c9823d041a11d4024866d087a262a006c165001300041418237001226142b88229078e278c326800d13d619b47e14009846e00340048a8114f20754006800900924aac508400982b20024080400d800208340b34009846e0564114864d00ce2bf2003c1eb059226ca001c0030002008400381630919001e000852a8007000434181271e5a001c00181df1eb2002499082431ed2163402e8f65071e188c1d9809108ed00260008683024e3cb4003800302aa12c4010800903fa27246aa84891ec50026000805703be049c01086832542053c2bc80010bd2023a001c001024e1a0c796833b1eb2000c7b2862308ee072c06d85fd00123d1c0268da90522005470c85f702223c62004c3c51bf5001e06f8f588007000434181271eb2000c00781bd077a0032001c5a700323da47a7400180ee0074000801700d60584018800705f2050c0768051005e09940048085006e000c00d88728013005c018800705f2050c00e80ed04ca00b4008816100b6133c1e48001005e038c028807108be02b400d80030c6a06d40dd81bd09be2f5c12584c7015e002409982bb038a1dda004c00705f2000400e81af002e00c40b0805b028603b426783c904ca014401780e300e202b400d8003005a18d426f842f0c96) (ReplayFast.packedGroup 4 0x7400a8007002200bc0378589001a0254159866d037a43b2017c001003a00540039197003e19b471880948047077c0008009000e004423b802303020e4c25a829f267a4602011c0090002007400a800708ee008c015c02513fd008e0008009000e00b400780150022065423b802303e64cf41518029800e1c34020801e80470004003819502ba004414b8e2522190056000801500450076000801d000e0224008401d8002002400e93170372001c014817106e617940008007015606540498e048053089400ec001002a27ac000828d0002005400e802b13c611ec014402b8002005439389e2803b000400a89850012000400a822908ee001c0ca91f310521ef441387cd003a278c000801503f200aa00ec001002a094400e402b80120004003819509c211dc2df800f014900a612885fe802b0004003833b02cd001e00c8001000e0054011c0eb13090076258816b13c5005613d81df0002053c00e8021096200543d8800102e2000401189ff022a26b2011c009000212243358477060e15840668e31139d0076004800108ee03e40f18031267a00740e08023004f00240f182c3033638c400fc0010f06007a011c1df03c6047c090845f08c2115c1508027000207043d880230f06023400f402380120b0c196830b048a0b4c021852f03a2)) (q (ReplayFast.packedGroup 3 0x77c00080150006092400e8007005611da001c1df002a053c00a80031c62001600082ac800700140f18015003a1b3c001400583be00540a780090002001c00a801d08ee00ac004800108ee0014258933d093e001c00a801106de00740ca847d02ba0254718801f0f06041c0844005801200042218007001e005400e819508ee4cf4006802d0026008c002806f0e1a1624013815d0055009e00e910721de405c33682f0804700240008007001e00540ca847722c616fc0f989ff005205f2009c0090002008c23b933d000e003c00a8011003a1b3c22f80bb004e3d5401f811301290036011801308c200240008477267a) (q (ReplayFast.packedGroup 2 0x3c0f1933d000200440aa8243078600240188016801f001c03a4009811a002405d400d80120352000c3790001001e0b18000800b054c0004003845a00060048001002a000c0e08007003a11dc01280150006070400d400383be000400380150022000c12480051c620254159800d09260b14870400d8012) (ReplayFast.packedGroup 1 0x7000a000400c8a108003001c0028021001e078c006803100264cf4000801100160024505800320fd004e003800d0042)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33609 : (runProg 6 (evenMask 217) (s33609,get4 s33609 0) p33609).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H4_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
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
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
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
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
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
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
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
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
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
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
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
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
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
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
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
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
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
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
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
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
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
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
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
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [14, 35] [16] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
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
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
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
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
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
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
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
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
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
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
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
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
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
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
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
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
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
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [12] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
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
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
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
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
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
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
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
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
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
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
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
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h14 h16 h60 h64 h68 h76 h78 h79 h80 h84 h88 h103 h104 h106 h124
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s33609 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3821,(R Z7567 u88 88),(R u1 Z3 1)⟩,⟨Z1152,(R Z4888 u106 106),Z1152,Z1152⟩,⟨(R u103 Z2019 103),(R Z6098 u64 64),(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨Z2828,Z7028,Z2828,Z2828⟩⟩,⟨⟨(R u65 Z226 65),(R Z4075 u76 76),(R (R Z7662 u88 88) u104 104),(R u65 Z226 65)⟩,⟨Z1359,(R Z5010 u76 76),Z1359,Z1359⟩,⟨(R u60 Z2248 60),Z6366,(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R Z3047 u124 124),Z7161,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨Z483,Z4368,(R Z7743 u104 104),Z483⟩,⟨(R u29 (R u14 Z1506 14) 29),(R (R Z5270 u79 79) u106 106),(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u109 Z2420 109),Z6524,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨(R Z3313 u124 124),Z7310,(R Z3313 u124 124),(R Z3313 u124 124)⟩⟩,⟨⟨Z883,(R Z4738 u76 76),(R Z7822 u64 64),Z883⟩,⟨Z1789,(R Z5601 u106 106),Z1789,Z1789⟩,⟨(R u49 Z2591 49),Z6676,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3582,Z7495,Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3873,(R Z7596 u64 64),(R u65 Z30 65)⟩,⟨(R Z1199 u88 88),(R (R Z4936 u76 76) u79 79),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R Z2053 u39 39),Z6146,(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨Z2856,Z7084,Z2856,Z2856⟩⟩,⟨⟨Z289,(R Z4106 u76 76),(R Z7680 u88 88),Z289⟩,⟨Z1407,(R (R Z5037 u76 76) u106 106),Z1407,Z1407⟩,⟨(R (R Z2293 u76 76) u124 124),(R Z6404 u88 88),(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,⟨(R (R u60 Z3074 60) u64 64),Z7208,(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨Z558,Z4466,Z7761,Z558⟩,⟨(R u29 Z1564 29),(R (R Z5297 u79 79) u106 106),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2505 49),Z6564,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3382,(R Z7334 u88 88),Z3382,Z3382⟩⟩,⟨⟨Z953,(R Z4774 u79 79),Z7849,Z953⟩,⟨Z1830,Z5693,Z1830,Z1830⟩,⟨(R u84 Z2664 84),Z6907,(R u84 Z2664 84),(R u84 Z2664 84)⟩,⟨Z3635,Z7512,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z3976 u76 76),Z7624,(R u65 Z68 65)⟩,⟨Z1254,(R Z4969 u76 76),Z1254,Z1254⟩,⟨Z2162,Z6196,Z2162,Z2162⟩,⟨(R u113 Z2927 113),(R Z7115 u88 88),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u103 Z333 103),(R Z4215 u79 79),(R Z7696 u64 64),(R u103 Z333 103)⟩,⟨(R u84 Z1441 84),(R Z5211 u79 79),(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u109 Z2320 109),Z6444,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3195,Z7246,Z3195,Z3195⟩⟩,⟨⟨(R Z589 u4 4),Z4575,Z7782,(R Z589 u4 4)⟩,⟨Z1639,Z5445,Z1639,Z1639⟩,⟨Z2522,(R Z6598 u64 64),Z2522,Z2522⟩,⟨Z3469,Z7356,Z3469,Z3469⟩⟩,⟨⟨Z1042,Z4811,Z1042,Z1042⟩,⟨Z1871,Z5813,Z1871,Z1871⟩,⟨Z2749,(R Z6973 u88 88),Z2749,Z2749⟩,⟨Z3689,Z7528,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4034,(R Z7645 u88 88),(R u65 Z126 65)⟩,⟨Z1328,(R Z4990 u76 76),Z1328,Z1328⟩,⟨Z2225,(R Z6264 u104 104),Z2225,Z2225⟩,⟨(R (R Z2998 u106 106) u124 124),(R Z7136 u64 64),(R (R Z2998 u106 106) u124 124),(R (R Z2998 u106 106) u124 124)⟩⟩,⟨⟨(R u68 Z380 68),(R Z4251 u79 79),(R Z7717 u64 64),(R u68 Z380 68)⟩,⟨(R u93 Z1490 93),(R Z5243 u79 79),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2337 45),(R Z6480 u88 88),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3258,(R Z7269 u104 104),Z3258,Z3258⟩⟩,⟨⟨(R u16 Z787 16),(R Z4671 u106 106),(R (R Z7802 u64 64) u104 104),(R u16 Z787 16)⟩,⟨Z1712,(R Z5492 u106 106),Z1712,Z1712⟩,⟨(R u113 Z2554 113),Z6632,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3531,Z7379,Z3531,Z3531⟩⟩,⟨⟨Z1117,Z4850,Z1117,Z1117⟩,⟨Z1949,Z6060,Z1949,Z1949⟩,⟨Z2782,Z6998,Z2782,Z2782⟩,⟨Z3739,(R Z7544 u104 104),Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3827,(R Z7576 u88 88),(R u1 Z18 1)⟩,⟨Z1160,(R (R Z4922 u76 76) u79 79),Z1160,Z1160⟩,⟨(R (R u103 Z2024 103) u104 104),Z6118,(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,⟨(R u103 Z2832 103),Z7037,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z244,(R Z4080 u76 76),(R (R (R Z7666 u64 64) u88 88) u104 104),Z244⟩,⟨Z1368,(R Z5015 u76 76),Z1368,Z1368⟩,⟨(R u60 Z2252 60),Z6376,(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨Z3051,(R Z7176 u88 88),Z3051,Z3051⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z4386,(R (R Z7747 u64 64) u104 104),(R (R Z509 u76 76) u106 106)⟩,⟨(R u29 (R u14 Z1510 14) 29),(R Z5275 u79 79),(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R Z2456 u64 64),Z6536,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3317,Z7314,Z3317,Z3317⟩⟩,⟨⟨(R Z905 u20 20),(R Z4742 u76 76),(R Z7831 u64 64),(R Z905 u20 20)⟩,⟨Z1799,Z5621,Z1799,Z1799⟩,⟨(R u113 Z2605 113),(R Z6688 u64 64),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3591,(R Z7500 u64 64),Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z35,Z3877,(R Z7604 u64 64),Z35⟩,⟨Z1209,(R Z4955 u76 76),Z1209,Z1209⟩,⟨(R u45 Z2084 45),Z6154,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R Z2865 u64 64),Z7088,(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨Z296,(R Z4116 u76 76),(R (R Z7684 u64 64) u88 88),Z296⟩,⟨Z1411,(R Z5042 u76 76),Z1411,Z1411⟩,⟨(R u45 Z2299 45),Z6416,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7217,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R Z562 u76 76),Z4510,(R Z7768 u64 64),(R Z562 u76 76)⟩,⟨(R u29 Z1568 29),(R Z5306 u79 79),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2509 113),(R Z6572 u104 104),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3413,(R Z7339 u88 88),Z3413,Z3413⟩⟩,⟨⟨(R Z960 u20 20),(R Z4779 u79 79),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R Z1844 u4 4),(R Z5718 u106 106),(R Z1844 u4 4),(R Z1844 u4 4)⟩,⟨(R Z2675 u124 124),Z6930,(R Z2675 u124 124),(R Z2675 u124 124)⟩,⟨Z3644,Z7516,Z3644,Z3644⟩⟩⟩,⟨⟨⟨Z88,Z3992,(R Z7631 u64 64),Z88⟩,⟨(R u93 Z1292 93),(R Z4974 u76 76),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2199,Z6214,Z2199,Z2199⟩,⟨Z2942,(R Z7120 u104 104),Z2942,Z2942⟩⟩,⟨⟨(R Z347 u79 79),(R (R Z4228 u79 79) u106 106),Z7700,(R Z347 u79 79)⟩,⟨(R u29 Z1468 29),(R Z5217 u79 79),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2324 109),(R Z6454 u88 88),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3207,Z7250,Z3207,Z3207⟩⟩,⟨⟨(R u16 (R u14 Z684 14) 16),(R Z4596 u106 106),Z7788,(R u16 (R u14 Z684 14) 16)⟩,⟨(R Z1655 u80 80),Z5459,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u49 Z2526 49),(R Z6606 u104 104),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3489,(R Z7361 u64 64),Z3489,Z3489⟩⟩,⟨⟨(R u93 Z1076 93),Z4822,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u109 (R u103 Z1911 103) 109),(R Z5848 u106 106),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2757,(R Z6977 u88 88),Z2757,Z2757⟩,⟨Z3707,Z7532,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4046,(R Z7649 u88 88),(R u65 Z130 65)⟩,⟨Z1341,(R (R Z4995 u76 76) u106 106),Z1341,Z1341⟩,⟨Z2236,Z6276,Z2236,Z2236⟩,⟨(R u60 Z3004 60),Z7140,(R u60 Z3004 60),(R u60 Z3004 60)⟩⟩,⟨⟨(R u65 Z434 65),Z4322,Z7725,(R u65 Z434 65)⟩,⟨(R u93 Z1494 93),(R (R Z5251 u79 79) u106 106),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2358 109),(R Z6488 u88 88),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3263,Z7275,Z3263,Z3263⟩⟩,⟨⟨(R u16 (R u14 Z791 14) 16),Z4694,(R Z7806 u104 104),(R u16 (R u14 Z791 14) 16)⟩,⟨Z1735,Z5521,Z1735,Z1735⟩,⟨(R u113 Z2558 113),Z6648,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3546,Z7390,Z3546,Z3546⟩⟩,⟨⟨Z1131,Z4857,Z1131,Z1131⟩,⟨Z1960,Z6068,Z1960,Z1960⟩,⟨Z2786,(R Z7009 u104 104),Z2786,Z2786⟩,⟨Z3762,Z7548,Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3854,Z7581,(R u65 Z22 65)⟩,⟨Z1172,(R (R Z4926 u76 76) u79 79),Z1172,Z1172⟩,⟨(R (R u103 Z2028 103) u104 104),Z6130,(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,⟨Z2841,Z7055,Z2841,Z2841⟩⟩,⟨⟨(R u14 Z262 14),(R Z4088 u76 76),(R Z7671 u88 88),(R u14 Z262 14)⟩,⟨Z1382,(R Z5020 u76 76),Z1382,Z1382⟩,⟨Z2257,Z6384,Z2257,Z2257⟩,⟨(R u60 Z3060 60),Z7181,(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨Z513,Z4406,Z7751,Z513⟩,⟨(R u93 Z1531 93),(R Z5280 u79 79),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R (R Z2483 u80 80) u104 104),Z6544,(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩,⟨Z3328,(R Z7320 u88 88),Z3328,Z3328⟩⟩,⟨⟨(R u84 Z921 84),(R Z4747 u76 76),(R Z7836 u64 64),(R u84 Z921 84)⟩,⟨Z1818,Z5638,Z1818,Z1818⟩,⟨(R u113 Z2615 113),Z6702,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3613,(R (R Z7504 u88 88) u104 104),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3881,(R Z7608 u104 104),(R u1 Z44 1)⟩,⟨Z1216,(R Z4960 u76 76),Z1216,Z1216⟩,⟨(R Z2133 u106 106),(R Z6166 u64 64),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z2871,Z7093,Z2871,Z2871⟩⟩,⟨⟨Z300,(R Z4196 u79 79),Z7688,Z300⟩,⟨(R u60 Z1420 60),(R Z5047 u76 76),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u45 (R Z2312 u13 13) 45),Z6424,(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7228 u88 88),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z569,Z4531,(R Z7772 u104 104),Z569⟩,⟨(R u93 Z1583 93),Z5422,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2513 113),Z6580,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3451,Z7343,Z3451,Z3451⟩⟩,⟨⟨(R u84 (R u68 Z1018 68) 84),Z4799,(R u84 (R u68 Z1018 68) 84),(R u84 (R u68 Z1018 68) 84)⟩,⟨Z1852,Z5757,Z1852,Z1852⟩,⟨(R u113 Z2713 113),Z6949,(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3651,Z7520,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4002,(R Z7636 u88 88),(R u1 Z102 1)⟩,⟨Z1309,(R Z4979 u76 76),Z1309,Z1309⟩,⟨Z2212,Z6244,Z2212,Z2212⟩,⟨(R u60 Z2962 60),Z7125,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z357,(R Z4236 u79 79),(R Z7707 u104 104),Z357⟩,⟨(R u29 Z1477 29),(R Z5225 u79 79),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2329,(R (R Z6462 u88 88) u104 104),Z2329,Z2329⟩,⟨(R Z3232 u64 64),Z7255,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u16 (R u14 Z778 14) 16),Z4615,Z7794,(R u16 (R u14 Z778 14) 16)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5467,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2530 49),(R Z6614 u104 104),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3498,(R Z7369 u64 64),Z3498,Z3498⟩⟩,⟨⟨Z1091,Z4836,Z1091,Z1091⟩,⟨Z1936,Z6034,Z1936,Z1936⟩,⟨Z2773,(R Z6984 u104 104),Z2773,Z2773⟩,⟨Z3715,Z7536,Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u84 (R u68 Z179 68) 84),(R (R Z4056 u76 76) u79 79),(R Z7653 u88 88),(R u84 (R u68 Z179 68) 84)⟩,⟨Z1349,(R Z5000 u76 76),Z1349,Z1349⟩,⟨Z2240,(R Z6292 u64 64),Z2240,Z2240⟩,⟨Z3018,(R Z7147 u104 104),Z3018,Z3018⟩⟩,⟨⟨(R u65 Z447 65),Z4334,Z7734,(R u65 Z447 65)⟩,⟨(R u93 Z1498 93),(R Z5259 u79 79),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2385 45),Z6496,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3299,(R Z7282 u64 64),Z3299,Z3299⟩⟩,⟨⟨(R u16 Z796 16),Z4714,(R Z7810 u104 104),(R u16 Z796 16)⟩,⟨(R Z1759 u106 106),Z5532,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u49 Z2577 49),Z6658,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3564,Z7395,Z3564,Z3564⟩⟩,⟨⟨(R Z1142 u88 88),Z4864,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R Z1971 u104 104),Z6080,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R Z2810 u39 39),(R Z7013 u104 104),(R Z2810 u39 39),(R Z2810 u39 39)⟩,⟨Z3793,Z7552,Z3793,Z3793⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3861,Z7590,(R u65 Z26 65)⟩,⟨(R Z1195 u88 88),(R (R Z4931 u76 76) u79 79),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2046,(R Z6138 u104 104),Z2046,Z2046⟩,⟨Z2847,Z7066,Z2847,Z2847⟩⟩,⟨⟨Z277,(R Z4099 u76 76),(R Z7676 u88 88),Z277⟩,⟨Z1392,(R Z5025 u76 76),Z1392,Z1392⟩,⟨(R u60 Z2262 60),Z6392,(R u60 Z2262 60),(R u60 Z2262 60)⟩,⟨(R u60 Z3067 60),(R Z7203 u88 88),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨Z531,Z4447,Z7756,Z531⟩,⟨(R u29 Z1554 29),(R (R Z5292 u79 79) u106 106),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R (R Z2487 u80 80) u104 104),Z6552,(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩,⟨Z3339,Z7330,Z3339,Z3339⟩⟩,⟨⟨Z926,(R Z4770 u79 79),Z7844,Z926⟩,⟨Z1823,Z5661,Z1823,Z1823⟩,⟨(R u60 Z2639 60),(R Z6889 u88 88),(R u60 Z2639 60),(R u60 Z2639 60)⟩,⟨Z3619,(R Z7508 u88 88),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3885,Z7615,(R u68 (R u65 Z64 65) 68)⟩,⟨(R Z1223 u20 20),(R Z4965 u76 76),(R Z1223 u20 20),(R Z1223 u20 20)⟩,⟨Z2157,Z6184,Z2157,Z2157⟩,⟨(R (R Z2891 u88 88) u104 104),(R Z7099 u104 104),(R (R Z2891 u88 88) u104 104),(R (R Z2891 u88 88) u104 104)⟩⟩,⟨⟨(R Z325 u39 39),(R Z4210 u79 79),Z7692,(R Z325 u39 39)⟩,⟨(R u60 Z1429 60),(R Z5053 u76 76),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u109 Z2316 109),Z6432,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R Z3180 u64 64),(R Z7235 u88 88),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u16 Z577 16),Z4554,Z7777,(R u16 Z577 16)⟩,⟨(R Z1604 u79 79),Z5434,(R Z1604 u79 79),(R Z1604 u79 79)⟩,⟨(R u113 Z2517 113),Z6590,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3458,(R Z7352 u64 64),Z3458,Z3458⟩⟩,⟨⟨(R u84 Z1030 84),Z4803,(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨(R u68 Z1859 68),(R Z5797 u106 106),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2734,Z6956,Z2734,Z2734⟩,⟨Z3672,Z7524,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4016,(R Z7640 u88 88),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1321,(R Z4985 u76 76),Z1321,Z1321⟩,⟨Z2220,Z6254,Z2220,Z2220⟩,⟨(R (R Z2993 u106 106) u124 124),Z7131,(R (R Z2993 u106 106) u124 124),(R (R Z2993 u106 106) u124 124)⟩⟩,⟨⟨(R u16 Z367 16),(R Z4246 u79 79),(R (R Z7711 u64 64) u104 104),(R u16 Z367 16)⟩,⟨(R u93 Z1486 93),(R Z5236 u79 79),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 (R u14 Z2333 14) 45),(R Z6470 u88 88),(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨Z3237,Z7262,Z3237,Z3237⟩⟩,⟨⟨(R u16 Z782 16),(R Z4659 u106 106),(R Z7798 u104 104),(R u16 Z782 16)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5479,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2550 113),(R Z6622 u104 104),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3505,(R Z7375 u104 104),Z3505,Z3505⟩⟩,⟨⟨Z1107,(R Z4842 u106 106),Z1107,Z1107⟩,⟨Z1945,Z6052,Z1945,Z1945⟩,⟨Z2778,Z6992,Z2778,Z2778⟩,⟨Z3722,(R Z7540 u104 104),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R (R u68 Z189 68) u76 76),(R Z4066 u76 76),(R Z7658 u88 88),(R (R u68 Z189 68) u76 76)⟩,⟨Z1355,(R (R Z5005 u76 76) u106 106),Z1355,Z1355⟩,⟨Z2244,(R Z6356 u88 88),Z2244,Z2244⟩,⟨Z3042,(R (R Z7151 u64 64) u104 104),Z3042,Z3042⟩⟩,⟨⟨(R u14 Z471 14),Z4354,Z7738,(R u14 Z471 14)⟩,⟨(R u29 Z1502 29),(R Z5264 u79 79),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2409 109),Z6508,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3306,(R Z7291 u64 64),Z3306,Z3306⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4731,(R Z7815 u104 104),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1763 u106 106),(R Z5568 u106 106),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u49 Z2587 49),Z6668,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3572,Z7491,Z3572,Z3572⟩⟩,⟨⟨Z1146,Z4874,Z1146,Z1146⟩,⟨Z1975,Z6088,Z1975,Z1975⟩,⟨(R u103 Z2821 103),Z7019,(R u103 Z2821 103),(R u103 Z2821 103)⟩,⟨Z3800,(R Z7556 u64 64),Z3800,Z3800⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3823,(R Z7568 u88 88),(R u1 Z4 1)⟩,⟨Z1154,Z4894,Z1154,Z1154⟩,⟨(R u103 Z2021 103),Z6108,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u103 Z2829 103),Z7029,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4077 u76 76),(R (R Z7663 u88 88) u104 104),(R u65 Z227 65)⟩,⟨Z1360,(R Z5011 u76 76),Z1360,Z1360⟩,⟨Z2249,Z6368,Z2249,Z2249⟩,⟨(R Z3048 u124 124),(R Z7162 u64 64),(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨(R (R Z506 u76 76) u78 78),Z4370,(R Z7744 u104 104),(R (R Z506 u76 76) u78 78)⟩,⟨(R u29 Z1507 29),(R Z5271 u79 79),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z6528,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨Z3314,Z7311,Z3314,Z3314⟩⟩,⟨⟨Z900,(R Z4739 u76 76),Z7824,Z900⟩,⟨(R Z1791 u39 39),Z5606,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2602 113),Z6680,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3585,Z7497,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3874,(R Z7597 u104 104),(R u65 Z31 65)⟩,⟨Z1203,(R Z4952 u76 76),Z1203,Z1203⟩,⟨(R Z2054 u39 39),Z6148,(R Z2054 u39 39),(R Z2054 u39 39)⟩,⟨Z2859,Z7085,Z2859,Z2859⟩⟩,⟨⟨Z292,(R Z4108 u76 76),(R (R Z7681 u64 64) u88 88),Z292⟩,⟨Z1408,(R (R Z5038 u76 76) u106 106),Z1408,Z1408⟩,⟨(R (R (R Z2294 u76 76) u106 106) u124 124),Z6408,(R (R (R Z2294 u76 76) u106 106) u124 124),(R (R (R Z2294 u76 76) u106 106) u124 124)⟩,⟨(R (R u60 Z3075 60) u64 64),Z7209,(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨(R (R Z559 u76 76) u79 79),(R Z4486 u106 106),(R Z7762 u64 64),(R (R Z559 u76 76) u79 79)⟩,⟨(R u29 Z1565 29),(R Z5298 u79 79),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2506 113),(R Z6566 u64 64),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3385,(R (R Z7335 u88 88) u104 104),Z3385,Z3385⟩⟩,⟨⟨(R Z957 u20 20),(R Z4775 u79 79),(R Z7851 u64 64),(R Z957 u20 20)⟩,⟨Z1832,Z5694,Z1832,Z1832⟩,⟨(R u84 Z2667 84),Z6912,(R u84 Z2667 84),(R u84 Z2667 84)⟩,⟨Z3639,Z7513,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z3982 u79 79),Z7625,(R u65 Z69 65)⟩,⟨(R u29 Z1255 29),(R Z4970 u76 76),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2189,Z6200,Z2189,Z2189⟩,⟨(R u113 Z2928 113),(R Z7116 u88 88),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u103 Z336 103),(R Z4219 u79 79),(R Z7697 u104 104),(R u103 Z336 103)⟩,⟨(R u84 Z1444 84),(R Z5212 u79 79),(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u109 Z2321 109),(R Z6448 u64 64),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3199,(R Z7247 u64 64),Z3199,Z3199⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4583,Z7784,(R u109 (R u93 Z663 93) 109)⟩,⟨Z1645,Z5449,Z1645,Z1645⟩,⟨(R u49 Z2523 49),(R Z6600 u64 64),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3471,Z7357,Z3471,Z3471⟩⟩,⟨⟨(R u29 Z1044 29),Z4812,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u109 (R u103 Z1899 103) 109),Z5816,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2750,(R (R Z6974 u88 88) u104 104),Z2750,Z2750⟩,⟨Z3690,Z7529,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4036,(R Z7646 u88 88),(R u65 Z127 65)⟩,⟨Z1329,(R Z4991 u76 76),Z1329,Z1329⟩,⟨Z2229,Z6268,Z2229,Z2229⟩,⟨Z2999,(R Z7137 u104 104),Z2999,Z2999⟩⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),Z4314,Z7720,(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨(R u93 Z1491 93),(R Z5245 u79 79),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 (R u14 Z2338 14) 45),(R Z6482 u88 88),(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,⟨Z3259,(R (R Z7271 u64 64) u104 104),Z3259,Z3259⟩⟩,⟨⟨(R u16 (R u14 Z788 14) 16),Z4679,(R Z7803 u104 104),(R u16 (R u14 Z788 14) 16)⟩,⟨Z1723,Z5502,Z1723,Z1723⟩,⟨(R u113 Z2555 113),Z6636,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3536,Z7381,Z3536,Z3536⟩⟩,⟨⟨Z1119,(R Z4852 u106 106),Z1119,Z1119⟩,⟨Z1950,Z6062,Z1950,Z1950⟩,⟨Z2783,(R Z7000 u64 64),Z2783,Z2783⟩,⟨Z3756,(R (R Z7545 u64 64) u104 104),Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3828,(R (R Z7577 u64 64) u88 88),(R u65 Z19 65)⟩,⟨Z1161,(R (R Z4923 u76 76) u79 79),Z1161,Z1161⟩,⟨(R (R u103 Z2025 103) u104 104),Z6120,(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,⟨(R u103 Z2833 103),Z7039,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨Z247,(R Z4082 u76 76),(R Z7667 u88 88),Z247⟩,⟨Z1369,(R Z5016 u76 76),Z1369,Z1369⟩,⟨(R u60 Z2254 60),Z6378,(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨(R u60 Z3054 60),Z7178,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨(R (R Z510 u78 78) u106 106),Z4388,Z7748,(R (R Z510 u78 78) u106 106)⟩,⟨(R u93 Z1527 93),(R Z5276 u79 79),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨Z2467,(R Z6538 u104 104),Z2467,Z2467⟩,⟨Z3318,Z7316,Z3318,Z3318⟩⟩,⟨⟨(R Z906 u20 20),(R (R Z4744 u76 76) u106 106),(R Z7832 u64 64),(R Z906 u20 20)⟩,⟨(R u103 Z1808 103),Z5623,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u113 Z2612 113),Z6692,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3593,(R Z7501 u88 88),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3878,(R Z7605 u104 104),(R u1 Z41 1)⟩,⟨Z1210,(R Z4956 u76 76),Z1210,Z1210⟩,⟨(R u109 Z2121 109),Z6156,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R Z2866 u64 64),Z7089,(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R Z297 u78 78),(R Z4118 u76 76),(R Z7685 u88 88),(R Z297 u78 78)⟩,⟨Z1413,(R Z5043 u76 76),Z1413,Z1413⟩,⟨(R u45 Z2302 45),(R Z6418 u104 104),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z7219 u104 104),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R (R Z563 u76 76) u79 79),Z4515,(R Z7769 u104 104),(R (R Z563 u76 76) u79 79)⟩,⟨(R u29 Z1569 29),(R Z5308 u79 79),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2510 113),Z6574,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3422,(R Z7340 u88 88),Z3422,Z3422⟩⟩,⟨⟨(R u84 Z967 84),(R Z4780 u79 79),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1846,(R Z5734 u106 106),Z1846,Z1846⟩,⟨Z2681,(R Z6931 u64 64),Z2681,Z2681⟩,⟨Z3645,Z7517,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3994,(R Z7633 u88 88),(R u1 Z99 1)⟩,⟨(R u93 Z1293 93),(R Z4975 u76 76),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2209,Z6222,Z2209,Z2209⟩,⟨Z2946,Z7121,Z2946,Z2946⟩⟩,⟨⟨Z353,(R Z4231 u79 79),(R Z7704 u64 64),Z353⟩,⟨(R u29 Z1469 29),(R Z5218 u79 79),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2325 109),(R Z6456 u88 88),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3208,Z7251,Z3208,Z3208⟩⟩,⟨⟨(R u14 (R Z696 u13 13) 14),Z4599,Z7789,(R u14 (R Z696 u13 13) 14)⟩,⟨(R (R Z1656 u80 80) u88 88),Z5460,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u49 Z2527 49),(R Z6608 u104 104),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3491,(R Z7362 u104 104),Z3491,Z3491⟩⟩,⟨⟨(R u93 Z1077 93),Z4827,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5859,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2759,(R Z6979 u88 88),Z2759,Z2759⟩,⟨Z3708,Z7533,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u84 (R u68 Z173 68) 84),Z4048,(R Z7650 u88 88),(R u84 (R u68 Z173 68) 84)⟩,⟨Z1342,(R Z4996 u76 76),Z1342,Z1342⟩,⟨Z2237,Z6280,Z2237,Z2237⟩,⟨(R u60 Z3005 60),(R Z7144 u64 64),(R u60 Z3005 60),(R u60 Z3005 60)⟩⟩,⟨⟨(R u65 Z440 65),Z4328,Z7730,(R u65 Z440 65)⟩,⟨(R u93 Z1495 93),(R Z5253 u79 79),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2363 109),(R (R Z6490 u64 64) u88 88),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3293,Z7279,Z3293,Z3293⟩⟩,⟨⟨(R u16 (R u14 Z792 14) 16),Z4696,(R (R Z7807 u64 64) u104 104),(R u16 (R u14 Z792 14) 16)⟩,⟨Z1736,Z5522,Z1736,Z1736⟩,⟨Z2574,(R Z6652 u64 64),Z2574,Z2574⟩,⟨Z3547,(R Z7391 u64 64),Z3547,Z3547⟩⟩,⟨⟨Z1139,Z4858,Z1139,Z1139⟩,⟨Z1967,(R Z6070 u104 104),Z1967,Z1967⟩,⟨Z2787,(R Z7010 u104 104),Z2787,Z2787⟩,⟨Z3763,Z7549,Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3858,Z7586,(R u65 Z23 65)⟩,⟨Z1186,(R (R Z4927 u76 76) u79 79),Z1186,Z1186⟩,⟨Z2042,Z6132,Z2042,Z2042⟩,⟨Z2843,(R Z7056 u88 88),Z2843,Z2843⟩⟩,⟨⟨(R u14 Z267 14),(R (R Z4094 u76 76) u106 106),(R Z7673 u88 88),(R u14 Z267 14)⟩,⟨Z1383,(R (R Z5022 u76 76) u106 106),Z1383,Z1383⟩,⟨(R u60 Z2258 60),Z6386,(R u60 Z2258 60),(R u60 Z2258 60)⟩,⟨(R u60 Z3061 60),Z7182,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨Z518,Z4418,Z7752,Z518⟩,⟨(R u93 Z1533 93),(R Z5281 u79 79),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R Z2484 u80 80),Z6546,(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3333,Z7322,Z3333,Z3333⟩⟩,⟨⟨(R u84 Z922 84),(R Z4749 u76 76),Z7840,(R u84 Z922 84)⟩,⟨Z1819,Z5645,Z1819,Z1819⟩,⟨(R u113 Z2616 113),Z6704,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3615,(R Z7505 u88 88),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3882,(R Z7609 u104 104),(R u1 Z45 1)⟩,⟨Z1217,(R Z4961 u76 76),Z1217,Z1217⟩,⟨Z2150,(R Z6168 u64 64),Z2150,Z2150⟩,⟨Z2877,(R Z7094 u64 64),Z2877,Z2877⟩⟩,⟨⟨Z308,(R Z4198 u79 79),(R Z7689 u104 104),Z308⟩,⟨(R u60 Z1423 60),(R Z5049 u76 76),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u109 Z2313 109),Z6426,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z7230 u88 88) u104 104),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u16 Z571 16),Z4539,(R Z7773 u104 104),(R u16 Z571 16)⟩,⟨(R u93 Z1590 93),Z5427,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2514 113),Z6582,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3452,(R Z7345 u104 104),Z3452,Z3452⟩⟩,⟨⟨(R u84 (R u68 Z1023 68) 84),Z4800,(R u84 (R u68 Z1023 68) 84),(R u84 (R u68 Z1023 68) 84)⟩,⟨(R u68 Z1853 68),(R Z5769 u106 106),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u113 Z2714 113),Z6950,(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3653,(R Z7521 u64 64),Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4006,(R Z7637 u88 88),(R u1 Z103 1)⟩,⟨Z1311,(R Z4980 u76 76),Z1311,Z1311⟩,⟨Z2217,(R Z6246 u88 88),Z2217,Z2217⟩,⟨Z2965,Z7128,Z2965,Z2965⟩⟩,⟨⟨(R u16 Z361 16),(R Z4238 u79 79),(R Z7708 u104 104),(R u16 Z361 16)⟩,⟨(R u29 (R Z1483 u13 13) 29),(R (R Z5228 u79 79) u106 106),(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u45 Z2330 45),(R (R Z6464 u88 88) u104 104),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R Z3233 u64 64),(R Z7256 u64 64),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u16 (R u14 Z779 14) 16),Z4619,(R Z7795 u64 64),(R u16 (R u14 Z779 14) 16)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5469,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2531 49),(R Z6616 u104 104),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3500,(R Z7370 u104 104),Z3500,Z3500⟩⟩,⟨⟨Z1095,Z4837,Z1095,Z1095⟩,⟨Z1937,Z6046,Z1937,Z1937⟩,⟨Z2774,Z6987,Z2774,Z2774⟩,⟨Z3716,Z7537,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u68 Z180 68),(R Z4062 u76 76),(R Z7654 u88 88),(R u68 Z180 68)⟩,⟨Z1350,(R Z5001 u76 76),Z1350,Z1350⟩,⟨Z2241,Z6350,Z2241,Z2241⟩,⟨Z3037,(R Z7148 u104 104),Z3037,Z3037⟩⟩,⟨⟨Z455,Z4336,Z7735,Z455⟩,⟨(R u93 Z1499 93),(R (R Z5261 u79 79) u106 106),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2394 45),Z6500,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3300,Z7284,Z3300,Z3300⟩⟩,⟨⟨(R u16 Z802 16),Z4715,(R (R Z7811 u64 64) u104 104),(R u16 Z802 16)⟩,⟨(R Z1760 u106 106),Z5538,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u49 Z2578 49),Z6660,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3566,(R Z7397 u64 64),Z3566,Z3566⟩⟩,⟨⟨(R Z1143 u88 88),(R Z4869 u106 106),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R Z1972 u104 104),Z6082,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R Z2812 u39 39),(R (R Z7015 u64 64) u104 104),(R Z2812 u39 39),(R Z2812 u39 39)⟩,⟨Z3794,Z7553,Z3794,Z3794⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3864,Z7591,(R u65 Z27 65)⟩,⟨(R Z1196 u88 88),(R (R Z4932 u76 76) u79 79),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2047,(R Z6140 u104 104),Z2047,Z2047⟩,⟨Z2850,(R Z7067 u64 64),Z2850,Z2850⟩⟩,⟨⟨Z283,(R Z4102 u76 76),(R (R Z7677 u64 64) u88 88),Z283⟩,⟨Z1395,(R Z5027 u76 76),Z1395,Z1395⟩,⟨Z2273,Z6396,Z2273,Z2273⟩,⟨(R u60 Z3068 60),Z7204,(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨Z534,Z4450,Z7757,Z534⟩,⟨(R u29 Z1555 29),(R (R Z5293 u79 79) u106 106),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2490 49),Z6554,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3341,(R Z7331 u64 64),Z3341,Z3341⟩⟩,⟨⟨Z927,(R Z4771 u79 79),Z7846,Z927⟩,⟨Z1824,Z5679,Z1824,Z1824⟩,⟨(R u60 Z2645 60),Z6890,(R u60 Z2645 60),(R u60 Z2645 60)⟩,⟨Z3620,(R Z7509 u88 88),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3886,Z7616,(R u68 (R u65 Z65 65) 68)⟩,⟨(R Z1224 u20 20),(R Z4966 u76 76),(R Z1224 u20 20),(R Z1224 u20 20)⟩,⟨Z2158,(R Z6186 u88 88),Z2158,Z2158⟩,⟨(R (R Z2892 u88 88) u104 104),(R Z7106 u64 64),(R (R Z2892 u88 88) u104 104),(R (R Z2892 u88 88) u104 104)⟩⟩,⟨⟨Z329,(R Z4211 u79 79),Z7693,Z329⟩,⟨(R u60 Z1432 60),(R Z5056 u76 76),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u109 Z2317 109),Z6434,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R Z3181 u64 64),(R Z7240 u104 104),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u16 Z578 16),Z4556,Z7778,(R u16 Z578 16)⟩,⟨Z1606,Z5438,Z1606,Z1606⟩,⟨(R u113 Z2518 113),Z6592,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3460,Z7353,Z3460,Z3460⟩⟩,⟨⟨(R u84 (R u68 Z1031 68) 84),Z4804,(R u84 (R u68 Z1031 68) 84),(R u84 (R u68 Z1031 68) 84)⟩,⟨(R u68 Z1860 68),(R Z5798 u106 106),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2737,(R Z6963 u104 104),Z2737,Z2737⟩,⟨Z3674,Z7525,Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z4022 u106 106),(R Z7641 u88 88),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1322,(R Z4986 u76 76),Z1322,Z1322⟩,⟨Z2222,Z6256,Z2222,Z2222⟩,⟨(R Z2994 u124 124),Z7132,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R u16 Z368 16),(R Z4247 u79 79),Z7712,(R u16 Z368 16)⟩,⟨(R u93 Z1487 93),(R Z5237 u79 79),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2334 45),(R Z6472 u88 88),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3242,(R Z7264 u64 64),Z3242,Z3242⟩⟩,⟨⟨(R u16 Z783 16),(R Z4666 u106 106),(R Z7799 u104 104),(R u16 Z783 16)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5480,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2551 113),(R Z6624 u104 104),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3506,(R (R Z7376 u64 64) u104 104),Z3506,Z3506⟩⟩,⟨⟨Z1108,Z4847,Z1108,Z1108⟩,⟨Z1946,(R Z6054 u88 88),Z1946,Z1946⟩,⟨Z2779,(R Z6993 u104 104),Z2779,Z2779⟩,⟨Z3733,(R Z7541 u104 104),Z3733,Z3733⟩⟩⟩,⟨⟨⟨Z194,(R Z4070 u76 76),(R (R Z7659 u64 64) u88 88),Z194⟩,⟨Z1356,(R Z5006 u76 76),Z1356,Z1356⟩,⟨(R u60 Z2245 60),Z6360,(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨Z3044,Z7152,Z3044,Z3044⟩⟩,⟨⟨(R u14 Z472 14),Z4356,(R Z7740 u64 64),(R u14 Z472 14)⟩,⟨(R u29 (R u14 Z1503 14) 29),(R Z5266 u79 79),(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6512,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3310,Z7307,Z3310,Z3310⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4734 u76 76) u79 79),(R (R Z7816 u64 64) u104 104),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1765,Z5587,Z1765,Z1765⟩,⟨(R u49 Z2588 49),(R Z6670 u64 64),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3574,Z7492,Z3574,Z3574⟩⟩,⟨⟨(R Z1147 u88 88),Z4875,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R Z1976 u104 104),Z6090,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2822,Z7020,Z2822,Z2822⟩,⟨Z3811,Z7558,Z3811,Z3811⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3825,(R (R Z7570 u88 88) u104 104),(R u1 Z8 1)⟩,⟨Z1155,Z4899,Z1155,Z1155⟩,⟨(R u103 Z2022 103),Z6114,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u103 Z2830 103),(R Z7030 u64 64),(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4078 u76 76),(R (R Z7664 u88 88) u104 104),(R u65 Z232 65)⟩,⟨Z1362,(R Z5012 u76 76),Z1362,Z1362⟩,⟨(R u60 Z2250 60),(R Z6370 u104 104),(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨(R Z3049 u124 124),Z7165,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R (R (R Z507 u76 76) u78 78) u106 106),Z4374,(R Z7745 u104 104),(R (R (R Z507 u76 76) u78 78) u106 106)⟩,⟨(R u29 (R u14 Z1508 14) 29),(R Z5272 u79 79),(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨Z2435,(R Z6532 u64 64),Z2435,Z2435⟩,⟨(R Z3315 u124 124),(R Z7312 u104 104),(R Z3315 u124 124),(R Z3315 u124 124)⟩⟩,⟨⟨Z901,(R Z4740 u76 76),Z7825,Z901⟩,⟨(R u103 Z1796 103),(R Z5610 u106 106),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u113 Z2603 113),Z6682,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3586,Z7498,Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3875,Z7598,(R u65 Z32 65)⟩,⟨Z1204,(R Z4953 u76 76),Z1204,Z1204⟩,⟨(R Z2055 u39 39),Z6150,(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨(R Z2861 u64 64),Z7086,(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R Z294 u78 78),(R Z4114 u76 76),(R Z7682 u88 88),(R Z294 u78 78)⟩,⟨Z1409,(R (R Z5040 u76 76) u106 106),Z1409,Z1409⟩,⟨(R u45 Z2297 45),Z6410,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R (R u60 Z3077 60) u64 64),Z7210,(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨(R (R Z560 u76 76) u79 79),Z4494,(R Z7765 u64 64),(R (R Z560 u76 76) u79 79)⟩,⟨(R u29 Z1566 29),(R Z5303 u79 79),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2507 113),(R Z6568 u64 64),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3388,(R Z7336 u88 88),Z3388,Z3388⟩⟩,⟨⟨(R Z958 u20 20),(R (R Z4777 u79 79) u106 106),(R Z7852 u64 64),(R Z958 u20 20)⟩,⟨Z1835,Z5701,Z1835,Z1835⟩,⟨(R u84 Z2670 84),Z6914,(R u84 Z2670 84),(R u84 Z2670 84)⟩,⟨Z3641,(R Z7514 u104 104),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z3984 u79 79),(R Z7629 u64 64),(R u65 Z70 65)⟩,⟨(R u93 Z1281 93),(R (R Z4972 u76 76) u106 106),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2197,(R Z6202 u104 104),Z2197,Z2197⟩,⟨(R u113 Z2933 113),(R (R Z7117 u64 64) u88 88),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u103 Z342 103),(R Z4220 u79 79),Z7698,(R u103 Z342 103)⟩,⟨(R u84 Z1450 84),(R Z5213 u79 79),(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u109 Z2322 109),(R Z6450 u88 88),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3205,Z7248,Z3205,Z3205⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4587,Z7785,(R u109 (R u93 Z664 93) 109)⟩,⟨(R (R Z1653 u80 80) u88 88),Z5455,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u49 Z2524 49),(R Z6602 u104 104),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3473,Z7359,Z3473,Z3473⟩⟩,⟨⟨(R u29 Z1056 29),Z4815,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R u109 Z1905 109),(R Z5838 u106 106),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2751,(R Z6975 u88 88),Z2751,Z2751⟩,⟨Z3691,(R Z7530 u64 64),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4042,(R Z7647 u88 88),(R u65 Z128 65)⟩,⟨Z1330,(R Z4992 u76 76),Z1330,Z1330⟩,⟨Z2232,Z6270,Z2232,Z2232⟩,⟨(R u60 Z3000 60),Z7138,(R u60 Z3000 60),(R u60 Z3000 60)⟩⟩,⟨⟨Z406,Z4316,(R Z7722 u64 64),Z406⟩,⟨(R u93 Z1492 93),(R Z5247 u79 79),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 (R u14 Z2339 14) 45),(R Z6484 u88 88),(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,⟨Z3260,Z7272,Z3260,Z3260⟩⟩,⟨⟨(R u16 (R u14 Z789 14) 16),Z4687,(R Z7804 u104 104),(R u16 (R u14 Z789 14) 16)⟩,⟨Z1725,Z5505,Z1725,Z1725⟩,⟨(R u113 Z2556 113),Z6640,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3540,Z7386,Z3540,Z3540⟩⟩,⟨⟨Z1120,Z4854,Z1120,Z1120⟩,⟨Z1956,Z6064,Z1956,Z1956⟩,⟨Z2784,(R Z7001 u104 104),Z2784,Z2784⟩,⟨Z3758,Z7546,Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3829,Z7578,(R u65 Z20 65)⟩,⟨Z1167,(R (R Z4924 u76 76) u79 79),Z1167,Z1167⟩,⟨(R (R u103 Z2026 103) u104 104),(R Z6122 u88 88),(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,⟨Z2835,Z7047,Z2835,Z2835⟩⟩,⟨⟨(R u14 Z255 14),(R Z4083 u76 76),(R Z7668 u88 88),(R u14 Z255 14)⟩,⟨Z1370,(R Z5017 u76 76),Z1370,Z1370⟩,⟨Z2255,Z6380,Z2255,Z2255⟩,⟨(R u60 Z3055 60),Z7179,(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨(R (R (R Z511 u76 76) u78 78) u106 106),(R Z4394 u106 106),Z7749,(R (R (R Z511 u76 76) u78 78) u106 106)⟩,⟨(R u93 Z1528 93),(R (R Z5278 u79 79) u106 106),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨Z2473,(R Z6540 u104 104),Z2473,Z2473⟩,⟨Z3319,Z7318,Z3319,Z3319⟩⟩,⟨⟨(R Z907 u20 20),(R Z4745 u76 76),Z7833,(R Z907 u20 20)⟩,⟨(R u103 Z1809 103),(R Z5633 u106 106),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u113 Z2613 113),Z6696,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3594,(R Z7502 u88 88),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3879,(R Z7606 u104 104),(R u1 Z42 1)⟩,⟨Z1211,(R Z4957 u76 76),Z1211,Z1211⟩,⟨(R u109 Z2122 109),Z6160,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2867,Z7091,Z2867,Z2867⟩⟩,⟨⟨(R Z298 u78 78),(R Z4119 u76 76),(R (R Z7686 u64 64) u88 88),(R Z298 u78 78)⟩,⟨Z1416,(R Z5045 u76 76),Z1416,Z1416⟩,⟨(R u45 Z2303 45),(R Z6420 u104 104),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7221,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u16 Z566 16),Z4519,(R Z7770 u104 104),(R u16 Z566 16)⟩,⟨(R u93 Z1580 93),Z5420,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2511 113),Z6576,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3427,(R Z7341 u88 88),Z3427,Z3427⟩⟩,⟨⟨Z979,(R Z4782 u79 79),Z979,Z979⟩,⟨Z1847,(R Z5736 u106 106),Z1847,Z1847⟩,⟨(R u49 Z2682 49),(R Z6947 u88 88),(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3647,Z7518,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3996,(R Z7634 u88 88),(R u1 Z100 1)⟩,⟨(R u93 Z1299 93),(R Z4977 u76 76),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2210,Z6224,Z2210,Z2210⟩,⟨(R u60 Z2958 60),Z7122,(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨(R u16 Z355 16),(R Z4234 u79 79),(R Z7705 u104 104),(R u16 Z355 16)⟩,⟨(R u29 Z1473 29),(R Z5220 u79 79),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2326 109),(R Z6458 u88 88),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3209,Z7252,Z3209,Z3209⟩⟩,⟨⟨(R u16 Z729 16),Z4608,(R Z7790 u64 64),(R u16 Z729 16)⟩,⟨(R (R Z1657 u80 80) u88 88),Z5463,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u49 Z2528 49),(R Z6610 u104 104),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3495,Z7364,Z3495,Z3495⟩⟩,⟨⟨(R u93 Z1082 93),Z4829,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1924,Z5871,Z1924,Z1924⟩,⟨Z2764,(R (R Z6981 u64 64) u88 88),Z2764,Z2764⟩,⟨Z3710,Z7534,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),(R (R Z4054 u76 76) u79 79),(R (R Z7651 u64 64) u88 88),(R u68 Z174 68)⟩,⟨Z1343,(R Z4997 u76 76),Z1343,Z1343⟩,⟨Z2238,Z6284,Z2238,Z2238⟩,⟨(R u60 Z3006 60),(R Z7145 u104 104),(R u60 Z3006 60),(R u60 Z3006 60)⟩⟩,⟨⟨(R u65 Z441 65),Z4330,(R Z7732 u64 64),(R u65 Z441 65)⟩,⟨(R u93 Z1496 93),(R Z5257 u79 79),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨Z2382,(R (R Z6492 u64 64) u88 88),Z2382,Z2382⟩,⟨Z3294,Z7280,Z3294,Z3294⟩⟩,⟨⟨(R u16 (R u14 Z793 14) 16),Z4702,(R Z7808 u104 104),(R u16 (R u14 Z793 14) 16)⟩,⟨Z1737,Z5526,Z1737,Z1737⟩,⟨Z2575,Z6654,Z2575,Z2575⟩,⟨Z3550,Z7393,Z3550,Z3550⟩⟩,⟨⟨Z1140,Z4859,Z1140,Z1140⟩,⟨Z1969,(R Z6072 u104 104),Z1969,Z1969⟩,⟨Z2796,(R Z7011 u104 104),Z2796,Z2796⟩,⟨Z3765,Z7550,Z3765,Z3765⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3859,Z7588,(R u65 Z24 65)⟩,⟨Z1191,(R (R Z4928 u76 76) u79 79),Z1191,Z1191⟩,⟨Z2043,Z6134,Z2043,Z2043⟩,⟨Z2844,(R Z7060 u104 104),Z2844,Z2844⟩⟩,⟨⟨Z270,(R (R Z4095 u76 76) u106 106),(R Z7674 u88 88),Z270⟩,⟨Z1384,(R Z5023 u76 76),Z1384,Z1384⟩,⟨(R u60 Z2259 60),Z6388,(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨(R u60 Z3062 60),(R Z7187 u64 64),(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨Z519,Z4422,(R Z7753 u64 64),Z519⟩,⟨(R u93 Z1535 93),(R Z5283 u79 79),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R (R Z2485 u80 80) u104 104),Z6548,(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,⟨Z3335,(R Z7324 u104 104),Z3335,Z3335⟩⟩,⟨⟨(R u84 Z923 84),(R Z4750 u76 76),(R Z7841 u64 64),(R u84 Z923 84)⟩,⟨Z1820,Z5646,Z1820,Z1820⟩,⟨(R u113 Z2617 113),(R Z6708 u64 64),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3616,(R Z7506 u88 88),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3883,(R (R Z7611 u64 64) u104 104),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1221,(R Z4962 u76 76),Z1221,Z1221⟩,⟨Z2151,Z6178,Z2151,Z2151⟩,⟨(R (R Z2889 u88 88) u104 104),(R Z7095 u88 88),(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨(R Z323 u39 39),(R Z4202 u79 79),Z7690,(R Z323 u39 39)⟩,⟨Z1425,(R Z5050 u76 76),Z1425,Z1425⟩,⟨(R u109 Z2314 109),Z6428,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3158,(R Z7231 u88 88),Z3158,Z3158⟩⟩,⟨⟨(R u16 Z572 16),Z4547,(R (R Z7775 u64 64) u104 104),(R u16 Z572 16)⟩,⟨(R u93 Z1592 93),Z5429,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2515 113),Z6584,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3454,Z7346,Z3454,Z3454⟩⟩,⟨⟨(R u84 (R u68 Z1025 68) 84),Z4801,(R u84 (R u68 Z1025 68) 84),(R u84 (R u68 Z1025 68) 84)⟩,⟨(R u68 Z1854 68),(R Z5772 u106 106),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u113 Z2719 113),(R Z6951 u104 104),(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3654,Z7522,Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4013,(R Z7638 u88 88),(R u1 Z104 1)⟩,⟨Z1315,(R Z4981 u76 76),Z1315,Z1315⟩,⟨Z2218,(R Z6248 u88 88),Z2218,Z2218⟩,⟨Z2979,(R Z7129 u104 104),Z2979,Z2979⟩⟩,⟨⟨(R u16 Z362 16),(R Z4239 u79 79),(R Z7709 u104 104),(R u16 Z362 16)⟩,⟨(R u93 Z1484 93),(R Z5230 u79 79),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2331 45),(R Z6466 u88 88),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R Z3234 u64 64),(R Z7257 u104 104),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u16 (R u14 Z780 14) 16),Z4620,(R Z7796 u64 64),(R u16 (R u14 Z780 14) 16)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5474 u106 106),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2532 49),(R Z6618 u104 104),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3501,(R Z7371 u104 104),Z3501,Z3501⟩⟩,⟨⟨Z1096,Z4838,Z1096,Z1096⟩,⟨Z1940,Z6048,Z1940,Z1940⟩,⟨Z2775,Z6990,Z2775,Z2775⟩,⟨Z3718,(R Z7538 u64 64),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u84 (R u68 Z183 68) 84),(R Z4064 u76 76),(R Z7655 u88 88),(R u84 (R u68 Z183 68) 84)⟩,⟨Z1353,(R Z5002 u76 76),Z1353,Z1353⟩,⟨Z2242,Z6352,Z2242,Z2242⟩,⟨Z3038,(R Z7149 u104 104),Z3038,Z3038⟩⟩,⟨⟨Z459,(R Z4342 u106 106),Z7736,Z459⟩,⟨Z1500,(R Z5262 u79 79),Z1500,Z1500⟩,⟨(R u45 Z2395 45),(R Z6502 u104 104),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3304,Z7285,Z3304,Z3304⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4718,(R Z7812 u104 104),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1761,Z5547,Z1761,Z1761⟩,⟨(R u49 Z2579 49),Z6664,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3569,(R Z7489 u88 88),Z3569,Z3569⟩⟩,⟨⟨(R Z1144 u88 88),Z4871,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R Z1973 u104 104),Z6084,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u103 Z2816 103),Z7016,(R u103 Z2816 103),(R u103 Z2816 103)⟩,⟨Z3795,Z7554,Z3795,Z3795⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3866,Z7592,(R u65 Z28 65)⟩,⟨(R Z1197 u88 88),(R (R Z4933 u76 76) u79 79),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2049,Z6142,Z2049,Z2049⟩,⟨Z2852,Z7082,Z2852,Z2852⟩⟩,⟨⟨Z285,(R Z4103 u76 76),(R Z7678 u88 88),Z285⟩,⟨Z1396,(R Z5028 u76 76),Z1396,Z1396⟩,⟨(R (R (R Z2291 u76 76) u106 106) u124 124),(R Z6400 u64 64),(R (R (R Z2291 u76 76) u106 106) u124 124),(R (R (R Z2291 u76 76) u106 106) u124 124)⟩,⟨(R u60 Z3072 60),Z7206,(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨Z536,Z4454,(R Z7758 u64 64),Z536⟩,⟨(R u29 Z1556 29),(R (R Z5294 u79 79) u106 106),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2491 49),Z6556,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3373,(R Z7332 u88 88),Z3373,Z3373⟩⟩,⟨⟨Z934,(R Z4772 u79 79),(R Z7847 u64 64),Z934⟩,⟨Z1826,(R Z5689 u106 106),Z1826,Z1826⟩,⟨(R Z2651 u20 20),(R Z6893 u104 104),(R Z2651 u20 20),(R Z2651 u20 20)⟩,⟨Z3632,(R Z7510 u88 88),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z3973 u76 76),Z7621,(R u65 Z66 65)⟩,⟨(R Z1226 u20 20),(R Z4967 u76 76),(R Z1226 u20 20),(R Z1226 u20 20)⟩,⟨Z2159,Z6192,Z2159,Z2159⟩,⟨Z2893,(R (R Z7110 u88 88) u104 104),Z2893,Z2893⟩⟩,⟨⟨(R u103 Z330 103),(R Z4212 u79 79),Z7694,(R u103 Z330 103)⟩,⟨(R Z1434 u20 20),(R Z5208 u79 79),(R Z1434 u20 20),(R Z1434 u20 20)⟩,⟨(R u109 Z2318 109),Z6438,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R Z3182 u64 64),Z7243,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z581,(R Z4563 u106 106),Z7779,Z581⟩,⟨(R u16 Z1623 16),Z5439,(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u113 Z2519 113),Z6594,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3462,(R Z7354 u104 104),Z3462,Z3462⟩⟩,⟨⟨(R u84 (R u68 Z1035 68) 84),Z4808,(R u84 (R u68 Z1035 68) 84),(R u84 (R u68 Z1035 68) 84)⟩,⟨(R u68 Z1864 68),Z5806,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2746,(R Z6971 u88 88),Z2746,Z2746⟩,⟨Z3675,Z7526,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z4028,(R Z7643 u88 88),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1323,(R Z4987 u76 76),Z1323,Z1323⟩,⟨Z2223,Z6260,Z2223,Z2223⟩,⟨(R (R Z2995 u106 106) u124 124),Z7133,(R (R Z2995 u106 106) u124 124),(R (R Z2995 u106 106) u124 124)⟩⟩,⟨⟨Z369,(R Z4248 u79 79),Z7713,Z369⟩,⟨(R u93 Z1488 93),(R (R Z5240 u79 79) u106 106),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2335 45),(R Z6474 u88 88),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3245,(R Z7266 u104 104),Z3245,Z3245⟩⟩,⟨⟨(R u16 Z784 16),(R Z4667 u106 106),(R Z7800 u104 104),(R u16 Z784 16)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5489 u106 106),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2552 113),(R (R Z6628 u64 64) u104 104),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3527,Z7377,Z3527,Z3527⟩⟩,⟨⟨Z1111,Z4848,Z1111,Z1111⟩,⟨Z1947,(R Z6056 u88 88),Z1947,Z1947⟩,⟨Z2780,Z6994,Z2780,Z2780⟩,⟨Z3735,(R Z7542 u104 104),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z4071 u76 76),(R (R Z7660 u88 88) u104 104),(R u1 Z195 1)⟩,⟨Z1357,(R Z5007 u76 76),Z1357,Z1357⟩,⟨Z2246,Z6362,Z2246,Z2246⟩,⟨Z3045,Z7155,Z3045,Z3045⟩⟩,⟨⟨Z475,Z4362,(R Z7741 u104 104),Z475⟩,⟨(R u29 Z1504 29),(R Z5267 u79 79),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2411 109),Z6516,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨(R Z3311 u124 124),(R Z7308 u88 88),(R Z3311 u124 124),(R Z3311 u124 124)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4736 u76 76),Z7818,(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1786 u39 39),Z5593,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u49 Z2589 49),(R Z6672 u64 64),(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3575,(R Z7493 u104 104),Z3575,Z3575⟩⟩,⟨⟨Z1148,(R Z4883 u106 106),Z1148,Z1148⟩,⟨(R u103 Z2015 103),Z6092,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R u103 Z2823 103),Z7024,(R u103 Z2823 103),(R u103 Z2823 103)⟩,⟨Z3813,Z7559,Z3813,Z3813⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3826,(R Z7575 u88 88),(R u1 Z12 1)⟩,⟨Z1158,Z4903,Z1158,Z1158⟩,⟨(R u103 Z2023 103),Z6116,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨Z2831,(R Z7035 u64 64),Z2831,Z2831⟩⟩,⟨⟨(R u65 Z233 65),(R Z4079 u76 76),(R (R Z7665 u88 88) u104 104),(R u65 Z233 65)⟩,⟨Z1364,(R (R Z5014 u76 76) u106 106),Z1364,Z1364⟩,⟨Z2251,(R Z6372 u104 104),Z2251,Z2251⟩,⟨(R Z3050 u124 124),(R Z7169 u64 64),(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨(R (R (R Z508 u76 76) u78 78) u106 106),Z4378,(R Z7746 u104 104),(R (R (R Z508 u76 76) u78 78) u106 106)⟩,⟨(R u29 Z1509 29),(R Z5273 u79 79),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u16 Z2453 16),Z6534,(R u16 Z2453 16),(R u16 Z2453 16)⟩,⟨(R Z3316 u124 124),Z7313,(R Z3316 u124 124),(R Z3316 u124 124)⟩⟩,⟨⟨(R Z904 u20 20),(R Z4741 u76 76),Z7830,(R Z904 u20 20)⟩,⟨(R u103 Z1798 103),(R Z5618 u106 106),(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u113 Z2604 113),Z6684,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3589,Z7499,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3876,Z7600,(R u65 Z34 65)⟩,⟨Z1205,(R Z4954 u76 76),Z1205,Z1205⟩,⟨Z2056,Z6152,Z2056,Z2056⟩,⟨(R Z2864 u64 64),(R Z7087 u104 104),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R Z295 u78 78),(R Z4115 u76 76),(R Z7683 u88 88),(R Z295 u78 78)⟩,⟨Z1410,(R (R Z5041 u76 76) u106 106),Z1410,Z1410⟩,⟨(R u45 Z2298 45),Z6412,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R (R u60 Z3078 60) u64 64),Z7212,(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨(R (R Z561 u76 76) u79 79),Z4506,(R Z7767 u64 64),(R (R Z561 u76 76) u79 79)⟩,⟨(R u29 Z1567 29),(R Z5305 u79 79),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2508 113),(R Z6570 u104 104),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3390,(R Z7338 u88 88),Z3390,Z3390⟩⟩,⟨⟨(R Z959 u20 20),(R Z4778 u79 79),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1839,Z5704,Z1839,Z1839⟩,⟨(R u84 Z2673 84),Z6922,(R u84 Z2673 84),(R u84 Z2673 84)⟩,⟨Z3642,Z7515,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3990,Z7630,(R u65 Z71 65)⟩,⟨(R u93 Z1286 93),(R Z4973 u76 76),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2198,Z6212,Z2198,Z2198⟩,⟨(R u113 Z2939 113),Z7118,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u103 Z345 103),(R (R Z4227 u79 79) u106 106),Z7699,(R u103 Z345 103)⟩,⟨(R (R Z1462 u76 76) u124 124),(R (R Z5215 u79 79) u106 106),(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,⟨(R u109 Z2323 109),(R Z6452 u88 88),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3206,(R Z7249 u104 104),Z3206,Z3206⟩⟩,⟨⟨(R u16 (R u14 Z682 14) 16),(R Z4595 u106 106),(R Z7786 u64 64),(R u16 (R u14 Z682 14) 16)⟩,⟨(R Z1654 u88 88),(R Z5457 u106 106),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u49 Z2525 49),(R Z6604 u104 104),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3488,Z7360,Z3488,Z3488⟩⟩,⟨⟨(R u93 Z1070 93),Z4817,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u109 Z1906 109),(R Z5845 u106 106),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2754,(R Z6976 u88 88),Z2754,Z2754⟩,⟨Z3694,(R Z7531 u104 104),Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4044,(R Z7648 u88 88),(R u65 Z129 65)⟩,⟨Z1337,(R Z4993 u76 76),Z1337,Z1337⟩,⟨Z2235,Z6272,Z2235,Z2235⟩,⟨(R u60 Z3003 60),Z7139,(R u60 Z3003 60),(R u60 Z3003 60)⟩⟩,⟨⟨(R u1 Z408 1),Z4318,Z7724,(R u1 Z408 1)⟩,⟨(R u93 Z1493 93),(R Z5248 u79 79),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2357 109),(R Z6486 u88 88),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3261,Z7273,Z3261,Z3261⟩⟩,⟨⟨(R u16 (R u14 Z790 14) 16),Z4691,(R Z7805 u104 104),(R u16 (R u14 Z790 14) 16)⟩,⟨Z1733,Z5508,Z1733,Z1733⟩,⟨(R u113 Z2557 113),Z6644,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3545,(R Z7387 u64 64),Z3545,Z3545⟩⟩,⟨⟨Z1128,Z4855,Z1128,Z1128⟩,⟨Z1957,Z6066,Z1957,Z1957⟩,⟨Z2785,Z7004,Z2785,Z2785⟩,⟨Z3759,Z7547,Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3830,(R Z7580 u104 104),(R u65 Z21 65)⟩,⟨Z1170,(R (R Z4925 u76 76) u79 79),Z1170,Z1170⟩,⟨(R (R u103 Z2027 103) u104 104),Z6128,(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨Z2840,Z7054,Z2840,Z2840⟩⟩,⟨⟨(R u14 Z261 14),(R Z4084 u76 76),(R Z7670 u88 88),(R u14 Z261 14)⟩,⟨Z1380,(R Z5019 u76 76),Z1380,Z1380⟩,⟨(R u60 Z2256 60),Z6382,(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨(R u60 Z3056 60),(R Z7180 u104 104),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨Z512,Z4402,Z7750,Z512⟩,⟨(R u93 Z1530 93),(R Z5279 u79 79),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R Z2482 u104 104),Z6542,(R Z2482 u104 104),(R Z2482 u104 104)⟩,⟨Z3322,(R Z7319 u64 64),Z3322,Z3322⟩⟩,⟨⟨(R u84 Z920 84),(R Z4746 u76 76),Z7835,(R u84 Z920 84)⟩,⟨Z1815,(R Z5636 u106 106),Z1815,Z1815⟩,⟨(R u113 Z2614 113),(R Z6700 u64 64),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3596,(R Z7503 u88 88),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3880,(R Z7607 u104 104),(R u1 Z43 1)⟩,⟨Z1215,(R (R Z4959 u76 76) u106 106),Z1215,Z1215⟩,⟨(R u109 Z2128 109),Z6164,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2868,Z7092,Z2868,Z2868⟩⟩,⟨⟨(R Z299 u78 78),(R Z4194 u79 79),(R (R Z7687 u64 64) u88 88),(R Z299 u78 78)⟩,⟨(R u60 Z1417 60),(R Z5046 u76 76),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u45 Z2306 45),Z6422,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z7227 u88 88),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z568,(R Z4527 u106 106),(R Z7771 u104 104),Z568⟩,⟨(R u93 Z1581 93),Z5421,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2512 113),Z6578,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3434,(R (R Z7342 u64 64) u88 88),Z3434,Z3434⟩⟩,⟨⟨Z988,(R Z4783 u79 79),Z988,Z988⟩,⟨(R u68 Z1848 68),Z5745,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u113 Z2708 113),Z6948,(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3649,Z7519,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3998,(R (R Z7635 u88 88) u104 104),(R u1 Z101 1)⟩,⟨Z1307,(R Z4978 u76 76),Z1307,Z1307⟩,⟨Z2211,Z6238,Z2211,Z2211⟩,⟨(R u60 Z2959 60),Z7123,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨Z356,(R Z4235 u79 79),(R Z7706 u104 104),Z356⟩,⟨(R u29 Z1474 29),(R Z5224 u79 79),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2328 109),(R Z6460 u88 88),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3211,Z7254,Z3211,Z3211⟩⟩,⟨⟨(R Z750 u13 13),Z4614,(R Z7793 u64 64),(R Z750 u13 13)⟩,⟨(R (R Z1658 u80 80) u88 88),Z5464,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u49 Z2529 49),(R Z6612 u104 104),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3496,Z7368,Z3496,Z3496⟩⟩,⟨⟨(R u93 Z1083 93),(R Z4831 u106 106),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1930,Z6030,Z1930,Z1930⟩,⟨Z2770,Z6982,Z2770,Z2770⟩,⟨Z3712,Z7535,Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u84 (R u68 Z177 68) 84),(R (R Z4055 u76 76) u79 79),(R (R Z7652 u88 88) u104 104),(R u84 (R u68 Z177 68) 84)⟩,⟨Z1348,(R Z4998 u76 76),Z1348,Z1348⟩,⟨Z2239,Z6288,Z2239,Z2239⟩,⟨(R u60 Z3009 60),(R Z7146 u104 104),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨(R u65 Z446 65),Z4332,(R Z7733 u104 104),(R u65 Z446 65)⟩,⟨(R u93 Z1497 93),(R Z5258 u79 79),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2383 45),Z6494,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3298,Z7281,Z3298,Z3298⟩⟩,⟨⟨(R u16 Z794 16),Z4706,(R Z7809 u104 104),(R u16 Z794 16)⟩,⟨Z1750,Z5527,Z1750,Z1750⟩,⟨(R u49 Z2576 49),Z6656,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3563,(R Z7394 u64 64),Z3563,Z3563⟩⟩,⟨⟨Z1141,Z4862,Z1141,Z1141⟩,⟨Z1970,Z6078,Z1970,Z1970⟩,⟨Z2809,(R Z7012 u104 104),Z2809,Z2809⟩,⟨Z3767,(R Z7551 u64 64),Z3767,Z3767⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3860,(R Z7589 u104 104),(R u65 Z25 65)⟩,⟨Z1193,(R (R (R Z4930 u76 76) u79 79) u106 106),Z1193,Z1193⟩,⟨Z2044,Z6136,Z2044,Z2044⟩,⟨Z2846,Z7064,Z2846,Z2846⟩⟩,⟨⟨Z276,(R (R Z4096 u76 76) u106 106),(R Z7675 u88 88),Z276⟩,⟨Z1385,(R Z5024 u76 76),Z1385,Z1385⟩,⟨(R u60 Z2261 60),Z6390,(R u60 Z2261 60),(R u60 Z2261 60)⟩,⟨(R u60 Z3066 60),Z7202,(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨Z522,(R Z4442 u106 106),Z7754,Z522⟩,⟨Z1553,(R Z5284 u79 79),Z1553,Z1553⟩,⟨(R (R Z2486 u80 80) u104 104),Z6550,(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩,⟨Z3337,Z7328,Z3337,Z3337⟩⟩,⟨⟨(R u84 Z924 84),(R Z4769 u79 79),(R Z7842 u64 64),(R u84 Z924 84)⟩,⟨Z1821,Z5648,Z1821,Z1821⟩,⟨Z2628,(R Z6712 u64 64),Z2628,Z2628⟩,⟨Z3617,(R Z7507 u88 88),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3884,Z7612,(R u68 (R u65 Z63 65) 68)⟩,⟨(R Z1222 u20 20),(R Z4964 u76 76),(R Z1222 u20 20),(R Z1222 u20 20)⟩,⟨Z2156,Z6180,Z2156,Z2156⟩,⟨(R (R Z2890 u88 88) u104 104),Z7097,(R (R Z2890 u88 88) u104 104),(R (R Z2890 u88 88) u104 104)⟩⟩,⟨⟨(R Z324 u39 39),(R Z4206 u79 79),Z7691,(R Z324 u39 39)⟩,⟨(R u60 Z1426 60),(R Z5052 u76 76),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u109 Z2315 109),Z6430,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R Z3179 u64 64),(R Z7232 u88 88),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z575,Z4551,Z7776,Z575⟩,⟨(R u93 Z1594 93),Z5432,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2516 113),Z6588,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3456,Z7348,Z3456,Z3456⟩⟩,⟨⟨(R u84 (R u68 Z1029 68) 84),Z4802,(R u84 (R u68 Z1029 68) 84),(R u84 (R u68 Z1029 68) 84)⟩,⟨Z1858,Z5774,Z1858,Z1858⟩,⟨Z2731,Z6952,Z2731,Z2731⟩,⟨Z3656,(R Z7523 u104 104),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z4014,(R Z7639 u88 88),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1316,(R Z4982 u76 76),Z1316,Z1316⟩,⟨Z2219,Z6252,Z2219,Z2219⟩,⟨Z2990,Z7130,Z2990,Z2990⟩⟩,⟨⟨Z363,(R Z4240 u79 79),(R Z7710 u104 104),Z363⟩,⟨(R u93 Z1485 93),(R Z5231 u79 79),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2332 45),(R Z6468 u88 88),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R Z3235 u64 64),Z7259,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u16 (R u14 Z781 14) 16),(R Z4651 u106 106),(R Z7797 u104 104),(R u16 (R u14 Z781 14) 16)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5477,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2549 113),(R Z6620 u104 104),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3503,(R Z7372 u104 104),Z3503,Z3503⟩⟩,⟨⟨Z1101,Z4840,Z1101,Z1101⟩,⟨Z1943,Z6050,Z1943,Z1943⟩,⟨Z2776,(R Z6991 u64 64),Z2776,Z2776⟩,⟨Z3719,(R Z7539 u104 104),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u84 (R u68 Z186 68) 84),(R Z4065 u76 76),(R Z7657 u88 88),(R u84 (R u68 Z186 68) 84)⟩,⟨Z1354,(R Z5003 u76 76),Z1354,Z1354⟩,⟨Z2243,(R Z6354 u88 88),Z2243,Z2243⟩,⟨Z3041,(R Z7150 u104 104),Z3041,Z3041⟩⟩,⟨⟨(R u14 Z465 14),Z4350,Z7737,(R u14 Z465 14)⟩,⟨(R u29 Z1501 29),(R Z5263 u79 79),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2398 45),(R Z6504 u104 104),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3305,(R Z7286 u64 64),Z3305,Z3305⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4719,(R Z7813 u104 104),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1762 u106 106),Z5555,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u49 Z2586 49),Z6666,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3570,Z7490,Z3570,Z3570⟩⟩,⟨⟨(R Z1145 u88 88),Z4872,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R Z1974 u104 104),Z6086,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u103 Z2819 103),Z7017,(R u103 Z2819 103),(R u103 Z2819 103)⟩,⟨Z3799,Z7555,Z3799,Z3799⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3868,Z7594,(R u65 Z29 65)⟩,⟨(R Z1198 u88 88),(R (R Z4935 u76 76) u79 79),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R Z2051 u39 39),Z6144,(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨Z2853,(R Z7083 u88 88),Z2853,Z2853⟩⟩,⟨⟨Z286,(R Z4104 u76 76),(R Z7679 u88 88),Z286⟩,⟨Z1406,(R (R Z5036 u76 76) u106 106),Z1406,Z1406⟩,⟨(R (R (R Z2292 u76 76) u106 106) u124 124),(R Z6402 u88 88),(R (R (R Z2292 u76 76) u106 106) u124 124),(R (R (R Z2292 u76 76) u106 106) u124 124)⟩,⟨(R (R u60 Z3073 60) u64 64),(R Z7207 u104 104),(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩,⟨⟨Z554,Z4462,Z7760,Z554⟩,⟨(R u29 Z1557 29),(R (R Z5296 u79 79) u106 106),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2495 49),Z6560,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3375,(R Z7333 u88 88),Z3375,Z3375⟩⟩,⟨⟨Z936,(R Z4773 u79 79),(R Z7848 u64 64),Z936⟩,⟨Z1829,(R Z5691 u106 106),Z1829,Z1829⟩,⟨(R u84 Z2661 84),Z6901,(R u84 Z2661 84),(R u84 Z2661 84)⟩,⟨Z3633,(R (R Z7511 u64 64) u88 88),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z3974 u76 76),(R Z7622 u64 64),(R u65 Z67 65)⟩,⟨(R Z1227 u20 20),(R Z4968 u76 76),(R Z1227 u20 20),(R Z1227 u20 20)⟩,⟨Z2160,Z6194,Z2160,Z2160⟩,⟨(R u113 Z2921 113),(R Z7112 u88 88),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z332,(R Z4213 u79 79),Z7695,Z332⟩,⟨Z1440,(R Z5209 u79 79),Z1440,Z1440⟩,⟨(R u109 Z2319 109),Z6440,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3183,Z7245,Z3183,Z3183⟩⟩,⟨⟨(R u16 Z584 16),Z4567,(R Z7781 u64 64),(R u16 Z584 16)⟩,⟨(R Z1628 u64 64),Z5441,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u113 Z2521 113),Z6596,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3465,Z7355,Z3465,Z3465⟩⟩,⟨⟨(R (R u84 Z1037 84) u88 88),Z4809,(R (R u84 Z1037 84) u88 88),(R (R u84 Z1037 84) u88 88)⟩,⟨(R Z1865 u104 104),Z5809,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨Z2748,(R Z6972 u88 88),Z2748,Z2748⟩,⟨Z3677,Z7527,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4030,(R (R Z7644 u88 88) u104 104),(R u65 Z125 65)⟩,⟨Z1327,(R Z4989 u76 76),Z1327,Z1327⟩,⟨Z2224,(R Z6262 u104 104),Z2224,Z2224⟩,⟨(R (R Z2996 u106 106) u124 124),Z7134,(R (R Z2996 u106 106) u124 124),(R (R Z2996 u106 106) u124 124)⟩⟩,⟨⟨(R u16 Z373 16),(R Z4250 u79 79),Z7716,(R u16 Z373 16)⟩,⟨(R u93 Z1489 93),(R Z5242 u79 79),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 (R u14 Z2336 14) 45),(R Z6476 u88 88),(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,⟨Z3246,(R Z7267 u104 104),Z3246,Z3246⟩⟩,⟨⟨(R u16 Z785 16),(R Z4670 u106 106),(R Z7801 u104 104),(R u16 Z785 16)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5490 u106 106),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2553 113),Z6630,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3528,Z7378,Z3528,Z3528⟩⟩,⟨⟨Z1114,Z4849,Z1114,Z1114⟩,⟨Z1948,Z6058,Z1948,Z1948⟩,⟨Z2781,Z6996,Z2781,Z2781⟩,⟨Z3737,(R Z7543 u104 104),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z4074 u76 76),(R (R Z7661 u88 88) u104 104),(R u65 Z221 65)⟩,⟨Z1358,(R Z5008 u76 76),Z1358,Z1358⟩,⟨Z2247,Z6364,Z2247,Z2247⟩,⟨(R Z3046 u124 124),Z7160,(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨(R u14 Z478 14),Z4366,(R Z7742 u104 104),(R u14 Z478 14)⟩,⟨(R u29 Z1505 29),(R Z5268 u79 79),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6520,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨(R Z3312 u124 124),Z7309,(R Z3312 u124 124),(R Z3312 u124 124)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4737 u76 76),Z7820,(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1788 u39 39),Z5599,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u49 Z2590 49),Z6674,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3581,Z7494,Z3581,Z3581⟩⟩,⟨⟨Z1149,(R Z4887 u106 106),Z1149,Z1149⟩,⟨(R u103 Z2016 103),Z6094,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u103 Z2827 103),Z7025,(R u103 Z2827 103),(R u103 Z2827 103)⟩,⟨Z3818,(R Z7565 u64 64),Z3818,Z3818⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33609 ok33609)
