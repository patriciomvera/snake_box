import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1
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
private def s19985 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 918829992434565166) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 57727112241161) (lf 774706002963824670) (lf 57727112241161) (lf 57727112241161)) (node (lf 5839167571) (lf 135253218738246) (lf 5839167571) (lf 5839167571)) (lf 1711431637323710524)) (node (node (lf 110512261177481) (lf 702640712344371216) (lf 110512261177481) (lf 110512261177481)) (node (lf 93091568025198314593337364) (lf 7527172396562072010796) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 778333) (lf 9003074076237361938520) (lf 778333) (lf 778333)) (lf 3309875)) (node (node (lf 9731940489) (lf 7084252369413516525592) (lf 9731940489) (lf 9731940489)) (node (lf 532541) (lf 8265105220901695832128) (lf 532541) (lf 532541)) (lf 1990851) (lf 3252619)) (node (node (lf 119307280490633) (lf 6346391615862070296604) (lf 119307280490633) (lf 119307280490633)) (node (lf 57730333745221) (lf 7969885229540465754124) (lf 57730333745221) (lf 57730333745221)) (lf 7584211051) (lf 774708756574732316))) (node (node (node (lf 1409359877) (lf 105564055699520) (lf 1409359877) (lf 1409359877)) (node (lf 11611234443) (lf 7379562407478526738462) (lf 11611234443) (lf 11611234443)) (node (lf 48934106488855) (lf 101166210285606) (lf 48934106488855) (lf 48934106488855)) (lf 3318163)) (node (node (lf 42334217805837) (lf 7527028265980833103888) (lf 42334217805837) (lf 42334217805837)) (node (lf 12819308711) (lf 8264952088618760306734) (lf 12819308711) (lf 12819308711)) (lf 6510321741) (lf 3195205)) (node (node (lf 46732801187861) (lf 8264852997332330070040) (lf 46732801187861) (lf 46732801187861)) (node (lf 532543) (lf 1080981565829988436) (lf 532543) (lf 532543)) (lf 16443547845) (lf 3408255)) (node (node (lf 120958896808076) (lf 6420241642551826022428) (lf 120958896808076) (lf 120958896808076)) (node (lf 128107668906121) (lf 118757188632596) (lf 128107668906121) (lf 128107668906121)) (lf 132507192107241) (lf 85767544659996))) (node (node (node (lf 13221666949) (lf 112161125466188) (lf 13221666949) (lf 13221666949)) (node (lf 1062952877763674252) (lf 8855401012569777553438) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 9076770979996205891734) (lf 118760409858116) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3277077)) (node (node (lf 6346382602072256233604) (lf 7895990169053459496976) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 3825639449) (lf 8855401021365870575662) (lf 3825639449) (lf 3825639449)) (lf 6510338079) (lf 3473749)) (node (node (lf 17044108140563) (lf 7527055291976643887128) (lf 17044108140563) (lf 17044108140563)) (node (lf 175926223011896) (lf 118756383326216) (lf 175926223011896) (lf 175926223011896)) (lf 1908841) (lf 918841536031588368)) (node (node (lf 1368227) (lf 7084360458003596869660) (lf 1368227) (lf 1368227)) (node (lf 15906480325) (lf 9076536757075279380502) (lf 15906480325) (lf 15906480325)) (lf 958549) (lf 900827138461597726))) (node (node (node (lf 13356032135) (lf 6346364587667236257808) (lf 13356032135) (lf 13356032135)) (node (lf 8781505959233624260750) (lf 8855446054063609479208) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 5973385289) (lf 9002983986652628320312) (lf 5973385289) (lf 5973385289)) (lf 3473695)) (node (node (lf 96217938911371) (lf 8265042144118633463824) (lf 96217938911371) (lf 96217938911371)) (node (lf 499755) (lf 1080962874132299828) (lf 499755) (lf 499755)) (lf 1843423) (lf 3490145)) (node (node (lf 14429642887) (lf 8265006119719660945432) (lf 14429642887) (lf 14429642887)) (node (lf 918844288368394372) (lf 101164465455116) (lf 918844288368394372) (lf 918844288368394372)) (lf 7315742797) (lf 864774695835664408)) (node (node (lf 8412526037914533249156) (lf 918820091528314908) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1974477) (lf 1769560) (lf 1974477) (lf 1974477)) (lf 7986913369) (lf 92369916166184)))) (node (node (node (node (lf 1335429) (lf 918833290969448500) (lf 1335429) (lf 1335429)) (node (lf 10920940896786378440712) (lf 7084333437505344225310) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 64327403610181) (lf 134155988795496) (lf 64327403610181) (lf 64327403610181)) (lf 16175079617)) (node (node (lf 7379454313395251101828) (lf 6198817656675055681552) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 103916265447589) (lf 918828887621337132) (lf 103916265447589) (lf 103916265447589)) (lf 778315) (lf 3359035)) (node (node (lf 3422740499) (lf 7895909108658213191704) (lf 3422740499) (lf 3422740499)) (node (lf 4094009373) (lf 8265060189303468556360) (lf 4094009373) (lf 4094009373)) (lf 7047258149) (lf 3449251)) (node (node (lf 972878684850667668) (lf 7379409283991684235292) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 12101532535098123534404) (lf 9002983962463372509196) (lf 12101532535098123534404) (lf 12101532535098123534404)) (lf 7449927727) (lf 810737553593761820))) (node (node (node (lf 2483134469) (lf 1080969471201927232) (lf 2483134469) (lf 2483134469)) (node (lf 1417261) (lf 8265006123018195828766) (lf 1417261) (lf 1417261)) (node (lf 103366625961301253300994070) (lf 127554489745446) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 3514795)) (node (node (lf 95118293049483) (lf 7084324422609508073488) (lf 95118293049483) (lf 95118293049483)) (node (lf 855785096216887446) (lf 864786791604420654) (lf 855785096216887446) (lf 855785096216887446)) (lf 761941) (lf 3408201)) (node (node (lf 99516071190675) (lf 7895963151853741735960) (lf 99516071190675) (lf 99516071190675)) (node (lf 1581247) (lf 81372987424776) (lf 1581247) (lf 1581247)) (lf 7986864231) (lf 3539327)) (node (node (lf 1288081174635470870) (lf 7527046286976412385308) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 13758980235) (lf 8707691946493453205524) (lf 13758980235) (lf 13758980235)) (lf 16175177961) (lf 963877533110681628))) (node (node (node (lf 1543626759) (lf 963882481382768716) (lf 1543626759) (lf 1543626759)) (node (lf 61026049810447) (lf 7379481348182792060968) (lf 61026049810447) (lf 61026049810447)) (node (lf 53332287348821) (lf 118760544075846) (lf 53332287348821) (lf 53332287348821)) (lf 3408153)) (node (node (lf 7527046286980976582788) (lf 7527082309176361648144) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 3825541145) (lf 7896071253637961613364) (lf 3825541145) (lf 3825541145)) (lf 15101321431) (lf 3424599)) (node (node (lf 10268893331) (lf 8855220865286147522584) (lf 10268893331) (lf 10268893331)) (node (lf 565315) (lf 134149546344456) (lf 565315) (lf 565315)) (lf 7047028777) (lf 1080943082922860560)) (node (node (lf 29140078370853) (lf 7896017197248293535772) (lf 29140078370853) (lf 29140078370853)) (node (lf 15906480269) (lf 91270471270436) (lf 15906480269) (lf 15906480269)) (lf 7852433461) (lf 89620801552414))) (node (node (node (lf 40133852274697) (lf 7526956208386795044880) (lf 40133852274697) (lf 40133852274697)) (node (lf 12148170899) (lf 783720898799976492) (lf 12148170899) (lf 12148170899)) (node (lf 53332287234073) (lf 9003074058645175894072) (lf 53332287234073) (lf 53332287234073)) (lf 3195173)) (node (node (lf 10671480967) (lf 8265060158517142978576) (lf 10671480967) (lf 10671480967)) (node (lf 1414164371881738282) (lf 7527172407557188288576) (lf 1414164371881738282) (lf 1414164371881738282)) (lf 1892581) (lf 3228003)) (node (node (lf 31337759285257) (lf 8265042148516679974936) (lf 31337759285257) (lf 31337759285257)) (node (lf 98531217821732469624815622) (lf 134149814779916) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 7584194605) (lf 918817891968114712)) (node (node (lf 10847144904496058220550) (lf 1080949679992766492) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 1646737) (lf 1998964) (lf 1646737) (lf 1646737)) (lf 7986683961) (lf 810742501865848876)))) (node (node (node (node (lf 1335431) (lf 963869287243235380) (lf 1335431) (lf 1335431)) (node (lf 128105521160357) (lf 7895990176750040891422) (lf 128105521160357) (lf 128105521160357)) (node (lf 102762974726248130400632900) (lf 101166076067876) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 16107962560)) (node (node (lf 9597722763) (lf 7084261372214724771856) (lf 9597722763) (lf 9597722763)) (node (lf 9002857885867424759972) (lf 963864884029325356) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 1810643) (lf 3375425)) (node (node (lf 14161207443) (lf 6346391613663047041048) (lf 14161207443) (lf 14161207443)) (node (lf 12953559213) (lf 8265105225299742343240) (lf 12953559213) (lf 12953559213)) (lf 6778560549) (lf 3391869)) (node (node (lf 1279055281468375052) (lf 8855148809891132719132) (lf 1279055281468375052) (lf 1279055281468375052)) (node (lf 128106595147973) (lf 1163278) (lf 128106595147973) (lf 128106595147973)) (lf 16175194287) (lf 900809546141335580))) (node (node (node (lf 9463472261) (lf 109956800512067) (lf 9463472261) (lf 9463472261)) (node (lf 11068532857727317475340) (lf 8265042151815214858270) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 122610110881991) (lf 9076770953051996094502) (lf 122610110881991) (lf 122610110881991)) (lf 3293449)) (node (node (lf 112709673787525) (lf 7895981161854204739600) (lf 112709673787525) (lf 112709673787525)) (node (lf 1107989974287171734) (lf 900815588623450158) (lf 1107989974287171734) (lf 1107989974287171734)) (lf 761885) (lf 3391821)) (node (node (lf 99516339626117) (lf 7084324427007554584600) (lf 99516339626117) (lf 99516339626117)) (node (lf 1564831) (lf 101164197019656) (lf 1564831) (lf 1564831)) (lf 6912794663) (lf 711647910458277904)) (node (node (lf 122058542669974) (lf 8855211860285916020764) (lf 122058542669974) (lf 122058542669974)) (node (lf 59928551710733) (lf 9003056024455457079316) (lf 59928551710733) (lf 59928551710733)) (lf 7986913395) (lf 756694358199435294))) (node (node (node (lf 9597689991) (lf 117658683621460) (lf 9597689991) (lf 9597689991)) (node (lf 11142328850567594852366) (lf 7527172394363048755240) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 6510288983) (lf 135253218738246) (lf 6510288983) (lf 6510288983)) (lf 3391773)) (node (node (lf 25840603766799) (lf 8855247882485865283600) (lf 25840603766799) (lf 25840603766799)) (node (lf 12953526441) (lf 900818887158333492) (lf 12953526441) (lf 12953526441)) (lf 14967038111) (lf 3440987)) (node (node (lf 118208171548823) (lf 810731501447970840) (lf 118208171548823) (lf 118208171548823)) (node (lf 1614019) (lf 8560172030501967134728) (lf 1614019) (lf 1614019)) (lf 132506789159081) (lf 711652308504789016)) (node (node (lf 88255274414891845003001860) (lf 864776895999770652) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1958087) (lf 108862657576996) (lf 1958087) (lf 1958087)) (lf 134706416615604) (lf 1008893184392585246))) (node (node (node (lf 79791760605869319544422404) (lf 8855121781696298680336) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 1482805) (lf 7527082324569524437036) (lf 1482805) (lf 1482805)) (node (lf 123709622509721) (lf 8560262135479863541828) (lf 123709622509721) (lf 123709622509721)) (lf 3309863)) (node (node (lf 1187857) (lf 1080943082922999824) (lf 1187857) (lf 1187857)) (node (lf 1564851) (lf 8855337980866691924032) (lf 1564851) (lf 1564851)) (lf 1876131) (lf 3211631)) (node (node (lf 10330573011789929414664) (lf 8265060162915189489688) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 8486466154191170060422) (lf 7305739392490930634764) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 132507057873069) (lf 107212584943640)) (node (node (lf 15503581351) (lf 6641584558137745408030) (lf 15503581351) (lf 15503581351)) (node (lf 15101173961) (lf 127555697705016) (lf 15101173961) (lf 15101173961)) (lf 7047159865) (lf 94563637493795)))) (node (node (node (node (lf 1597579) (lf 1080962877555081268) (lf 1597579) (lf 1597579)) (node (lf 1044936279962468516) (lf 7527082316872943042590) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 102762974726246480931749908) (lf 7969885242734605287460) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 3219847)) (node (node (lf 24740957921293) (lf 7895918111459421437968) (lf 24740957921293) (lf 24740957921293)) (node (lf 9002857885867424645268) (lf 7084360467899201519662) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 1728715) (lf 3506497)) (node (node (lf 29139004497941) (lf 7379409281792660979736) (lf 29139004497941) (lf 29139004497941)) (node (lf 12684992669) (lf 1080976068271833164) (lf 12684992669) (lf 12684992669)) (lf 15638241445) (lf 3506557)) (node (node (lf 103914386137229) (lf 756690504942682140) (lf 103914386137229) (lf 103914386137229)) (node (lf 13490495625) (lf 118756785979406) (lf 13490495625) (lf 13490495625)) (lf 1657386792662171752) (lf 918820090991370268))) (node (node (node (lf 10000375941) (lf 1008916280780783688) (lf 10000375941) (lf 10000375941)) (node (lf 130304812884133) (lf 8855355976573503766558) (lf 130304812884133) (lf 130304812884133)) (node (lf 135804116066455) (lf 127555697705016) (lf 135804116066455) (lf 135804116066455)) (lf 3408145)) (node (node (lf 95118293049477) (lf 7084333429808762830864) (lf 95118293049477) (lf 95118293049477)) (node (lf 35737953542169) (lf 918829987132964910) (lf 35737953542169) (lf 35737953542169)) (lf 123160135041180) (lf 3277139)) (node (node (lf 810731505810817156) (lf 8264916047727113371672) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1441187619047702584) (lf 134149546344456) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 15638257831) (lf 878300893047848976)) (node (node (lf 319523) (lf 7527055294175667142684) (lf 319523) (lf 319523)) (node (lf 12249124496039062568972) (lf 118757322850326) (lf 12249124496039062568972) (lf 12249124496039062568972)) (lf 2007157) (lf 810734798842003486))) (node (node (node (lf 10134610055) (lf 131948912214083) (lf 10134610055) (lf 10134610055)) (node (lf 1071961176664260774) (lf 7896125290236420390952) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 5973401625) (lf 134154915053656) (lf 5973401625) (lf 5973401625)) (lf 3522845)) (node (node (lf 96216999387275) (lf 7896071233846752313360) (lf 96216999387275) (lf 96216999387275)) (node (lf 106115288703129) (lf 7896125296833490157620) (lf 106115288703129) (lf 106115288703129)) (lf 1585320401457348696) (lf 3375457)) (node (node (lf 10671546515) (lf 7379562404179991855128) (lf 10671546515) (lf 10671546515)) (node (lf 46734412161093) (lf 8707529812508821061644) (lf 46734412161093) (lf 46734412161093)) (lf 1080992018976014504) (lf 783715955561054232)) (node (node (lf 99517413499013) (lf 900805693018800156) (lf 99517413499013) (lf 99517413499013)) (node (lf 16040648847) (lf 118758396592166) (lf 16040648847) (lf 16040648847)) (lf 974963) (lf 810740302842593320))) (node (node (node (lf 84122371432581) (lf 6641530507245635469328) (lf 84122371432581) (lf 84122371432581)) (node (lf 31339638464533) (lf 7379562415175108132908) (lf 31339638464533) (lf 31339638464533)) (node (lf 123159866687640) (lf 9002983994349209714758) (lf 123159866687640) (lf 123159866687640)) (lf 3391789)) (node (node (lf 149534722342924) (lf 5829873772398985314328) (lf 149534722342924) (lf 149534722342924)) (node (lf 1548349) (lf 8855355995265201438784) (lf 1548349) (lf 1548349)) (lf 1892515) (lf 3408241)) (node (node (lf 84122774184073) (lf 1080947480969510936) (lf 84122774184073) (lf 84122774184073)) (node (lf 40136939708425) (lf 9002839847275296391180) (lf 40136939708425) (lf 40136939708425)) (lf 1080994218402152620) (lf 734173611149213724)) (node (node (lf 22542605918217) (lf 6641602572536254922782) (lf 22542605918217) (lf 22542605918217)) (node (lf 16174915729) (lf 127556503011396) (lf 16174915729) (lf 16174915729)) (lf 208914994790492) (lf 963864889196724268))))) (node (node (node (node (node (lf 1106053) (lf 864790095440904244) (lf 1106053) (lf 1106053)) (node (lf 31338833158153) (lf 7895981169550786134046) (lf 31338833158153) (lf 31338833158153)) (node (lf 102158438002440724053245970) (lf 127557845188696) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (lf 210014640652382)) (node (node (lf 110512261243017) (lf 7895909104260166680592) (lf 110512261243017) (lf 110512261243017)) (node (lf 93091568025198314593222676) (lf 900814489111822380) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 761939) (lf 9076897081329353392216) (lf 761939) (lf 761939)) (lf 3326259)) (node (node (lf 79724123619464) (lf 7379400274593406222360) (lf 79724123619464) (lf 79724123619464)) (node (lf 4094074925) (lf 8855401031261475225664) (lf 4094074925) (lf 4094074925)) (lf 1990819) (lf 3375481)) (node (node (lf 119309428007049) (lf 6420178592157042720796) (lf 119309428007049) (lf 119309428007049)) (node (lf 48933166948361) (lf 8560181039900245147660) (lf 48933166948361) (lf 48933166948361)) (lf 7584211047) (lf 783715955829489692))) (node (node (node (lf 2483101701) (lf 105558753960000) (lf 2483101701) (lf 2483101701)) (node (lf 15772000427) (lf 7527136360068471586846) (lf 15772000427) (lf 15772000427)) (node (lf 65426915254295) (lf 107763280150566) (lf 65426915254295) (lf 65426915254295)) (lf 3416479)) (node (node (lf 81000834017446539126980612) (lf 8264898028930557345808) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 16577454265) (lf 8855247898978539700270) (lf 16577454265) (lf 16577454265)) (lf 794717) (lf 3162439)) (node (node (lf 83418980840614172431630340) (lf 8855148807692109463576) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 4228243487) (lf 76974940848136) (lf 4228243487) (lf 4228243487)) (lf 16443547813) (lf 3441023)) (node (node (lf 990895282651824268) (lf 6641602571436743295004) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 8560262138234951729288) (lf 127553281785876) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 16175194345) (lf 963856087935901724))) (node (node (node (lf 13221798021) (lf 112155823800387) (lf 13221798021) (lf 13221798021)) (node (lf 8707709974640019669132) (lf 8264916056523206393896) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 9076798002144061472918) (lf 127556503011396) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3293461)) (node (node (lf 7526974222789667537028) (lf 8264925050528321617936) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 35737953443865) (lf 7379562419573154644020) (lf 35737953443865) (lf 35737953443865)) (lf 778327) (lf 3539285)) (node (node (lf 47830836387863) (lf 783709903683698712) (lf 47830836387863) (lf 47830836387863)) (node (lf 12953575609) (lf 127552476479496) (lf 12953575609) (lf 12953575609)) (lf 7584161865) (lf 79170474893328)) (node (node (lf 1400995) (lf 7379508363183486566428) (lf 1400995) (lf 1400995)) (node (lf 13758931085) (lf 9002902903167637831702) (lf 13758931085) (lf 13758931085)) (lf 958517) (lf 918823944785068062))) (node (node (node (lf 7305658333200028598407) (lf 6420151563962208682000) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1466419) (lf 6641611587432091074604) (lf 1466419) (lf 1466419)) (node (lf 48933972287513) (lf 9076770962947600744504) (lf 48933972287513) (lf 48933972287513)) (lf 3490079)) (node (node (lf 10671480971) (lf 8855337954478412857360) (lf 10671480971) (lf 10671480971)) (node (lf 516147) (lf 8265105214304626065460) (lf 516147) (lf 516147)) (lf 1843421) (lf 3514795)) (node (node (lf 7895918115861830975622) (lf 8855301930079440338968) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 8412634141899923931268) (lf 108861046964236) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 7315742765) (lf 900803493190197272)) (node (node (lf 8412526040113556504708) (lf 7896125283639350624284) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1679505) (lf 1900648) (lf 1679505) (lf 1679505)) (lf 7986913337) (lf 1008898686447255592)))) (node (node (node (node (lf 1597573) (lf 98966985932852) (lf 1597573) (lf 1597573)) (node (lf 10920940896786378424328) (lf 7379481342685233922078) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 48933972254741) (lf 134156257230956) (lf 48933972254741) (lf 48933972254741)) (lf 1966304)) (node (node (lf 7379454317793767399558) (lf 6346391609265000529936) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 103916265447573) (lf 7896125292435443646508) (lf 103916265447573) (lf 103916265447573)) (lf 680011) (lf 3391803)) (node (node (lf 10134659219) (lf 8264843990133075312664) (lf 10134659219) (lf 10134659219)) (node (lf 499757) (lf 8855355999663247949896) (lf 499757) (lf 499757)) (lf 7852630117) (lf 3187075)) (node (node (lf 972878684850667656) (lf 7526983236581629083676) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 12101460469257547055112) (lf 9003056020057410568204) (lf 12101460469257547055112) (lf 12101460469257547055112)) (lf 13503521126143666995246) (lf 878300893853155356))) (node (node (node (lf 2483200005) (lf 918844280247222307) (lf 2483200005) (lf 2483200005)) (node (lf 24741897609229) (lf 7527172388865490616350) (lf 24741897609229) (lf 24741897609229)) (node (lf 103367511432038939215151126) (lf 134151559610406) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3547567)) (node (node (lf 112710479093899) (lf 7379472327789397770256) (lf 112710479093899) (lf 112710479093899)) (node (lf 1107989974287270054) (lf 7896071250339426730030) (lf 1107989974287270054) (lf 1107989974287270054)) (lf 6241820701) (lf 3424585)) (node (node (lf 99516339626131) (lf 8264898033328603856920) (lf 99516339626131) (lf 99516339626131)) (node (lf 12953575599) (lf 90169080578056) (lf 12953575599) (lf 12953575599)) (lf 7449927719) (lf 684626312694005776)) (node (node (lf 1288081174635470862) (lf 774704903452196892) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 1663115) (lf 9002839851673342902292) (lf 1663115) (lf 1663115)) (lf 16175177961) (lf 1008895937198424092))) (node (node (node (lf 2617368583) (lf 963882483530252364) (lf 2617368583) (lf 2617368583)) (node (lf 61026049777679) (lf 810740297540993064) (lf 61026049777679) (lf 61026049777679)) (node (lf 48934106603593) (lf 127556637229126) (lf 48934106603593) (lf 48934106603593)) (lf 3424537)) (node (node (lf 1171471) (lf 810727103401459728) (lf 1171471) (lf 1171471)) (node (lf 12953526453) (lf 8265006135112823734324) (lf 12953526453) (lf 12953526453)) (lf 1843423) (lf 3490135)) (node (node (lf 118207768879251) (lf 7084360455804573614104) (lf 118207768879251) (lf 118207768879251)) (node (lf 581699) (lf 135249057988616) (lf 581699) (lf 581699)) (lf 128108608430249) (lf 1080971122617221136)) (node (node (lf 24741763391493) (lf 8855247889082935050268) (lf 24741763391493) (lf 24741763391493)) (node (lf 8707854107422429315212) (lf 1343524) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 16443654372) (lf 86867056287774))) (node (node (node (lf 40134926016521) (lf 684626313834856464) (lf 40134926016521) (lf 40134926016521)) (node (lf 16308936883) (lf 7895990184446622285868) (lf 16308936883) (lf 16308936883)) (node (lf 6510288921) (lf 9076897063737167347768) (lf 6510288921) (lf 6510288921)) (lf 3260709)) (node (node (lf 11745222791) (lf 8855355968876922372112) (lf 11745222791) (lf 11745222791)) (node (lf 1564861) (lf 900825484228100160) (lf 1564861) (lf 1564861)) (lf 1925349) (lf 3260771)) (node (node (lf 48929945329673) (lf 8855337958876459368472) (lf 48929945329673) (lf 48929945329673)) (node (lf 12027736550504384708614) (lf 107761535320076) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 62129722466349) (lf 918841536568459288)) (node (node (lf 10847144907794593103878) (lf 8855401011470265925660) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1974497) (lf 2015350) (lf 1974497) (lf 1974497)) (lf 7852597337) (lf 864785697394393132)))) (node (node (node (node (lf 1597575) (lf 1008905283517022260) (lf 1597575) (lf 1597575)) (node (lf 128104447385737) (lf 8855220868584682405918) (lf 128104447385737) (lf 128104447385737)) (node (lf 102762089264516544363790356) (lf 118758262374436) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 16107962560)) (node (node (lf 11476787339) (lf 7379409277394614468624) (lf 11476787339) (lf 11476787339)) (node (lf 9002857885867424759956) (lf 1080958476085788716) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 1810635) (lf 3408193)) (node (node (lf 945853788350218387) (lf 6420178589958019465240) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 12953559197) (lf 8855401035659521736776) (lf 12953559197) (lf 12953559197)) (lf 15906709733) (lf 3416479)) (node (node (lf 1279072875734867988) (lf 6346436651858344083484) (lf 1279072875734867988) (lf 1279072875734867988)) (node (lf 13490512009) (lf 101164599672846) (lf 13490512009) (lf 13490512009)) (lf 1080995317913796782) (lf 900805692213452828))) (node (node (node (lf 10000343173) (lf 109964249694280) (lf 10000343173) (lf 10000343173)) (node (lf 11068532865973856059404) (lf 8855337962174994251806) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 135804116164807) (lf 107764488110136) (lf 135804116164807) (lf 135804116164807)) (lf 3178765)) (node (node (lf 95118293082253) (lf 8264916043329066860560) (lf 95118293082253) (lf 95118293082253)) (node (lf 1107989973884518550) (lf 7896107279136445759534) (lf 1107989973884518550) (lf 1107989973884518550)) (lf 15101305037) (lf 3440973)) (node (node (lf 6641530511650192507012) (lf 7527046284777389129752) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 12819226783) (lf 107761266884616) (lf 12819226783) (lf 12819226783)) (lf 16040927463) (lf 878288798419763216)) (node (node (lf 122058542669966) (lf 6641611578635998052380) (lf 122058542669966) (lf 122058542669966)) (node (lf 59928551661581) (lf 9003074038853966594068) (lf 59928551661581) (lf 59928551661581)) (lf 7986896947) (lf 774708756708950046))) (node (node (node (lf 10134560903) (lf 117653516222531) (lf 10134560903) (lf 10134560903)) (node (lf 96218744414351) (lf 7896107275837910876200) (lf 96218744414351) (lf 96218744414351)) (node (lf 53332287348761) (lf 127557845188696) (lf 53332287348761) (lf 53332287348761)) (lf 3440925)) (node (node (lf 25840603750411) (lf 7379562399781945344016) (lf 25840603750411) (lf 25840603750411)) (node (lf 12953526425) (lf 8265042163909842763828) (lf 12953526425) (lf 12953526425)) (lf 1826975) (lf 3473755)) (node (node (lf 10268893319) (lf 7896017195049270280216) (lf 10268893319) (lf 10268893319)) (node (lf 1630403) (lf 7969885227341442498568) (lf 1630403) (lf 1630403)) (lf 1080992019110461640) (lf 756694357796782104)) (node (node (lf 99517413531813) (lf 7896071240443822080028) (lf 99517413531813) (lf 99517413531813)) (node (lf 1630351) (lf 118758262374436) (lf 1630351) (lf 1630351)) (lf 134706416615604) (lf 1080950779504255006))) (node (node (node (lf 84122371432583) (lf 5829873768000938803216) (lf 84122371432583) (lf 84122371432583)) (node (lf 31339638579237) (lf 810742496564248620) (lf 31339638579237) (lf 31339638579237)) (node (lf 119311441666201) (lf 8707836088069808390212) (lf 119311441666201) (lf 119311441666201)) (lf 3326247)) (node (node (lf 9346855575561) (lf 8265105194513416765456) (lf 9346855575561) (lf 9346855575561)) (node (lf 1564843) (lf 918839882737614912) (lf 1564843) (lf 1564843)) (lf 1925351) (lf 3244399)) (node (node (lf 10330573028832560988180) (lf 8855355973274968883224) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 1646665) (lf 7969822179145682452492) (lf 1646665) (lf 1646665)) (lf 132507057823917) (lf 963853888912646168)) (node (node (lf 8486285992611741450374) (lf 7379454321087469649950) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 13758963857) (lf 134152767569976) (lf 13758963857) (lf 13758963857)) (lf 1693418338862694456) (lf 94568939421740)))) (node (node (node (node (lf 1335443) (lf 900825483422752832) (lf 1335443) (lf 1335443)) (node (lf 1400875) (lf 810734799982854174) (lf 1400875) (lf 1400875)) (node (lf 102762974726248130400518164) (lf 9076689887159191650340) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 3227907)) (node (node (lf 42333143965709) (lf 8264852992934283558928) (lf 42333143965709) (lf 42333143965709)) (node (lf 12416606375) (lf 7527082325669036064814) (lf 12416606375) (lf 12416606375)) (lf 122060556353738) (lf 3522881)) (node (node (lf 46731190542357) (lf 7526983234382605828120) (lf 46731190542357) (lf 46731190542357)) (node (lf 1564735) (lf 8855401037858544992332) (lf 1564735) (lf 1564735)) (lf 16443613413) (lf 3539325)) (node (node (lf 103364630315148) (lf 7895963154052764991516) (lf 103364630315148) (lf 103364630315148)) (node (lf 128106595131529) (lf 1212436) (lf 128106595131529) (lf 128106595131529)) (lf 202317723713644) (lf 918841536836894748))) (node (node (node (lf 11074117765) (lf 1080973869248479267) (lf 11074117765) (lf 11074117765)) (node (lf 846771849111306380) (lf 963857187447930910) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 9076798002144061571270) (lf 130854232637496) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3440913)) (node (node (lf 112710479093893) (lf 7379481334988652527632) (lf 112710479093893) (lf 112710479093893)) (node (lf 4362543157) (lf 7896125293534955274286) (lf 4362543157) (lf 4362543157)) (lf 1826911) (lf 3375445)) (node (node (lf 810733704834072708) (lf 8855211858086892765208) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1441187619047702584) (lf 91268592222216) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 16040911015) (lf 864780748316999696)) (node (node (lf 352291) (lf 783712102706954268) (lf 352291) (lf 352291)) (node (lf 12249124504285601153036) (lf 135249997512726) (lf 12249124504285601153036) (lf 12249124504285601153036)) (lf 958579) (lf 864780749256523806))) (node (node (node (lf 11208351879) (lf 1008923970718318659) (lf 11208351879) (lf 11208351879)) (node (lf 1071952929991475342) (lf 8265060171711282511912) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 53332287332425) (lf 130857722298476) (lf 53332287332425) (lf 53332287332425)) (lf 3359007)) (node (node (lf 96217938927759) (lf 8855301925681393827856) (lf 96217938927759) (lf 96217938927759)) (node (lf 101716973658265) (lf 8855355988668131672116) (lf 101716973658265) (lf 101716973658265)) (lf 193520556818524) (lf 3408225)) (node (node (lf 14429642899) (lf 7527136356769936703512) (lf 14429642899) (lf 14429642899)) (node (lf 42336097181701) (lf 90169349013516) (lf 42336097181701) (lf 42336097181701)) (lf 7449976939) (lf 810737553325326360)) (node (node (lf 6641602578041397330052) (lf 7896107269240841109532) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1071978770662473870) (lf 1507384) (lf 1071978770662473870) (lf 1071978770662473870)) (lf 974935) (lf 878300894658461736))) (node (node (node (lf 92919001325701) (lf 7084252365015470014480) (lf 92919001325701) (lf 92919001325701)) (node (lf 64325255864357) (lf 7527136367765052981292) (lf 64325255864357) (lf 64325255864357)) (node (lf 119311374549144) (lf 9076897071433748742214) (lf 119311374549144) (lf 119311374549144)) (lf 3457325)) (node (node (lf 149534722342920) (lf 6346382606463792283672) (lf 149534722342920) (lf 149534722342920)) (node (lf 4362575925) (lf 963875879145603136) (lf 4362575925) (lf 4362575925)) (lf 1990891) (lf 3457393)) (node (node (lf 101715094462601) (lf 8265105198911463276568) (lf 101715094462601) (lf 101715094462601)) (node (lf 57730333745223) (lf 7305793435686459179020) (lf 57730333745223) (lf 57730333745223)) (lf 1080994218401956012) (lf 711654507528044572)) (node (node (lf 57727112241189) (lf 7084324430306089467934) (lf 57727112241189) (lf 57727112241189)) (node (lf 16174882961) (lf 134153572876356) (lf 16174882961) (lf 16174882961)) (lf 208914994790460) (lf 1008900885470511148))))) (node (node (node (node (node (lf 1138821) (lf 864790088998453300) (lf 1138821) (lf 1138821)) (node (lf 57728185999397) (lf 8855211861385427648542) (lf 57728185999397) (lf 57728185999397)) (node (lf 14430134419) (lf 129756868477016) (lf 14430134419) (lf 14430134419)) (lf 210014640521278)) (node (node (lf 6198790635083801870468) (lf 8264843985735028801552) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 101716973740197) (lf 8265042159511796252716) (lf 101716973740197) (lf 101716973740197)) (node (lf 761931) (lf 9076897090125446414440) (lf 761931) (lf 761931)) (lf 3424565)) (node (node (lf 1543675923) (lf 7526974227183351070744) (lf 1543675923) (lf 1543675923)) (node (lf 4094074909) (lf 918844280784126024) (lf 4094074909) (lf 4094074909)) (lf 8929278100447367282850) (lf 3408249)) (node (node (lf 828746454143238280) (lf 6641539521041959993372) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 57729259970569) (lf 8560262104693537964044) (lf 57729259970569) (lf 57729259970569)) (lf 7584210991) (lf 783712101566103580))) (node (node (node (lf 4630585349) (lf 963875879145463872) (lf 4630585349) (lf 4630585349)) (node (lf 11745452171) (lf 864777995511398430) (lf 11745452171) (lf 11745452171)) (node (lf 65426780905495) (lf 108862791794726) (lf 65426780905495) (lf 65426780905495)) (lf 3449251)) (node (node (lf 86321394720907) (lf 6420241635954756255760) (lf 86321394720907) (lf 86321394720907)) (node (lf 12416508055) (lf 7379562416274619760686) (lf 12416508055) (lf 12416508055)) (lf 6510321693) (lf 3211591)) (node (node (lf 83418980840616371454885892) (lf 6420223625954293252120) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 516143) (lf 76974940848136) (lf 516143) (lf 516143)) (lf 15369543845) (lf 3473791)) (node (node (lf 1302559) (lf 7084324429206577840156) (lf 1302559) (lf 1302559)) (node (lf 1663051) (lf 134150351650836) (lf 1663051) (lf 1663051)) (lf 16175194345) (lf 963859940924637212))) (node (node (node (lf 1006706695) (lf 112163272949836) (lf 1006706695) (lf 1006706695)) (node (lf 1062952877763625100) (lf 6641611585233067819048) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 9076798001593970114710) (lf 134153572876356) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3162391)) (node (node (lf 7527046280383705464964) (lf 7084360451406527102992) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 4362543145) (lf 7527136372163099492404) (lf 4362543145) (lf 4362543145)) (lf 6376054815) (lf 3359063)) (node (node (lf 10256777027746147745798) (lf 7895990173451506008088) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 12953559225) (lf 129751499767816) (lf 12953559225) (lf 12953559225)) (lf 7584161833) (lf 963849490866135056)) (node (node (lf 1466531) (lf 7527082315773431414812) (lf 1466531) (lf 1466531)) (node (lf 15906611405) (lf 9002983967960930648086) (lf 15906611405) (lf 15906611405)) (lf 7852564533) (lf 918821190502998046))) (node (node (node (lf 1122313) (lf 6641512492847125954576) (lf 1122313) (lf 1122313)) (node (lf 11289920812058490978322) (lf 7084333445201925619756) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 5973385241) (lf 9003056044246666379320) (lf 5973385241) (lf 5973385241)) (lf 3522847)) (node (node (lf 11745222795) (lf 918813494458548240) (lf 11745222795) (lf 11745222795)) (node (lf 516139) (lf 8855401024664405458996) (lf 516139) (lf 516139)) (lf 1843417) (lf 3539297)) (node (node (lf 1253401) (lf 900803493995544600) (lf 1253401) (lf 1253401)) (node (lf 1026930679425286276) (lf 118756651761676) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 62129722662957) (lf 918817891967852568)) (node (node (lf 1368103) (lf 8855355975473992138780) (lf 1368103) (lf 1368103)) (node (lf 1843401) (lf 1933420) (lf 1843401) (lf 1843401)) (lf 7986815065) (lf 1080956280485314600)))) (node (node (node (node (lf 1138823) (lf 98961684193332) (lf 1138823) (lf 1138823)) (node (lf 128105521160359) (lf 7527055295275178770462) (lf 128105521160359) (lf 128105521160359)) (node (lf 64327403610133) (lf 135255768875116) (lf 64327403610133) (lf 64327403610133)) (lf 1966272)) (node (node (lf 7379454317793767399556) (lf 6420178585559972954128) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 134702591025301) (lf 8265060173910305767468) (lf 134702591025301) (lf 134702591025301)) (lf 1558297154291384394) (lf 3506491)) (node (node (lf 12013707411) (lf 8855139800492854706200) (lf 12013707411) (lf 12013707411)) (node (lf 499741) (lf 1008916274136907848) (lf 499741) (lf 499741)) (lf 7315693605) (lf 3219847)) (node (node (lf 972878684850651272) (lf 711654508668895260) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 12101532535098123534344) (lf 9003074034455920082956) (lf 12101532535098123534344) (lf 12101532535098123534344)) (lf 132507192090799) (lf 864780749122306076))) (node (node (node (lf 4630683653) (lf 918844280247222339) (lf 4630683653) (lf 4630683653)) (node (lf 59926403915789) (lf 900806792530427934) (lf 59926403915789) (lf 59926403915789)) (node (lf 103367511432038389123694614) (lf 7969822193439333613606) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 3178761)) (node (node (lf 112711552835723) (lf 7527046280379342618640) (lf 112711552835723) (lf 112711552835723)) (node (lf 1107989974287270038) (lf 8855301942174068244526) (lf 1107989974287270038) (lf 1107989974287270038)) (lf 761933) (lf 3457353)) (node (node (lf 86321931657349) (lf 6420241640352802766872) (lf 86321931657349) (lf 86321931657349)) (node (lf 12953575583) (lf 91268592222216) (lf 12953575583) (lf 12953575583)) (lf 7986798663) (lf 702640711203520528)) (node (node (lf 104464276177038) (lf 7895981168451274506268) (lf 104464276177038) (lf 104464276177038)) (node (lf 1679437) (lf 7969876226739257507860) (lf 1679437) (lf 1679437)) (lf 1974509) (lf 1008892084880957468))) (node (node (node (lf 2617434119) (lf 1008918473160097859) (lf 2617434119) (lf 2617434119)) (node (lf 11142112669538808283150) (lf 8264952085320225423400) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 5973401685) (lf 129755660517446) (lf 5973401685) (lf 5973401685)) (lf 3490073)) (node (node (lf 17043571204107) (lf 7896017190651223769104) (lf 17043571204107) (lf 17043571204107)) (node (lf 12416622761) (lf 8855301945472603127860) (lf 12416622761) (lf 12416622761)) (lf 15101321375) (lf 3359067)) (node (node (lf 87421443301511) (lf 7379508360984463310872) (lf 87421443301511) (lf 87421443301511)) (node (lf 614467) (lf 7305793433487435923464) (lf 614467) (lf 614467)) (lf 132506789388457) (lf 734172511369134104)) (node (node (lf 55528894341157) (lf 7379562406379015110684) (lf 55528894341157) (lf 55528894341157)) (node (lf 1663175) (lf 101166076067876) (lf 1663175) (lf 1663175)) (lf 134706416615604) (lf 963857187447791646))) (node (node (node (lf 40134926082057) (lf 7895891089861657165840) (lf 40134926082057) (lf 40134926082057)) (node (lf 1466515) (lf 7084360466799689891884) (lf 1466515) (lf 1466515)) (node (lf 5973286937) (lf 7969885260326791331908) (lf 5973286937) (lf 5973286937)) (lf 3162407)) (node (node (lf 11745353871) (lf 963849490866536464) (lf 11745353871) (lf 11745353871)) (node (lf 1548467) (lf 7896107289032050409536) (lf 1548467) (lf 1548467)) (lf 1990885) (lf 3309923)) (node (node (lf 48932092846101) (lf 918817892505059352) (lf 48932092846101) (lf 48932092846101)) (node (lf 14430052551) (lf 118756651761676) (lf 14430052551) (lf 14430052551)) (lf 7315693645) (lf 89620398899224)) (node (node (lf 11745435815) (lf 8855446047466539712540) (lf 11745435815) (lf 11745435815)) (node (lf 1843345) (lf 107764488110136) (lf 1843345) (lf 1843345)) (lf 7852597305) (lf 900814488306475052)))) (node (node (node (node (lf 1204363) (lf 1008905279020490804) (lf 1204363) (lf 1204363)) (node (lf 128105521160329) (lf 7084360459103108497438) (lf 128105521160329) (lf 128105521160329)) (node (lf 102762974726248130400632852) (lf 127554355527716) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 3162371)) (node (node (lf 909820592747806859) (lf 7526983229984559317008) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 9002839869819446395028) (lf 8855401020266358947884) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 1827027) (lf 3440961)) (node (node (lf 1220629) (lf 6641539518842936737816) (lf 1220629) (lf 1220629)) (node (lf 12685058221) (lf 8855446071655795523656) (lf 12685058221) (lf 12685058221)) (lf 16443580645) (lf 3441021)) (node (node (lf 1279072875734867980) (lf 6420223628153316507676) (lf 1279072875734867980) (lf 1279072875734867980)) (node (lf 128106595147913) (lf 101164599672846) (lf 128106595147913) (lf 128106595147913)) (lf 1974385) (lf 900827138327379996))) (node (node (node (lf 11074084997) (lf 963880277192015939) (lf 11074084997) (lf 11074084997)) (node (lf 11068532865973856010252) (lf 918821191039942686) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 135804116164759) (lf 108863999754296) (lf 135804116164759) (lf 135804116164759)) (lf 3244303)) (node (node (lf 112710479126669) (lf 8855211853688846254096) (lf 112710479126669) (lf 112710479126669)) (node (lf 1515577) (lf 8265042160611307880494) (lf 1515577) (lf 1515577)) (lf 15101304989) (lf 3457357)) (node (node (lf 702645114753925252) (lf 774702704428941336) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 1581121) (lf 118756383326216) (lf 1581121) (lf 1581121)) (lf 16577798375) (lf 756694357259911184)) (node (node (lf 999903581552427150) (lf 7084333436405832597532) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 12249124504285601153092) (lf 1228822) (lf 12249124504285601153092) (lf 12249124504285601153092)) (lf 16577896691) (lf 783715955963707422))) (node (node (node (lf 11208302727) (lf 123151745450051) (lf 11208302727) (lf 11208302727)) (node (lf 131403384938639) (lf 8265042157312772997160) (lf 131403384938639) (lf 131403384938639)) (node (lf 5973401673) (lf 129756868477016) (lf 5973401673) (lf 5973401673)) (lf 3473693)) (node (node (lf 25840603750407) (lf 7527136352371890192400) (lf 25840603750407) (lf 25840603750407)) (node (lf 12416524441) (lf 8855337974269622157364) (lf 12416524441) (lf 12416524441)) (lf 1843297) (lf 3539291)) (node (node (lf 118207768879239) (lf 8264952076524132401176) (lf 118207768879239) (lf 118207768879239)) (node (lf 1663171) (lf 8560181037701221892104) (lf 1663171) (lf 1663171)) (lf 1080992019110461608) (lf 774708756306296856)) (node (node (lf 95119098552453) (lf 8855301932278463594524) (lf 95119098552453) (lf 95119098552453)) (node (lf 1826959) (lf 134151425392676) (lf 1826959) (lf 1826959)) (lf 16443539636) (lf 774711505823563816))) (node (node (node (lf 92919001325703) (lf 6346382602065745772560) (lf 92919001325703) (lf 92919001325703)) (node (lf 29140480991253) (lf 8264952087519248678956) (lf 29140480991253) (lf 29140480991253)) (node (lf 123709622395033) (lf 9002983993249698086980) (lf 123709622395033) (lf 123709622395033)) (lf 3457321)) (node (node (lf 1224988445433233416) (lf 8855401004873196158992) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 1466539) (lf 7896125303430559924288) (lf 1466539) (lf 1466539)) (lf 1990887) (lf 3285391)) (node (node (lf 10330573028832560988168) (lf 963853888913047576) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 48933166964805) (lf 8560117989505461846028) (lf 48933166964805) (lf 48933166964805)) (lf 132507057627309) (lf 1008895936929988632)) (node (node (lf 1384489) (lf 756691604454309918) (lf 1384489) (lf 1384489)) (node (lf 16175079629) (lf 108864805060676) (lf 16175079629) (lf 16175079629)) (lf 1693418338057388088) (lf 94563637682220)))) (node (node (node (node (lf 7158066364012550996100) (lf 918839882200645667) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3154485291) (lf 8264952079822667284510) (lf 3154485291) (lf 3154485291)) (node (lf 1761367) (lf 9076770951952484466724) (lf 1761367) (lf 1761367)) (lf 3260675)) (node (node (lf 42334217707533) (lf 8855148803294062952464) (lf 42334217707533) (lf 42334217707533)) (node (lf 12416606359) (lf 810743596075876398) (lf 12416606359) (lf 12416606359)) (lf 1810525) (lf 3547567)) (node (node (lf 46732801155093) (lf 711652309645639704) (lf 46732801155093) (lf 46732801155093)) (node (lf 4362592303) (lf 8855446073854818779212) (lf 4362592303) (lf 4362592303)) (lf 15906676933) (lf 3359103)) (node (node (lf 120956816359564) (lf 8264898035527627112476) (lf 120956816359564) (lf 120956816359564)) (node (lf 15638143177) (lf 101165002326036) (lf 15638143177) (lf 15638143177)) (lf 202317723713640) (lf 85767544397852))) (node (node (node (lf 13221601413) (lf 1080973869248479299) (lf 13221601413) (lf 13221601413)) (node (lf 1062952877763674276) (lf 1008893184392724510) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 8191327264458147414166) (lf 134152767569976) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3457297)) (node (node (lf 112711552835717) (lf 7527055287578597376016) (lf 112711552835717) (lf 112711552835717)) (node (lf 31339638497305) (lf 8855355985369596788782) (lf 31339638497305) (lf 31339638497305)) (lf 6510338135) (lf 3391829)) (node (node (lf 810733705035423876) (lf 6641611576436974796824) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 175926223028284) (lf 107761266884616) (lf 175926223028284) (lf 175926223028284)) (lf 16577781959) (lf 900799095143686160)) (node (node (lf 417827) (lf 7895990175650529263644) (lf 417827) (lf 417827)) (node (lf 12249124504285601103884) (lf 7305649325995941199894) (lf 12249124504285601103884) (lf 12249124504285601103884)) (lf 7852679221) (lf 864777994370547742))) (node (node (node (lf 11208417415) (lf 5756068777307456864272) (lf 11208417415) (lf 11208417415)) (node (lf 1071961176664260750) (lf 8855355982071061905448) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 6510288981) (lf 8560262128882793775160) (lf 6510288981) (lf 6510288981)) (lf 3408159)) (node (node (lf 10671497359) (lf 7527172381168909221904) (lf 10671497359) (lf 10671497359)) (node (lf 106115288604825) (lf 963869282075836468) (lf 106115288604825) (lf 106115288604825)) (lf 193520556818520) (lf 3440993)) (node (node (lf 10671546503) (lf 864774696976515096) (lf 10671546503) (lf 10671546503)) (node (lf 97926681115941660810297348) (lf 91268860657676) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 16040960235) (lf 878300893584719896)) (node (node (lf 8412526040113757855906) (lf 8265042150715703230492) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1679561) (lf 1605700) (lf 1679561) (lf 1679561)) (lf 135805928259798) (lf 864783498371137576))) (node (node (node (lf 110511187370117) (lf 7379400270195359711248) (lf 110511187370117) (lf 110511187370117)) (node (lf 64324987297813) (lf 864785692092792876) (lf 64324987297813) (lf 64324987297813)) (node (lf 1008925627905540248) (lf 9003056061838852423768) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 3359023)) (node (node (lf 149534722326536) (lf 6420169582758764707864) (lf 149534722326536) (lf 149534722326536)) (node (lf 4362575917) (lf 1008911876090396736) (lf 4362575917) (lf 4362575917)) (lf 1925315) (lf 3482023)) (node (node (lf 119307280507017) (lf 8855401009271242670104) (lf 119307280507017) (lf 119307280507017)) (node (lf 48933166964745) (lf 7969876222341210996748) (lf 48933166964745) (lf 48933166964745)) (lf 1080994217999302828) (lf 878288799225069596)) (node (node (lf 31338833174537) (lf 7379472335485979164702) (lf 31338833174537) (lf 31338833174537)) (node (lf 1080987069563076752) (lf 118760544075846) (lf 1080987069563076752) (lf 1080987069563076752)) (lf 208914994659388) (lf 810743601377476654))))) (node (node (node (node (node (lf 1204357) (lf 900818892459933748) (lf 1204357) (lf 1204357)) (node (lf 10920724715757726105608) (lf 6641611579735509680158) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 1089988771729391762) (lf 134154915053656) (lf 1089988771729391762) (lf 1089988771729391762)) (lf 210014103650366)) (node (node (lf 7379382255801213173892) (lf 8855139796094808195088) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 101716973740181) (lf 8855337969871575646252) (lf 101716973740181) (lf 101716973740181)) (lf 778323) (lf 3506485)) (node (node (lf 3422724115) (lf 702645110390882328) (lf 3422724115) (lf 3422724115)) (node (lf 499765) (lf 7896125307828606435400) (lf 499765) (lf 499765)) (lf 1876069) (lf 3424633)) (node (node (lf 972861642219094152) (lf 7084261378811794538524) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 57730333745161) (lf 8707836057283482812428) (lf 57730333745161) (lf 57730333745161)) (lf 7449960495) (lf 878297595318222876))) (node (node (node (lf 1409392645) (lf 1008911876090257472) (lf 1409392645) (lf 1409392645)) (node (lf 15772016811) (lf 7896071241543333707806) (lf 15772016811) (lf 15772016811)) (node (lf 103367511432038939215151174) (lf 118758396592166) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3482023)) (node (node (lf 112709673787531) (lf 6641602564839673528336) (lf 112709673787531) (lf 112709673787531)) (node (lf 16577405095) (lf 7527136368864564609070) (lf 16577405095) (lf 16577405095)) (lf 6241820749) (lf 3293511)) (node (node (lf 86321931657363) (lf 6641584554839210524696) (lf 86321931657363) (lf 86321931657363)) (node (lf 516127) (lf 78074452492296) (lf 516127) (lf 516127)) (lf 7047274535) (lf 3506559)) (node (node (lf 1288063580368977934) (lf 7379472334386467536924) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 1679563) (lf 8707601874500905631764) (lf 1679563) (lf 1679563)) (lf 1974511) (lf 963856087936163868))) (node (node (node (lf 2617319431) (lf 963882476215304227) (lf 2617319431) (lf 2617319431)) (node (lf 1433647) (lf 7084333443002902364200) (lf 1433647) (lf 1433647)) (node (lf 1777753) (lf 135253084520516) (lf 1777753) (lf 1777753)) (lf 3211543)) (node (node (lf 7527046286980976582794) (lf 7379508356586416799760) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 4362543129) (lf 864790090139303988) (lf 4362543129) (lf 4362543129)) (lf 778271) (lf 3408215)) (node (node (lf 87421443301523) (lf 8264925054926368129048) (lf 87421443301523) (lf 87421443301523)) (node (lf 106115624304824) (lf 130851011411976) (lf 106115624304824) (lf 106115624304824)) (lf 62129453998121) (lf 1008885487810928656)) (node (node (lf 1351717) (lf 810733700471226396) (lf 1351717) (lf 1351717)) (node (lf 14832738445) (lf 9076897045045469675542) (lf 14832738445) (lf 14832738445)) (lf 7852433461) (lf 918841536971112478))) (node (node (node (lf 22541666230281) (lf 7084234350616960499728) (lf 22541666230281) (lf 22541666230281)) (node (lf 1482931) (lf 7527055302971760164908) (lf 1482931) (lf 1482931)) (node (lf 6510288969) (lf 9076843020541638803512) (lf 6510288969) (lf 6510288969)) (lf 3178789)) (node (node (lf 96217938911367) (lf 7896125277042280857616) (lf 96217938911367) (lf 96217938911367)) (node (lf 417835) (lf 8855446060660679245876) (lf 417835) (lf 417835)) (lf 106994141370981130044981282) (lf 3195235)) (node (node (lf 48929945346069) (lf 7896107267041817853976) (lf 48929945346069) (lf 48929945346069)) (node (lf 1630279) (lf 129751768203276) (lf 1630279) (lf 1630279)) (lf 7584194637) (lf 918823944382414872)) (node (node (lf 88859811084653856798556166) (lf 963856087936303132) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1974473) (lf 1949806) (lf 1974473) (lf 1974473)) (lf 7986815033) (lf 783720904101576748)))) (node (node (node (node (lf 1204359) (lf 107214463991860) (lf 1204359) (lf 1204359)) (node (lf 128104447402121) (lf 783713202218582046) (lf 128104447402121) (lf 128104447402121)) (node (lf 64327135043605) (lf 91270471270436) (lf 64327135043605) (lf 64327135043605)) (lf 1835200)) (node (node (lf 1006739467) (lf 6641539514444890226704) (lf 1006739467) (lf 1006739467)) (node (lf 6936804533563976614036) (lf 8855355984270085161004) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 1827037) (lf 3350935)) (node (node (lf 14161191059) (lf 6198817661073102192664) (lf 14161191059) (lf 14161191059)) (node (lf 12953559221) (lf 1080973869248577608) (lf 12953559221) (lf 12953559221)) (lf 7852564517) (lf 3375485)) (node (node (lf 1286173) (lf 7895918118056491204636) (lf 1286173) (lf 1286173)) (node (lf 12101532535098123517960) (lf 90169483231246) (lf 12101532535098123517960) (lf 12101532535098123517960)) (lf 132507192058031) (lf 864776894858919964))) (node (node (node (lf 4630814725) (lf 918844288233209928) (lf 4630814725) (lf 4630814725)) (node (lf 11068532865973856059428) (lf 7896107270340352737310) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 119311441748167) (lf 9002983976757023670310) (lf 119311441748167) (lf 119311441748167)) (lf 3211529)) (node (node (lf 86321394720901) (lf 774698306382430224) (lf 86321394720901) (lf 86321394720901)) (node (lf 1107986675349635222) (lf 7527172397661583638574) (lf 1107986675349635222) (lf 1107986675349635222)) (lf 6241755165) (lf 3375437)) (node (node (lf 99516339658901) (lf 6641602569237720039448) (lf 99516339658901) (lf 99516339658901)) (node (lf 1564847) (lf 1114120) (lf 1564847) (lf 1564847)) (lf 7986798631) (lf 878287698908119056)) (node (node (lf 122056462221454) (lf 8264916049926136627228) (lf 122056462221454) (lf 122056462221454)) (node (lf 59928551710789) (lf 9002983966861419020308) (lf 59928551710789) (lf 59928551710789)) (lf 1974505) (lf 1080949679992627228))) (node (node (node (lf 4765048839) (lf 1080976068271767619) (lf 4765048839) (lf 4765048839)) (node (lf 11142328850567594852390) (lf 7896071247040891846696) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 48934106603545) (lf 134153707094086) (lf 48934106603545) (lf 48934106603545)) (lf 3375389)) (node (node (lf 17043571204103) (lf 8264952072126085890064) (lf 17043571204103) (lf 17043571204103)) (node (lf 12416622745) (lf 7527172400960118521908) (lf 12416622745) (lf 12416622745)) (lf 1827031) (lf 3391835)) (node (node (lf 10671562903) (lf 7527082313574408159256) (lf 10671562903) (lf 10671562903)) (node (lf 680003) (lf 7969876220142187741192) (lf 680003) (lf 680003)) (lf 128108474212521) (lf 702645109250031640)) (node (node (lf 88255274378863047984037892) (lf 7527136358968959959068) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1663119) (lf 107763145932836) (lf 1663119) (lf 1663119)) (lf 16443654324) (lf 963877533244899358))) (node (node (node (lf 79790579942186610048679940) (lf 8264825971336519286800) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 1990835) (lf 7379508371979579588652) (lf 1990835) (lf 1990835)) (node (lf 123709622509769) (lf 8560181070686570725444) (lf 123709622509769) (lf 123709622509769)) (lf 3211559)) (node (node (lf 6420178585566483398790) (lf 1008885487811330064) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 1548459) (lf 8265042170506912530496) (lf 1548459) (lf 1548459)) (lf 1876163) (lf 3342691)) (node (node (lf 48932092846089) (lf 7896125281440327368728) (lf 48932092846089) (lf 48932092846089)) (node (lf 14430036103) (lf 134149814779916) (lf 14430036103) (lf 14430036103)) (lf 7315497005) (lf 83568521404440)) (node (node (lf 11745419399) (lf 6346436652957855711262) (lf 11745419399) (lf 11745419399)) (node (lf 1974417) (lf 118759604551736) (lf 1974417) (lf 1974417)) (lf 7852466233) (lf 900827139401121836)))) (node (node (node (node (lf 1335435) (lf 1008913530995081268) (lf 1335435) (lf 1335435)) (node (lf 828755251310133384) (lf 7379508364282998194206) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 102762974708232082422267924) (lf 134151425392676) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 3195139)) (node (node (lf 1155085) (lf 711647911599128592) (lf 1155085) (lf 1155085)) (node (lf 9002857884217955877012) (lf 8855446056262632734764) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 1827019) (lf 3473729)) (node (node (lf 15944596496403) (lf 7084261376612771282968) (lf 15944596496403) (lf 15944596496403)) (node (lf 12685058205) (lf 963882476215369804) (lf 12685058205) (lf 12685058205)) (lf 15638241477) (lf 3473789)) (node (node (lf 10478164998020038557708) (lf 6641584557038233780252) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 15638012101) (lf 107761669537806) (lf 15638012101) (lf 15638012101)) (lf 1657386792662171752) (lf 918820090991108124))) (node (node (node (lf 13221568645) (lf 1008916274136809507) (lf 13221568645) (lf 13221568645)) (node (lf 130303739125925) (lf 7896125284738862252062) (lf 130303739125925) (lf 130303739125925)) (node (lf 135804653068487) (lf 118759604551736) (lf 135804653068487) (lf 135804653068487)) (lf 3375377)) (node (node (lf 112711552868493) (lf 6641611572038928285712) (lf 112711552868493) (lf 112711552868493)) (node (lf 35737953542185) (lf 8855337970971087274030) (lf 35737953542185) (lf 35737953542185)) (lf 14832738461) (lf 3490125)) (node (node (lf 810733705035423890) (lf 7895981166252251250712) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 1441187619047702584) (lf 127552476479496) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 15638257863) (lf 810737552788455440)) (node (node (lf 303139) (lf 7379481341585722294300) (lf 303139) (lf 303139)) (node (lf 12249052438445024641036) (lf 108861718052886) (lf 12249052438445024641036) (lf 12249052438445024641036)) (lf 16577880275) (lf 810737553727979550))) (node (node (node (lf 13355786375) (lf 123158389325908) (lf 13355786375) (lf 13355786375)) (node (lf 855780147877691534) (lf 8855337967672552390696) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 48934106505241) (lf 130856380121176) (lf 48934106505241) (lf 48934106505241)) (lf 3490077)) (node (node (lf 9961448974183116652550) (lf 864770298930003984) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 106115288703145) (lf 918833285667848244) (lf 106115288703145) (lf 106115288703145)) (lf 1585320401457348696) (lf 3318163)) (node (node (lf 14429659287) (lf 8855247886883911794712) (lf 14429659287) (lf 14429659287)) (node (lf 1728707) (lf 8560262102494514708488) (lf 1728707) (lf 1728707)) (lf 1080992019110232232) (lf 783709901133471768)) (node (node (lf 99517145063557) (lf 7527172387765978988572) (lf 99517145063557) (lf 99517145063557)) (node (lf 1958031) (lf 1359910) (lf 1958031) (lf 1958031)) (lf 2023543) (lf 783718705078321192))) (node (node (node (lf 110511187370119) (lf 6420169578360718196752) (lf 110511187370119) (lf 110511187370119)) (node (lf 64324987412517) (lf 8855247897879028072492) (lf 64324987412517) (lf 64324987412517)) (node (lf 123159866687688) (lf 8560262136579375169606) (lf 123159866687688) (lf 123159866687688)) (lf 3375405)) (node (node (lf 1224988445433233416) (lf 8855446040869469945872) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 104466222563498) (lf 8265060184905422045248) (lf 104466222563498) (lf 104466222563498)) (lf 1892547) (lf 3375473)) (node (node (lf 10330573028832560971784) (lf 1008889885857841176) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 57729259987013) (lf 8707691942095406694412) (lf 57729259987013) (lf 57729259987013)) (lf 1080994218402152652) (lf 1008889885857701912)) (node (node (lf 31338833174565) (lf 6420241643651337650206) (lf 31338833174565) (lf 31338833174565)) (node (lf 15101173905) (lf 118760409858116) (lf 15101173905) (lf 15101173905)) (lf 1693417238545760312) (lf 963864884028997667)))) (node (node (node (node (lf 872488965) (lf 918839888039215168) (lf 872488965) (lf 872488965)) (node (lf 11745468587) (lf 8855247890182446678046) (lf 11745468587) (lf 11745468587)) (node (lf 65426915254343) (lf 9003074047650059616292) (lf 65426915254343) (lf 65426915254343)) (lf 3293443)) (node (node (lf 42333143932933) (lf 6346436645261274316816) (lf 42333143932933) (lf 42333143932933)) (node (lf 16577405107) (lf 7896017207143898185774) (lf 16577405107) (lf 16577405107)) (lf 6510321749) (lf 3178821)) (node (node (lf 29139004465157) (lf 7895918115857467949080) (lf 29139004465157) (lf 29139004465157)) (node (lf 4362592287) (lf 1008923970718318676) (lf 4362592287) (lf 4362592287)) (lf 15906676901) (lf 3383707)) (node (node (lf 120958896808084) (lf 8855193845887406506012) (lf 120958896808084) (lf 120958896808084)) (node (lf 15638012041) (lf 107762072190996) (lf 15638012041) (lf 15638012041)) (lf 202317723697256) (lf 89620667334684))) (node (node (node (lf 11074183301) (lf 1080973874818842696) (lf 11074183301) (lf 11074183301)) (node (lf 1062944631225090188) (lf 1080950779504394270) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 9076798002144061571222) (lf 108864805060676) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3522833)) (node (node (lf 112711552966797) (lf 783705505637187600) (lf 112711552966797) (lf 112711552966797)) (node (lf 3825639465) (lf 963865983540953134) (lf 3825639465) (lf 3825639465)) (lf 794719) (lf 3424597)) (node (node (lf 1237015) (lf 7084333434206809341976) (lf 1237015) (lf 1237015)) (node (lf 175926223028280) (lf 108860778528776) (lf 175926223028280) (lf 175926223028280)) (lf 15503777959) (lf 918813493921603600)) (node (node (lf 1351843) (lf 8855220867485170778140) (lf 1351843) (lf 1351843)) (node (lf 13758980237) (lf 7969732112650693017622) (lf 13758980237) (lf 13758980237)) (lf 958565) (lf 900806791725080606))) (node (node (node (lf 13355901063) (lf 5829855753602429288464) (lf 13355901063) (lf 13355901063)) (node (lf 1071961176664227982) (lf 8855401018067335692328) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 53332287332377) (lf 8707836081472738623544) (lf 53332287332377) (lf 53332287332377)) (lf 3440927)) (node (node (lf 11745239183) (lf 900799095949033488) (lf 11745239183) (lf 11745239183)) (node (lf 516157) (lf 1008905279020630068) (lf 516157) (lf 516157)) (lf 193520556802136) (lf 3473761)) (node (node (lf 14429708439) (lf 7896071238244798824472) (lf 14429708439) (lf 14429708439)) (node (lf 1026932878649893058) (lf 1146892) (lf 1026932878649893058) (lf 1026932878649893058)) (lf 1941613) (lf 864780748853870616)) (node (node (lf 8412490009117514285188) (lf 8855337961075482624028) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1843405) (lf 1622086) (lf 1843405) (lf 1843405)) (lf 7986913385) (lf 918826693899681832))) (node (node (node (lf 92919001391241) (lf 7526974222785304559632) (lf 92919001391241) (lf 92919001391241)) (node (lf 93091568025198314593337380) (lf 7896071249239915102252) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 123159866572952) (lf 9076843038133824847960) (lf 123159866572952) (lf 123159866572952)) (lf 3457327)) (node (node (lf 79724190736521) (lf 6641530511643681980440) (lf 79724190736521) (lf 79724190736521)) (node (lf 4362575901) (lf 1080969471202066496) (lf 4362575901) (lf 4362575901)) (lf 1925283) (lf 3539313)) (node (node (lf 101715094446217) (lf 8855446045267516456984) (lf 101715094446217) (lf 101715094446217)) (node (lf 57729259986953) (lf 8560172032700990390284) (lf 57729259986953) (lf 57729259986953)) (lf 1957999) (lf 756694358065217564)) (node (node (lf 57728185999399) (lf 7527046288075924013086) (lf 57728185999399) (lf 57728185999399)) (node (lf 1728595) (lf 129755660517446) (lf 1728595) (lf 1728595)) (lf 208914457788476) (lf 918829986595848227))))))
set_option maxRecDepth 524288 in
private def p19985 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x59c0164137894a04da36bc30b16f11b561858cca8da7177c62e46d1898634ba34ec4b719c107460db81d083d706e40f5436b86960daa332c69d0cc9196634e86588c7f1a7431f46b78dc61b82347c6e30d6d1936371864c8c3b1a3c30e42998dae0a62353c6d70d4d1ad637e86b48d5b1bf435646758dfa19d231ec6fd0c791aae38486aa8d0b1c2434246818e261a0230fc7130c3d1ac638986b08d071c7c34144038dea100a30ac70b0c29139e37784e68d9f1bb427346cd8dd6139a35cc6e909cd123636a848c8d1b1b44246468b8da61232341c6cd09191a06367848c88071ae420142e98d1a0ba230fc68b05d1099634082648c3b1a0c13240018c3a000230dc61b0001185630a80008533187c000418383060a62296c04f0a5900a628680288c330d4430c4ce9865633a2321c3510c8507ce0e081f283c706fc0f141e1837e07820eec1bf03b9077e0df81de86c30d441b0437186a60dc2203c357080d076e0df81da996f0c3465b436386a20d8a21cc53d087114961a885249aa70bd417982aa848b051c00e423f847e0bbc1224d3b822a0622662c32f198919ce34786729a4b0a6c17b470d897e3492380c499088915ee25b857a8d7b1c4c35e41e78372092c0f3435d86920d720f4c1b903d11bc621386c9891a1b2438486d08d431a840384437886e34ea21cc35300be10e41b846e78b16139c378870d0dcd1bce38086f286cb0d4401e83648d131c7c34482e8872314dc1c84d51862a0a5a2dac5b50bb906060c08d4f8066021a34fc3110475191629a85548517133c087843c805b00b4205810506ba051434f870b0c890a1e145828705ed353614e82f68723145c1c84d3b8866126a684c15703150e461c885528d4b0d24012835c8887110c2bb46a19a761a82296c1b90a6207a21b4c34b0a5a107c1b444fb9a121a92221c4fb0b9511062208495088518c623f836d08f10ac636b8630855f0abc17882b09a9700c407f8d448c6b1c0431a43a18006058a14cc2150742022a14ac29905da0a52655c605171732640d4443b899e0db421d416f872e145c2a9416982d22e740b58bee82d305a40b78ba0971306fc01d81da8bab0c7c26084848b9f042c099457d8baa13b42e7457b802a02ac65d44eb8afa13ac2bd4b79895a0274696856f04662dd638b867b8dfa19ea151c0e300390a7e151829f05ed17ae19782a8839f17ac5b981cf16e917c665582508bdb117448345eb8bd62e242f68b848bd717c42f78b8a839f17ac5bc4029836e00a411681ce9a93042c09c4d47812203ba6a2c09101893346668849a9a1b0ccc6864d438122030a110c1c3044200726a0c32b068d31ae008850486bf0d441af4c6398d617b42f58c6298d731ac2f88c829a7f099c17b4c5d8bc6178462e453b838214ec2824d3d8b8617044654d3b8e1a18ba38ec71d0e3e1aea69cc21f04ad1c4620887150d7f1c2435f46238e22188c36d84d88e0f1c542f986258c4a1c1a69bc4a30bf11a8e38586a29a6b2f2c5f181fb17ad34ce0db81ce9a63014c04340c9860e17ea049c21f012603ba063c0c7000a032265ac3311969121624284d89a030c746804d2f8bb6180a696c30b0ade17fa695c4db090b0cf41dec6e10dc61a621dcc3b9090a0ef2694c49f08b6135a693c4ad0ace329209ec42b19fe197a09bc4d9081a064a046c137000e04f2045c08d0006022a30cc04106c1185e00086190c2d349626d8d238c0e348664b86d88c971c2432546438a2e0d7a310c6210c85347e13782f69a3b099c1554d0186020cf2292c52500860d8a334c70d0cd1043608682f68cb7340432d462b8cca136c31586e49a2b345432d4d1b8afe097268cc4b51911345e076825c9a2b1c7c36c4d13843e0972688cd0509b5343e16e8ce89a1b134c07681b28c831bd43204d0b8b6a172a684c70d0d411b1638f86c49a0f194436d46798e2619e2682cca10db5340e3628d018e3e1c3a365c6e30d9533fe31286c899fb12dc67dc313034133e61888cdc991712dc6454cf78b860c1c2fe4cf58df6166a679c21f04b1156629a85528aaf155c274855899e30d0438c4cef812e157c66e46fb8e3a1c7c37b46278c4e1bea664c309199133b664b870e99d71c846508cd899d30c441a34cd9860a3362673c2dd068d339616c8c9099c70acc17a826099c302ec0d04cdf8386071417b4cdd843e090266dc5e10bbe300a66cc4b10b8617f266bc6270c7a03e266ac6930ca31c4c3284339997e0ce2669c1d3062a08ea668c1110361333e1aa83570935333622684010829328e651859e999715a41194cc9896215a42ff4cc584ce3312663c7110e261922662c21f062a0bda661c4b10325330615d85c3067217ec65fcca10d2532f618b812f033d32ee0d0819d062e04e265cc2d5031532de25885fc996b053c0d84cb38cce19b6385866c996303445c84caf8e520ce434dc62b0d3532ae6558606995b054c0c54cab8e4a19fe37e867e9953094437b867d8e3e19f2653c10b003932962cd85ff19471be4650c7130e21327e0d58c9d8d22326e38f865a99331c9c331c6e30cc5325e38f871c992b0bb41554c9385ae32461878346991f0cf4646c71d0e3e1a42645c0bf19130c640d0465785fe0cf404c86990c5306541a0c6290cad0cfe1a082df067d321e25282ff0325137e260831f0351137626f848109b9) (ReplayFast.packedGroup 6 0x367e1928d9e9baf127c6eb457b800a15ea6dfc3251b7d09fe15f827e9b170c146c54da5862a3692201c34f080509960de82648c3b06f430e4cc18612389a631c4c71cd131861868e4896f30cb437546e1860233022efcc630bbe179c2f28c6081db134c076439b87362de2030c0610dc139be1938c9b192e39ba738c32d1c2d39be2638e690352175c09f843e9c4f12bc7134e6d894a0c1423584d91a0e3892735c71b0d363402734c3270c09368e18684b10ca232840c98da3196d399e254811b061a064a732c1ed0bd5398e26183210bb637d472d4e4385fa0cda0dac4af1c8503b619980ed036914f629e843306e1398625f84d89b6b0c646da4e5f8166379272ec4bd094a136272dc2c7067d39660af81ae827b04f40d44e578356355c07d4e55898a050c0d44e5389a6037606e81b29ca31364727cd210c0935761978d5c9c9b053c19882a89b43096412e80911b41392e1808d849c9312c40ca4e47896e0682722c62b0355390e04d81949c8311745754e3f8942136a1aec02f0a220d72221c51b088538f6272860a87830f042bb40b7816e15da635c01318d538ee1ee85769c7338e4432811b10f138e6090811d10b938de68885fe8a3b14741af461582ae062213ec50f04fa185271ac8a701422322699ccb31a6538ce020813a9c63131c0d54e2f89620c342ff4e2d993a0cea29fc0610a7d22ae019813a8b43237443e80a111551576289855d0b4215e2715c5390aa936362638d8c8d4f147435348a58142229229dc55d0a751a9e1e0835e8a5b14b433886a706d5169629985a494ef159c53b4d1589823452714c31f0675389e05081949c4b12946c54e23897e12943404e2188fe110270fc22504b9387603380fc9c370cc4268815f0361386627a84e90ba1385e268815103613856198815d0359384e2528e0a9c2312947058d0709b1383e2528e0b1a0e136a68ac1ab046b345426c4231846a0b841184e0d992e326c1938de7035615fc06583da8e03133c38083da9c170c2404c81949c1307b412d4e078802113c20a4e05825e0a5212fc4cf06de0f6a12dc25f05e6096a6f2c3171bc9380e2508d2d8c4634b2700c3eb0c1937fe0f682ae9bfb175c1554dfb83da354e6a982589bf31b1c6508d809bef12d465e427f8b860c2c2b485fb0e2a1c5c342867b04fd37d664686049be7128c67b4df1843a1b5a673c32b19cd37be0198088846708742b580a1046537b621c86e1055537ae6e687149bd316146f3c327098e181a1d5c3ab01293796097819a9b4704546d14dd3865633920cbc309032e172432c871b1ba5378e25685fe9bc311744b24ddf8bb61c1c65b4d1b8196346a173c0971bbd09fe0e4822f05ce09fa6efc115033503262e180c89bbb127c22e84d69bb702d467e4dd988ca17ca6ebc45d0829375610e82329ba715bc25686009ba312b46964dcf880211342154dcd8d7e10526e5c1ef0bd515c62b985710a0936c62618db09b93176c6e3c3210c09303e1948c0e9b2b1c6c6c046f999ea166c2448d950df1371616883469b871614693471d880211342ed84150e3a18126bbc4c5064e176c6bb8d809a7704fc69d4dc183a60a3a6dfc5850c0d36f613382929b67175c6d94dbb867217f26dcccbf0bfd36de34783b49b6b12d468c819f007202a4093801c9ad70c646b54db382ae10fa361c6590d8536c62ed86049ad712d46b54daf8e1e33da6d6c51f03c136ae38a85fc9b5315142cf4da7994617e26d2c1d30521368e2dc82929b43016c00e4d9f8b0a33d26cec5c10b862b426cdccb70b8225926ccc4a919ed365e65085c10bf133d667a86069b2b1ac41dd4d93899a32d26c8cb75045d363e22884dc9b1b0c9c3028c990355362e08c81929b13328467b4d87868e0bcc11e4d85895217042fe4d8389120eea6c0c5c1196d35fe67685fc9afb1afc2084d7b865609726bcc4b50e3d35c66b883b6832f0c0c25380a10242065a6bbcced0c0935d631287149ae7118463e4d718d6a1952365c6cb0e4d1a3e34787189adf1c5431285f69adb1c5c35a83ba9ad702cc0d04d698ca219226b3c51d0476088e11185769acb01043764d63865235861658c9083b700fc0ed4d5f827e175c1564d5d83da095a6adc2d10aad077628c81dc99f712d467d4d59896a06826abc63d0cc1329e02c8ca688331a0c35d84189aab19b40f44d2f8076077a2d2c5a502dd338e26881b2886300f41b0442f886210bc24d46158c2a07421eac3d50935338628b839706c91a2e1dd86b50d1519ae28a85528c67099c15646158cd6048a29fc53f03e5028e30a86330145332e247843e8297052c089417b86220d1c179824080a7014c0bd808498bb00d40ed4c1d8cd207421cac057072a022260dc4d3036119ae320866a982b00dc1cd8088982304bc18b84b7033d1c4e26a86108e171c2c2108712981f0b4c1a34bc189b21a0436d4227844e14125dec4f30aed1bf637e8bbc8dc70cb43714bbf88ba23b230dc46b08a221b206bc61b01ad2de601b851706c51c7e189819e8e27109460e470b977e107c5e047098a6a16d20ffc1ff182118d625b819c8c3718d430d46fd8842108c60d4617811e185a37ac3a901291bbe1978ce2835f134c0d746ed8a3a0d8a052c0a500391bae26681b28dd312d40ce41ff982a07fc607416382c60cc4371c4d303651b8629f8370805b)) (q (ReplayFast.packedGroup 6 0x140427785d08cef19dc6ea4dad8662394a0eecbcd03ba2fc2215c42b19ed00fe120803f1b593cce3908dbe8cef3ccc33b4ea3861a19446508c611d46025c7aa4e8788b2050c7438e549ebb36fc6768de281bb134c19680dc9eb733b42ff41db9712076c0cd429b85ee0a6c12b4f538b863d4a00ccf59003214125e4c0511792021a787c0b9025a066a635cb5f165e03cc5c8401998d60064077419d896e04b40ce468782921a1a05fc319017d3c061968c1a9caf034472b4e49864a392254bca6103922a5a776c1c9179517ee2b485fa833b02ec0ce40ed82be03b2031c36f00c53bae18085fe9cf33c3c760414d81d2053400e4e07823a381a655c4ad19ed17ee2e185fa8c9b15d473c42818c9a0a0213bc3271dda36c2131c32f03da0c9c2638e6519560aaa117c5fb0cf2187c13b822e849b1974330861f0cfe098c775824c951b3c042b38a8c9e033c0454b4e7f857239fc6c54f59802e00440774f578afa2fa27aac55f047d3d4e2e08ade9e330c3478c4f2586560c447924f5183da0cbc75c4f4f83da0cbc6794caf864232ba1c9c393010d3b1e2e18ec6802b005400380c29e9b0d641c44f4b9936325c68d4f498afe180a6e2c3291b893aa617f8ea89e8f0c1c6f14f459e3633c46cc4f43837e070410c4f418062030a79fc5670df13cf613682ac9e2b12c478a4f299e521a42796c3211e593cee3488f39992e36c279bcc9b192e38c46f380cb0afe098279ac32b1b8917162bf82588b7b16f42e284e69e67325c6df4d53865e07b41688f330cc61c9c6318de70bae15fc6a94f3385a20c9c2638e310352032c09f8f2f9e5e3572798c25905aa3cbe17a8e649e4f0cbc7934f2d85760cea343c26d1cc9193632686869e5700ec0f0c51903c13ca664d8e309e4f326c64b8ea705ea346a792c21f19de1c8432e8d1a9e47196438d8cf69e4333b46d84f1f8a2a155427a85cc9e3b146411f465b8cb633da78acf1519b13c6e18284ab0242064a677c30d096219446508cee9a370c9c68d4f199d9e33c46f14cef98c233bc2ff4f178a2a173278ac7190682362a763c4b1061a3b1c6304f13802e00240614f11800604d2787c00d00060312786c01900160302785c4c7064e06a2718c3271c61148e18b85229e130db43804f079ac6183a291c12f0a4637924bbc97708da1194586497792ee11844b44f038a8a3c0c6c2468f87721a3c6e84f05861e3502781c4650b8235ba780c56f163910ae241842a8deb089405586f49dff15fc065825a995f32bc3034efd844a0eaa77dc1c3038209625bac30b0ad21b545ba85fa9df305740ac801c8d97119458f44278d96109a0ebc405093504c618b813103ad396e17e833c8cfb1a4472d41a7993619f40d3824d027e07941544e878cbe192c0b9457b862e12dc608869d0af63a1c7134d2f8b72045470345238a4634bc1474ef799423612753c4c7064e326c64b8ea68a470a3c29182929deb175c2224ef387ce11fa174c2e91c9104f6262844f0279180625685670c010ba633182e89de30c2c6c2448b8822122c1da4eef81a236326abcd5701e93bb639386631ca93bae0f282aa9dd30c8419e4ee78592019c0bb4ee5898610aa771ccbf06793b8665f8cb684a30c942c282509dbf0cb40d94edd8a86167a76dc11b1b293b66164817499230cb46484ed789a632d274ece9d1ce533961968ce4985308146144ec78cb23b1a66accd506751be619285850df135a66b481769da312ac768414d829a06ba76acd0d14513b4e25582ff1da3046c0c94dcb82a6372a75bc11b1c0d076618a81d91d6d32ae2eb813f1955125e24b80a901293b3e18681b49d933b2432f4ecd8bb63632661c30d198504f6200813c97170c9c2638b8b1bcd3ae61938eb89d97099c1544ec98c9605d2763c71b0c013b1618a81310172066a125cbd71722092c5f34ec380620212049c0931a8e0902760c031010d36561868cc30cb2365275fc05101122f2600280ee83fb3afc10181fd17913afe59681f716553aee1928db09d57134c0d88eab03651bfe1918eba8c7f18fc37f4eb9843e095c67980cb0afe3ae47184ebd83e2096268bc57f043e0ccc68b4ebb8b0a392475ccc991bcd3abe10f83331d5d3ade05c823a9abf357c0ba4eb580d211b40bb4eb39c3625ea758c3010bf93abe2c88d169d5b0b3c30a4eab828e03a2754ce970369075e0eb828e9d4f318c6af81a89d4b0b1419f4e89838a3a3268dcde71a3638c2742ccf118c139262638e48848b05341224cd786023a1419e40bf817e3a22151ccd70cc103a607482a29d4712c42ff4ea1864606aa74fc4b1061a3a740c940e181ce038274eccf1196d3a6e2e58290825704ac098801c9d33172c14a4e9799aa0cf274ac14f01d93a4e64e833c9d230bd4177829081c3038400e4e8f8c9a1a62546c56915193a36134801c9d170c2c2588e7319e217fa6ecc5c11bb13a2625b81a29d0f04ac00e4e83833e3a0c0d0422799be089c17b4e858d2632847254e83807203126a2c1a1033e00e46a24e819ce639fe66a833e9c9303440d542979c920a5a142c28505ed39f62b48be49cf719440da4e79863202fc1204e778602374436b871b05ca1a6c19e4e758ace328c6f1c5671bc539ce2588e0a9cd333242588cf11c15392617a82429c4f0c5c0cf4e1d843e08f22c7c09d1c3916362c6858f0a09) (q (ReplayFast.packedGroup 6 0x1c1a7f4c3bd06751dc6235845d0ee13f9e0a8877c9b13362436d479b894a12843cd4e578646395a666c4ab0b8e33327cfcf9f03251b0e78d86c308293f9623f83509f6b17347d6c5c317d13cee1898b569d0b10245d04cbf997e38a242bc3211d09205e1878dec8e03175c38045d1902e09c4277850110ae17442e38be89e5b152459b4e8585f63cec7964ceb8bb633ac6314e3b8626303a6ddc3011b750ce618383391b312f162128bc4901f17044074ded84ce0b2c1494dc19ec61c626b8c26705960ca4154480f8b86203a69ccc0717de09ec5e9478b86260c3c3c54d2588921362678c09d16cd1e560a88794977310345dc443d899210f2671c32d19c533061888d868ed70cac69c4351999e0d44233846110ad0d463b58351180531de247819e86a331dc1bb835117ed31de1a98bfc98df31dc1be8387070631ba5a8c37506f62d425aac38116a930062e08c0a977713bc28085ca976f132c24d483989c6126a0a8c15106a22f720a8c1510ed620e41bb8be290730d4c5ef476b86e613dc27785af0aa51d2e5db8cc28e83099c18a8dc089773ed466044b989723b3a205c1bb037a187a1aac4b11b6e38ba0a8c151199e2eea0a8c35502a20f74205435586aa12ec36d8651194231841d98e2e897712c47c44151881612c40a883550db620e442244b9813635c21aac40b09720fa41aa44b9999e2eec20584b118c2195432886b50db6136c24483b707ba054626d84bb02a10d566678bbb08160d541ee874109720f9c3a544b9861a12c46f68de30ace12246db43cb8b823f2a1aac0970796026c1aa43cb881613f427785ad1c750d5620583dd199e2eec1aa818f097105461a9835709ba136c6c7846b0982212c3b581510f8d0d561aa83510796300438c86b709ba11744224ccf89c2138c6674c019b0221125ddc8171e8a215a40bcf07102d2ede6788e2e907319446508cc3081e32da205c83909de14041a888330b9617046ca840b180d2e7e2dc81151d3d20e62238b9f09ca12fc41c4b9f973e139441c4b9f9f9617044194b159d0a38ba150c2a11a49292e08e81191331249e52589970236249a037c0f300dd0dfe1bf8fac94c30c2c2b484a30bfd10362068bb708463002206c421083e2eea204c40b173e10245d2440b881a102c5fd420597c608145ed4a55962a29842a18a54962b15142a48b149fc70c3419c8e2e9fc3135430546a588d63f220f5c5af0aa906e60dc85b109ce19cc0f546a18d421a926f6c5671bd93f7e2b4856f11d53f76189819a9f930c842518fc89fb716143864fd9863e13046954fd7861615a46f64fd5898237b27e9c31119dd04de34986990ca2328435b8137196d3a5e08d8cc31a0e3f4a351c4cd065a06c21b5c6a306d5321e74b8c869fa7112472e4df58642130c6fa8ee8952f2a5c5734fd1952615bc58c4f559eaa37ba4bfc97912fe116c4b54e4f897e393a0f9c05503e53c460078f109f9f11ac26e4fcd896a068a14bc31503a60a5a7e5c4b109ae341465b4f299e520cfa7e4c3011cc2394436d86e519421a6c7e3ceb10bc60cea383c7071d610ebe22e85c1095a100425e8ddd0db21b6c35e8ca1082217e41d786829f8b0c446074fc3860215a46dc8e5a9dfb0c9c6d84efb897a114426c4deb9b3217246f54b53864a39421bfcb53070a0dfc61f468785aa1a1a712c3051c4938de0728efc9b433bec6d04e0d898e383238ec4c30e3900b61a4802c9bdb128c71b405f80be37b27e0cfc115d6117c4ac4fc188d2116c4ae412985fe04a2691c4bf1a4613627dfc46b12213ef618585fc9f770c240ca4fb985d60ab27dbcdd11349335622e898c825333540ca40ef825203ba7daccf11ba13ece2ff87190d6e3982120c65118c2025c18a824105ea368a750c0d11d413ec6267843c87b712541ed4faf8db6136a5abc329068d2d4e6218379189500f601e8360969f31dc5a78b5316ad3eb65a18b3d06ee2cfa727ce4f09b53eae25f8dc69f530bc417582909f4f12fc19082fd1a553e860df8fa09f4b01a40ba4201965e2f8c1008bd69f4704ac0cf4f9b9b461b6a63bcf9b18e20de463b4fa1838608f27cfc6510d263e76190833a96a70ddc5a94f9b86fe0e146364f998942127c55c4ee986023ba2077c40501dd3e5e17e8ee89f2b194436d84dc9f27055c7654f919ba2222a7c7c4d51e0d3e36292835f0c32148414a4f8b8a2a14641484f89897e136a7c3cc9d1cb53e161908ee2808734142fe403d808600f27c1c45108ba28ea728c4bf1ca13e06252849f11013dfe26a860e9d130c5c7448293052206fc0954f7d864e34527bdc32304693d960df8f649ef3026c4c0414b93f633044c340b181620072077c26902950016002800301dd3d960e082169a231304688428588d60a1211ac4c1046a06a264fc09d0132262a144c31f193d0a162288f6480830a24142403d862a00f402082969eef114422e8afa82a30544239843c80b3016402d8eca9eeb07dc5e54f7381362692746c31719be3a3417b4f7189ea13a42e54f6b837e07147b54f6f88d6117448e4ee386023b8c7584f6d816a391a7b5c50309e23a6a609ce4b06020ce25b6cb6d045a304a7b4cdf113f539062338e409ecf117445743db89320f6a7b2c45d12e93d8e35b84dc9ec301a41c54f5f8616299268dcc971936087c1978d1a9eab003c001813a9ca7) (ReplayFast.packedGroup 6 0x6fc2d5821717ae2f2c5f1875300d201c20c1c4ff09e215e2042c0f109fe13c40048011010e02142bc82b502f105f604b8e551c8e1f7a0bcc5511e85014e04c82b50382071472680530ef205f40bc85eb055e1e0c2eb8eee82f3013472a8099038207147268779037e04fc0ab87a5098a060c14781791ec9060e04c830f0f1a0c7c7c381a882fb01340298e5501320ad40e081c51c9a06fc3c4818301061e44139817902ae05f43d2845517a609e45d0427386061de415a80f1038207140df85eb1eb21e0c068821d171e09cc1744183809a014c72a82b51ec9014e02980971bca0ad40e081c5013a006c28181bf0306174c25b839503422cac17580f305522e3c0ab8407074e0f522e9c8090b9221021cac1c1038a12dc31a81a102f20bac154418384f605fe2e0880a80a7025c6f284f10a06174c5f4404d9cc203c45ed802d83822f5c0df8bcb038234d40fa8009002207e45978053030602240428395182a2ed45f0837302fe2f7c5ee804d08422e6c288802c9cc307d407881c1001200440df81fd01120e7c69a4e59838206fc7ba8bd69cab1f5404c877e9647005c00880090386163407880c1038206fc5b08b5b16ba0b341678085164607e43ea8e810efd0976197821f04ba0c6417b826d04de0e8405480b9003934760f68d1c98bf395462f85e118d139562f185e9190122d67ef88ad0ace22d21e5c45d0795394e7e986da969b2d445a64e2d8432077c3ea40c3801a000c0614e059c5a06a2149c267059e0a4a6f5c4a90d01372618f8e931d4136e60a18453046936d6250831f1b4315bc5ff400b8666002a699c3211e7133466cc8ccf9a0a3772653c45309b130e618984b51ab230e40cf4c9d897a054a646cdb1191a174261cc6a316722de2614c4c11d412ffe1808db9067918ce25f8623893e188c6cc43ab864218ca1d0c21f04ae33741d0823a81cb087c05480e507552f4626284a109b62eee36c86c3992e3bf211cc2ff1f3d07a60bb8e8f0675002e26686eb001606c209ec4ab02421b0a023c1430279008e01181f9008e34cc0f44237846e08e417b4b6380fa01dc00e4b39812200e4005406f83660bac0d0401f808a007c0374153893e1362057c14902a602ba005c00b194d29de0058fa28ce3002c744458d80163a32095c00b025515ee0058ef8829b002c0a64245801609122b8c00b0af514ee0058eaa81d3002c07440e180160382113c00b044d149e0058da08a13002c29d4505801636d2158c00b0ae10886005858c8407002c11041d18016141200ec00b003901c62938047040607a402385090406008c33786710cd20ac40e882c100e1010e25184bf1ca2136416f80429497128c7d94927895237aa422c84514ee29c2422c56f0ad22b6a419c5130fb5203e18589fe8fb716a42bc41a3810e00cc0d147a99c02183a3cdc5af0aad14b6298804f0a590dae1b586668f170404760478789d217723bec10f19a20bac0cf40b19a02327472440af8016029c05840a5801602bc052451f9496249a1d0c00b0a3e14ea003c00707411dc67b187268ebb0ad47934739897e3722212c42517f91ace35f86b28e3b1704254871c8017002c3cd472f8d2238a2005c00b1efd1c062528e61077a1742319c2fb05720cea2e8c2ff1f39140636c84dc83f70ca40fd44fd8596347227bc4bf1b7d13be25f8e6c8017333c005860a86a70c947ed4019865633ca005c00b1f8a0062009c0b30475002e66785d10946333c2e8800b0e321adc7c4400b80260fbc005801906220ca41a382d1010a358c27784f709fa019c1a944fd99ee1d7227bcd631ca6203c59c44ef99ee1f6a1a9ccf70e710d4616085f685b30c2476841fb859618ca00cc1fb0032333c7f285d1108a0f9c27785010b9620cc3b881ff8b82301a0fdcccf108a006477941e3864e39520efc1ff03f607dc61440199dae00620a8cb6317a208b45ff4019801613bc00c81df02a22eec0f1880f17d1078e16c8e0482a3333c2e8835106a605443be84c1064e128c26d86d91936325c71881a91b62318c065813f0e021ea200cce3b03c630e427b832d199e00642e844f785ba13bc2808c93068e17340a88fad0f1500663978f0d09fa13dc277850100323f9c63584c100ca054472b878685d30c9c17441e383c616bc42241e385ba13bc0058dd303c607b410c425b81be096a692c62314c130e61f78844909711ac26c4845999e182a41fc4bf1fad20be6f387ef99da37423e7c4a9080204746f547c7866206c20fdcc2103f630e2397c1510e5d1f0619082c702511e6e66785d08f2b036c72c473385a633a21a8c5a706a1180e25f86028b273e5471243e99eb6379a1abc6511f750d4671e857f09fa13dc2c983e906a2343466785d107ba12fc39987270cc61adc71f8ccf0ba212fc1a983570f8e0c9c0d4813f1f62212c422849f1a491cce66785d106ae12fc3018de70bae10ec36887ce86a3343466785d106a220fc3e084bf1bce1c843938ca10d6e38fc4178c8b14c21fba1f4c35107d20f743ca43e989fa13dc2c98d0d199e17442bf879b1fea0fa427e84f70b2634342bf879b097e1c3426d82df064e1b6c399877d1cf61f1a7facccf0ba20d443e083270e193fce18983469fe30c7c17f833c9fdf0c046f14fd9894a0bfc7ec4fed9da2046c6b44feb8d6a1b7a7f2c3731fc91c1e15d85c30bae)))) (q (q (ReplayFast.packedGroup 6 0xadc09f84c5063e0c040fe8789057638120fec4f10a0606fc3cf85cb0952100472585c1089a0a5438a81151b99060e0c18b67010b02145af41eb9dc20cea0efce311dfe379a0d3c4c108d6064625184d882f3304c3cf40db8382070c19980da82a702640c8413388be054a079c0f303fa1db2079c179034e202a029c32900a503061758f6a8103128c7de405380a6070c0e2834505ed014e0ef84f909e20d1c02980c104e60c3c3f483130f020204060c1c1037e38b2040c1c10386071430485a30ff6336412c870f097e1f9c64b83250b19014e1a380f300a501c627c84f10aa9014e0ef857709e2140c0df82f9061e0c4c029877f0fb212c42e6807119b217ac0f540538ad2140c7a18f1700a613e42788009037e005c19c855303d6020406040538a063d0c78b8541038200240e181bf002e154430485a304b2014c3c487ab0f22170c23384a303d63ef4060871500fe18941a8874c80a706fc25880531026201c23384bf010a13646838c6080a700240df801700a605fc06081eb0486026411340538012006c099805305d21dd416081191755014e1ea84bf038207140298759196e0c943878c970b1b37f43024273873e154a0f5cb6f045a305a0efc5770386071417b830f06260d147b2858d04e63d9427c84f1038206fc0f581de8b1b0d1418781c10a0606fc31481df1e2e06fc0e0817d0b1918a61a28f650faa1cd42b4856f0fca0fe43ef45eb812e18a438c458d982e30ac0fc8b4881b7036c12b457799be16340df81c11a6a13fc2bb458d861e13c4281858d042d174e5d48bb304f62e9a2c6c34509fe3d0c2bbc83317c90f5608c8b9a84e7002400b80f10182395413943958386071418882f68673170c40c42e98b86204a121c5c30e6d07f63ad81210e9907de27f84f1038606fc78985770485069e08c879e833313fc2788c8b063215dc7d0417f80fe3d920bcc11b023a1e22026c70b0dfa3062016c0f10012004400b804d02fe07dc2dc802d0ce203045af402d838205fc0e2833905520ba40fe8065005a0134078800900221fa40cc8e1b1c9a021c0d3839501ea18e433c81790fd21ff410e86d510310e56016817f05d20ce402681fd00ca1fa46868198834f004400d80cb02c506660e287b704c61edc0e287fd0332087419180f5034e18da19cc2e903fa01940fb85b902fe01340df8331065e3ea43db81990ffa355c72442e98b8607da15bc4f90382140c2ee82ae844f2d6c13d8b6083fb00b40bf8f6483ef2fa427885030b9506663db80d10ff905fe01684f10a060b342e68be9005a0b340bec5c302fd0496320812480a7170c3ad402d809a03c401687d502fa1f540298bdb0012005c06080c50faa070400881bf03fa3cec76187eb18220adc3f4402d809a2d7c0168bdb01e2002400b80c103ee00b427c84f10386004428181c5037e3cec3ee8bcb05d20ce413a832f044e16340cc87d904f22e6a19cc0090386004400b8331029e16343a982b90fb109d63eb80f104e90ba607881c1038a0aa42f583310fae09d67ac8cb10f6107de01680f39cb22f6a029c1c1037e2d6c5ae81f716c100b6078802d00a61f5c197804d056a03cc1658b230fb903ce02680f304e71f6427885030b9a170c5b440f381e213c40048503002e0304079831702fa085e7da87d882fb03c401640f381e200b402984f909e2140c0e287d7065e089a029c04d01e200240e181c5002e2d7c060805306520c4c17b40718b861f62029c0f10012005c0268b5f0182087415a81c3038a00b43ee82fd063a390c3488c9b0d12014c17b83311c921ec2029c1bf1796066418b8b9b04ea1f62026c1bf009a09cc04e821700a639540be87d706260c5c3ee87d9010a0c743704053842e03c403881a51eb209cc04c809d00a6025c004801106722e4c07980d1166220043c182e9072a021a19cc21701e201c40d28f5904e6025c004801105aa31ac0438cb105d302741ee880080e309cc04c809d012e01c417583310ef2391c3e14071842e09cc04c809d00a6025c19c8e1b09a632d403882d117b501c61398099013a025c174878d00e2207a174c27301320274026809707aa01c40e081c50f4a0ba42e982aa86731ed43bc87c3096e33f419281a106721eea2e9c5d71be9085e1398099013a014c0268097065e343431a82170ba61de43e187bb096e0c840d08339862e1edc19c87c8842f06fc16882170305174e397881f0ba63ba2397c72f0f1a071413182d500e11cbe17e831f066e174e348832f0ba518d604e80970382070c72a87df0f6233f419387dd1c863cdc34843d58ece2124731881e85d339543d282d1059a1e3442b878885130a2419f427380a601343ea8273059a0b443f487eb05f60ba41ea8d0d0f661cbc2e9c1c103863cda1eac053009a1f5413982d10fd60b343f482fb0fce0c7419b869119360f5470d88570ff10f563f38e490f650ba6198832f0f661f9c0688f2884e7014c5ed421789fe13c43ed8f4280a7014c15a80f10382071410b8e4d0f6609cc155832f0fce3d64658427380a60ad410b84f90a0617742eb81c1038a39343d981570bd63bbc3f3421780a61d5415a84f10a0607140df821705821fa41878e9a842f1d5416387ea80a7014c0df818397ca02161168bca80e3002400d808480a701340298070810b12dc65d4071810a2cbc0c182b50382) (ReplayFast.packedGroup 6 0xd2c07e838b0d5618ea278c59507ca0d241a5873d09e2150c23684fb97ee300c1c88bfc89e30fb43954087806e015c043448d824e036a0f4c11d03d109d61a4834d04e912161a4834d0f8a09d43bd4483860212b4105442d8642109a09ec5c70279109e1a7834b0bb636c4261842684170d241a685671b6e378a0e3c54500ce071c105427d89620d241a7827c88371944767427d8b8209f4733441989620d241a78d810b821c4220bc34f0696176c2164411858e17421b4c1e50a8a019c104435d869e0d34246866503510d5e1638c1286ab12b42b38bfe868b0d241a7834d0952170420c434386020d3c1a686830d221c3c71485ef1d610c6e25884ad0f310bd62b38e2e8563214c151c4c7045d09f66be865284eb159c1aa425d86920d3c2e084a90e22392a12cc301063e3f1a117c4a9045d09162e084a9082108be1a4834f069a17046be868c845b0d3c1a58143085108ae1878d3e8443105c241841a8077087c176826d047a337401d8016842f117c6cc89270e32121c35b813283ef167437d8de683a3013c1ba836909f60d72070c4cd01c206c20e1c5ab0ab1070613885c30afa2fca0dcc32f05a237ea07dc54500ce0b246d4859d02ea03ec10582090bee17d42ad85830092143c0dc41bf865239946ff81ed05ea175c7a4825883330c841808fc909460cec2f485ef1afe3eaa0bfc4d3074e12dc042877d093505f6733845f1f2905e62508f8882cf1a6435b84bf0946136a080c10102ce240c090896482cf046408e89d88203270c4a6811b15a100ae080803100a2350c015878a8013002459c414d80122d8a057c009015d002e004800a826f002412e412b801230e2052c009014903ce004834481d3002409540e1801215ea06dc009029903060048244816f00242b840b5801214ea042c00901d101c600480e080a70024158402d80120882015c0090a09007600481d0802f0074004c00903ea005c2d78070802f00240e081bf1a69004619285f08013004400b802b03ee0b34004402b89e2140c2e6817d17d1005e00881c1037e005c02983111f420a8c1a182190b5202da00bc0170c1e03043af878d1db6208200bc60f01821e34008830d002e025c63086590e3636144104017837e005c16d80f302fe0214745873a802f13c42818fb5100500460bc87dd00221dfc1908198802300ac39a801706360044016401782f21f7405a87d5042e322c00b40b5845204dc015c1790fba00ac0e181bf01b6059c3eb831d04561dfc00987d5043a396c3498ca11ba21f7c7b680b5062e021411787d8845705e43ee802b01b61f5c18e8199831e05e43ee81bf0962030410b87e30faa396c5e584fd0d2608b41ab417980560cb41514167838606fc17e82ff0faa004c3bf402b8f62070c0df81990fc6128c01587dd00a619041888097047a157c58a877f045602cc13a8734805706fc18f82170faa00ac3bf8bff1b6a02143ef80b5026f00b439a402b863e085c3ea8301063e13040df8bcb1dc60cf42428c8702f204dc0b3802b020e09f210bc301037e2ffc19e855f0d263e8475183190efd066627f84f1042e1f9432687dd018206643ea85791cf919360e181bf00a619041888199047a025c3bf855f1629085e10b86090fb9085e3d882170ea60c7c1638c130fc1085e06084f10a0637dc10b4641838606fc34f80528c6b11ac242428383920a0a315c3171ed9094610e82508b97378c3878c971bd1006e1858dd10ade364200bc4ad0fbd004618c8cde801313c400480110a06005c2e58671003518a67258d330e1d17ee6bf8efc8bd704fc77a458d8ace12b41908bfe8aef07245ea41f7862e07da2a8c5e11f9113f62518bfe81af17845f5408f8092023c06b44f998ee06c226fc5ad088511f62b7868e87ab0094350439d89ca0e7423e42b79dee1b6a0c9c2bb056d059e17f86910d26326c32884df02ce064a1e4c12119990e561be8b5086a30ca427e429b865e0a6a01ec51d00790d1618b8a7686730c0c2fd43059776363a175c31f1cb50ba610f864c856f3fa426c41f785b63daa009c319002502de0df82eb03861834029823b016e06647d083c903ed02de27f84f1038606fc11d80b71f410a8e1ca805285231304144c62b185108ae1958394838b0bec69541b5860a06d20a7cc2901a20a8a09ac0d1051103ce148822b061e1faa060c14f01820ba400dc4f10012006c28181bf026a3a62060c0c1029e0c8415a82ff067607ac34985b90ca23284661811501e607146c083df108212ec3f9414f829e0adc06082cf056a05f417f833903d60c6c18f8e170f910ce617f81eb1e8a0c6c18f8e170f6d0ade15b82e981820c84258817d1dc50ade0e0814f1ed60bac7c94291862a08aa079c17d01e63a7a0e2c1c5037e3542121c2cd1a3908ae0e281bf03fb0a445cf828e82f31a4434986890ca208ac7dd414f81820c8428184f90bba07040e2814f056a0aec15782ab027e0bac1988f6b0f6e20446d88c991e15053e190814f182621420a7c3211919030619080c10e9a0b1c0bc40c1829e1e940ab81fd0ef20c7c06087890576170c1218dba8183070416780c11d950ace251827386020aec65f8cf683fb053c70d87a4829f07040e281fd0ef239346c9814f06620b3c3d582b30f12128c2288706848712a43cf41fd83fa0ad418f8178844f341477d41fd883a)) (q (ReplayFast.packedGroup 6 0x149a13ac2c704bb304c47641458b3a233208fc0870b86012478a8cd91d3e1c64082811f0682051463086170c8d088632e872118c63c2c06bc5d7017704fc0fd4087810e12fc05d84a5069e0d347118fae810f021c06b885483230c7475440d78176021c7a28f07102902ee043819101761f4406b8855089a386c42d40bb8322021c06b84c704ba1ddc05d882704420d0a12ec191010e035c23288548177064404387ad01ae111c1a7834d10aa113442d8e710fa2131c1a28deb022a1c8438f8c630922123c6d94009865a13440048ce2815702ac05d80168323035c0c8845108ba214a0c8c0d708ba06420c3c12f01de3794052815500e6061a0c8c191097e128c043860f069e0d3473887cb064e0d743418681027e1c3c3908cf70c0a20342eb81fa8323035c23580d708ba1dba06bc0d709460642117cd8909b1035e06b808710b6021c70d87d1098e021c1178854801300240d84221895221520c8c4bf04b9035e06b8191010e1eb424f87a08323064406b8087094612b442641918442064212ec34f069a2f02116c32d0169088611084bd069a0d3c2518bc08443021c6088815044221520d6c33300e206b2110c4a90a7506460c880870eee035c24f876e832306440a18221045a10b409f87bd0662306a113c4a3044e33da116c143027e3c043e54191845a0d2c1a784bd085233fc36e8190848b176c1c4422d8442021c42a4221844212a40438349069e3c1c13a88150d7604742094221893e035a105c11d0441021e10584a9045a082c04383e504ba20d423084830562091212ec20b089a035a116c25d045a1d8413e8d930f7909f612e8327063508b612e8087104a08b43c7820b0956046c1a483e51036112c1a784130d7609d61a7834d09861a0a116c20b010e097441283e51036112c1a4834f04fa08b436386bd04e908b6043825d104a130c10583e51036112c1a7834b045a10a43de813f099a1f1a13ec4b50416097408a811d1c4e2012105c08710a6082c1f288310f960c9c213420b84160e2c13e80870d4604ac09f87a7082e33fc3918d0d1d761e121c5c25d10450e2616085f28637021c41283e5084e206a13ec0870986131c122c7a702561f32105c25d10460f94105824509860d3c1a684b101ae1a0422a872104f90916105818f0d4604fc12283df063509f677e87be848b0d3c1a684c30d92105a105c08710a5035e1a7834b069a130c2ed86f0810f035c04380dd0415021e1228087088e106413e80d7048a021c238876f0232358c406427d848a0e24257834f069a09f43e584c70d06193c661420b848a0e24257820b010e11c42238349069e0d343a1872b1c36046c398841309fe1aea1c4c27d07be210a13ec245010e111c20c42458416091413e83ed0e5909f610580d7010e111c1a4834f069a12d467d871f012e04541f68743094e0edc3598412848b082c12286c10d5a09f41c483ed0e7d0e2606b820b010e111c1f283490696376c39e83890a860fd43a4427d84161e641fb872c848b021c223827d048a1e8213ec20b01ae09f44218ddb0e8509f606b84b50e3e0454043844706920d3c13ac4a90825082e0438471088e082c13e838b108609d43b4438b84fa035c0438471088e0d241a6838b0ede140c35486b1075a1e8467d8097095a0eda1d6c349069a026c25783b68717021c22384a707161b04122438b84fa035c0438471088e0d241a686ad0d6a140c1db8097013633ec3a7427d8416035c0438471088e0f941a4834d105a1d8c41884a704fa09143c986c10ae233ea105c08707ca082c41883f5088e11c43b785030d523284328806901ae0eb43d08cfb012e0e2a1d6c8591062150c3b7806901e212c46c58cc318c2382c65b8e2f101a045404b87f50b72157c14b82a38116155c59b420b810e111c20c820b010e11c422383e50e9e1e4c13ac5030d521af4122c349069e0912105c0d709661c7c08a8c8b0256021c238844706920d3c25484130d821afc356871504160a8c242420b87ca3bc43f640d7810e097441184471c360a8c3de4087810e097406b83eb1051035e2ca808704ba0f9440d854309f61184411408787da09d425a871f025612e404380d709e1021e13a84b50e3e04ac25c850507ca0eb43df84ad0416021c2bc43ad84ea12d4282871f025612e467d8097069e0d3426384ad0ace1a2a06bc275096a0c4c1f28505075a0d241a58df709fa15f45fb8bf517f60f3421b80d68973182408a857b068a2162242c75108da140a13ac3ed0a0a0eb4304831b097209d428283ad06360d241f2850f0c1212e41a7834d0e5a159c04383b50e9e1abc7388683098e121225cc7490f5e0d241a684b88a1f14141f2879304ea143a2bdc4c707d61f4a282c6090af61412043c3490696059423680868af70f7c30483e5105a150c27d83e50af620b227dc349069613ea105c307041515c635a8097076d120e230841884bb15c424183df04b916762be8fac8443171c110425d9086118412e457b88c2210a2bcc7511bee1ee22b8c3e509060f7c416450587be213a27ec61908623f32213c455084d002e18c8d190152067c05c800a8907141424183eb09f914ee1a4834f1b321724388408780d22cd45fb808717f91416282846107ca120c287c3eb1079141624183eb10b1140e1a4834b1ec113fe263868289fb097442c438b8692) (q (ReplayFast.packedGroup 6 0x1a4434b8c9b192e19d42138b1b146e379c1638e310afe032c1978f5104c20da452c442786420c0419e86931942378c213444b9a1a03ea005c4b5001504a64f1858d13d503ee2688128810f021c07d408f810e023a1d0c0870b790006043800086bb021c35c4299810e1b3a14bc087053104a613e83eb0022020413e812909d60a5c151cb1b1cee2a5214bc1c7095a159c73b8bff063a29aa0e3ce7d151504a609482a3038e109c1ae81c7863e0c745084129810204a458d8191158104a6258808109e23c646808e7f063a1a4c34b8ad91dc62ffc16386510cea16e42af81291986025c08a829714b2071c11f42a385460e84213c2c718262c821d0c2a306bb0c0419e86931942378c6c28b1685470c744de80e186320382008c27d07be0a8c4af827d0c120a8c4b7808112fa004478c890880230a8c4be827d12be00444b7812b123e0d7449b830b1cea150c1f2896686bb131c193831312fa25bc2b384ad043e33a41ae8c970c0e15fc150801886bb1bdc3878da919ee24a416b895280230a8c4af827d0c120a8c13e895f12fa0f7c4a2808112de004448484b10ace0d7448f8b790196120a1aec09b08950046095891f01a2131c00883eb12f900462c282e1002225bc10e835c85470a8c1d0842689f70cac188821f1a9a33a21d0c27d07be0e841f5827c8973159c1dd441b9c921bfc32e841b16350e8625c83a11db62c5a1d0c0811e320e82278cac11e322aea273ca411e3228da25cc27d07d609f41ef84b889a30f7c13e44b993d602044f18567076e263c25c89e3010226b427580c719e112e637f89bd0656159c10f8f4b0dee1c3c6f1830713923c1416b8da913350ede5bc80cb076e120e2c282e18ace349c2cd82e105be32a2213c2a313a63b6c57d42a384fa109c24183eb04fa0f7c13e84b909a20f941518081162601a46a98a5f0116155c79642a381020a8c6a9808b0aae294c0338545166d0a8e04080690a86354c15144d184fa0f9413e8d7908f628bc2368a2f148228dc2b38a3b0c3217041ac8c75088631ca25cc08107ca33ec04b8485097201a426880d115822aec2b380fd0c7e3b72268cd571c6112e658986ff156512165208a3708322842241c27d07be09f41f28aed15ea2bec231835908a210c621886190dd111462728bf68897034407c86370c72326c3588d831d41109e686827d07d6109a216c31701c1109e13e812b155602040958b03084e29fc6f8842987be2bd2213c12b096a322c6448af5012e10662568f3e882f12c46c540d781ae05e2209c83f14fd0d2e26d86db194233141a5441186160d3a201c0710de90fd6251830d077b12fc1908634876f34344de427d84fa25ec58f847908ca170478383b18afa301a1d6ce731d9e2a2a1d0cedb16410e2e4d6830b0212279a1c4ccc3196e04542dc881686bb322c49b434f82122bea1a6c0d709b50d2e5648d9915f50d2625181a70687021c18586d90db6325c65083431bcd0d16043830b064e128c26d870d0db21b6c64b8ca10687318c7de85ff0b6214a428585630dcd0c5622f8abe84fb0a14127427599ee272212eccef0db5093e23c8be0849b337411d83a104de08da124c3271c92034410e8d8d0bae093211cc4a31b12069a0ccc4650b8235bc6c040e1896a35640cf803901c1045e2b4867681c30cc407080910dd5034e029803a81470ca41688ff28103034c25f88f30102226408b8883014606620fec31503a6099c0fe411781a612fc4798081022e22620f5c321191e36fa0cacca10671034e0408899032a23cc0698883022f04ac46c83211dae09d443640d38492236408b88f50642093c458819511e6020444c80d30e4236fc3038d171181045e0ca88f30102226408b81999b2621b208bc0870102226412788b11d5e2304190830d09621d140cc88e708220b1c3e08edb0d2607ac7f18239195e16fc2dd85610762045c2c486cd08061a02127c4b106423f0c1a488f48493065447980811132182447a8d0d1182034c7994199832a0f7c479416782ce34020cac199032a23620ccc8ed02120c1c6b188cc832b020444c8fc91dae186a084cccf1b09035e1de819881ab099c1658f9a81a70c346508de304f9028e76d88ec8103097446080d711ea37a43908ca101020d0c46640818e8a020411480d711ea09744608585171637a4390865119421c9c3318e3101aa034c05188830e521a6c68088d9027e1c9433f83271916239c6f182e1049e07946b840a3810e0c342588cc3032a378c08280270145035e043825d1182131c193874501ae23647748e6b06021a443498c9b192e3c2c71886050c0e14a412485870c3e04242d983e111ce12b47758eb10a16139c67b861c828b0b2c1a24081898e0c9c458814511b2396c3488c970c0a396c3498ca11ba2239c1ef88f30aa202020a2c8b104ba2304263830b01ae23d42b48de90cee1c8404b8ca11c5e29844418cfb11e5035e0a283eb11e6128c06b434989760f844734345861e099c6d1822084c7099c166826286873664476411f99363c2c08f8e308637087c75c82a119d1097612e814485633d2c6d7427d87be239a12ec32704d223647748691065e099c75382b504b909ae04b8230846b059c77440d7977e0c9c11a80d71ca109a61658f0483b30c640e98e1d043e0764669812f05b60a5414782f104d209ac28d8eb90a12) (ReplayFast.packedGroup 6 0x41404741b3836623521aec1cb1ba215bc2448d6c85e7256c0e58930854b028445441b3839622a2037c1b305e60d7403740d3843e034a02ecf7f1ac601742be8d3d17d10a862ef8c7c853f133c29f82a7054a1112137c08d174907c61888dc481a707bc06982f680bb01747bf873303e104de3b581ef026d07c626a81f107ce182a0f8cf7f00ba1354674821f06220a7c27d829b054238841ec801881a709bc0f880d2878707bc3b5437f8b82286a02ec4e700b90106020823a829f11ac22e8f6f0522250a049c5131e3901767bf84d700ba13e418884d50c163c1c2d685af1c36024c0a7805b0401017626b8f7f06220174607808a80bb135c7bf831109aa338c635805d1e0e16bc0a782010a7e0ca46078347054a0a9c710414f897e128c27e405d812e133c7bf831109aa155c1fe83a7017a02b41e383c303ae005c1b7837f029e080402e8329181e38841538346829f29240a789f289fb136c36d8ca11be6291414889f089f33afc738808a89af3dfc26b831116ad13c66f98a0689cf0f9c7f044d785a23dfa0b4c16916522cc40b68b3489a313a45de449788be2c3a249ce85180e103c5fb448781863b02242c45d15fd0d7e4c38427144904ce0998d071ccd00f61af85210079112e2438ddc885311744b644279b0211746e0441b944a285478d8986882b28b422f8918882700dc3764407831622ac0c443bb9c722204435811911950ee62608e44876f117455443ad8b861704563439388d621a21c5c49119950da622e846b10d50d862e08414842f047410b435d8926025205cc0a901710d2e3188444867b015c1c942e782122542161c45d14490a8e22e84a10b82159c69b87150e2e1c6435f86b50d6e135c244848707760b9c6eb4223847608fc28982228533121c493429789ee34847e7400f86563fca001c00f000604e2144c2850d9625ea13ac21f050e33a2130c5c70bed08c67f583b884131c245f540b98172005a0e6c565039a08c20dcc321094a195a088c5b70222101a0c8c333043e0c641038129035a01c40608497036504a60a3812709f1049626084a1051101262598bb68003049402480011ba60982024c04907be01240928609025202041048191037108260248d93000106e6560841b1481064618681910dfe13c20c8ca111b8628da094c04907be000402481250252343414b898f13c6064430489ea832312b42b38327098e33d42bf8dd3139209d4183870f1cea325c2a286051336175c0dc412980920f7c0248125010204a40c889bd13c6263c06882988323012400081251bee15f46bc812d19f6025c6fb820903220fac24283e506c20a8c58d8b21162611841ac84e518e90a8e26382a315762c1c2c2854303ed0a8e2b38d9f1b4e150c559429989060fac4f541298256278c30483b713d504960248081053204941ef83210545049614c8001009204a41ef82471a1a0c840928df703220824771429985320f7c02442998252020457a829913a634345138ecf0c9e12ec68d8a7e85332bd4000804905320fac58141258f46263c09289e2853337dc564830705310a8e2588ea90545064625484ad162d04a609483eb009104a61618297009202040948ac113d606441ef8b1a82530b0c14b804900020f7c040832106aa04a455d80b11b26139a161c29700922aac58189d30b0a0c34693842885473b8c2e08b16853339d42a183e515d90a5e02480011bee09862be8be90413170c2e08adc809308240248f0715c63ba43498ca11b322c7a104c2350091081e18c8f0e83cb02ac67e40e199da366206dc0a90922036c06081128093012407081e50002081c71d8d0d097e0e2c186808104123a747398e110c9e325c08485e118c628ea104c30d02122a42103cfc500010796783859d15c5076614b829881c3012458080e103b20f8457a41d983b229fc0e584c11a1a289a0ecc4a31d5e289c260834a81c32c0458181d901c2104a0eccb0101022c0c0008af51a1a3c642b38a2713a613047ea8e3f1fae0c1c36f8a7f1592189c6d481d9149d072e25184db1a0a3742024c04907c2182a070cc8b13a60c3458084bf069d012600080e10091071e7a98f56835f0c2c08440e1800206bc0408fc5018e03845af41af9c7600020a0c30b097e0422070c0e1013a026c4d640e1951602644f1404981022c045558af5094601241488a26809302045808aab009200444e940499be229fc2518f7709ba1b6c36f8ca10c7a33dc5648de51d8a025c05480f90182032c0d740119d9e194436d817880030004040827d002201241ef896e8093012448f877301c20496263831f06aa12b41808bff1dc60cf42b685610d22325c6e38de70a5203ee2d882a281c30124058891e809339dc49b8049128a002c4848f191d5e25f2024ce77126e06440708908800309f41ef82610022020477486930ca20eb4040801104c203ec6868321048e0c0419e86910d261a5c34a8c9b192e328433a864b038e16542c8835d1cee211c51b8e3118c63c2c0658049019a175c09f81411c121bbc52c81e500ce0b0c10482070bca07240e58d851dce0494000435d86420c0419e8691192e2a2c3fb8a03095a379c6318bff1dc6156c29485b10ada0a8e2c586f306b9071e190830101020cf43498ca109d60a8c6f181c684c309f41ef8011089609f407d808107d60c8410f8301067a))))) (q (q (q (ReplayFast.packedGroup 6 0x8ec0058d79066224547a387170c4e36a4051890e866333a410f832b050d08ee68688f8846f0fb41348ce9043e0cac2b383111e322c5442f80970d4633e411b823a84d3087c1958567095a3d2c3878f470bf209a46bc85c112a20cac7f9821f050d0bce6c08978813f131c2b3830d05ea2c547ae870f0e32027c3ab8c9b06823c2c718808f198509a610f832b1e963c943878f4704d223fa172c31d1b410b6616c89c5023a278216cc11902362b5a14ec46b045d0a3e1658da2805b0cc418c821f00590a0e25e8ca684b3019c76c4237853a08da12bc2250675039e13382cd03a60a3c6978da480a70bec1de403b9a923cf409c402d8076347c2b98053005a3af201dc21f06620c6466e80a901a60bdc12b80e70075093e23380b30002114c26a824e848716e46de8da5022a3b9c4ca414b8166000205dc3271b7102ce0a580b30946077c1a6895a81671a94059814b03be02ec57c846b09ba090c53d40bb817634340ef814b144616540598a7b0176091c40e83488167077c0a580bb083a13fc0598795144502ce12c846b083a13fc05d80b30946032c7be42598d4a077c12c805d029602ec46a8a7b139e129470586510db634341418a2284b309643ca80ba84b3077c0a5825903be0fbc05d814b09460a0c36c86db1942346c3528a7b15f233244e742838982212a12cc4f91445094e0d382439a0a29820efc1df1fc1047e66c811f0e1d077e70d814b07de01742ca80bb048e12fc0ef876512360d1449941df84860fbc7e786d90296017405d84d503be0962121c14b07de017405d84a305b212fc7e78595048e090c6b18e0f04a61e5c1a24259901e1112129c98b09de2862121c6db19421b644ff8df31e4e0b2c538414b817634340a541bf85820c0c141414b837e052c12184a1069a245a121c1bf029612fc233805d10be244470788f90626090c49181bf02960174488856b10be12fc70788f9013a12847018a61061611f436b8e75088e1c3c65282e50702325c2bf86051232175c1b6843b07b612446a242439c060f9c20a41bf9fc2052c0df83ef00ba128419384c109b6393c12c82f2837f0fbc0a5805d017613040e584a102f21b6436d8ca119ee3c9c165892e82b715bc502414b9fc205e4233805d0db63284129814b06d212fc11a83428297052c05d82530dba189432586df0c7a1b6c65086d9192e119c02e8f9106d212fc195838b0596099c1a581bf03da090c098815b02c2175c00b8603044a17121a5c2670696163c0338a010592357c6ec438b897e12847018cf713f10d2e0e589ee86770cbc69f425389aa183c0a58467062602ec19586d91936325c02e84d51e16318c7a5813f0bae089424c863107163a0a0efc32b1e96089464b8c630bae326c785813f06260cec74141b390e60284445414b82f2119c02e86db0ca232840d9814b1ac6147a0d9c4c103660c7c25084d68367119c0ef84c10db6328402e8fb7002206ca0efc46700ba02ec235832b0db23d2c64b8c9b03be094c06383e70982358c6a9808b18d614fa126c2c71f3902ce1978319043e02cc1268d1286771244247834b0715052e0a582c706750da66e88fbe867711ac25f84a109b21b6c37286510d36052c190833b0e020bf44c043439c0627ea14bc56b1b51004e10f8012808302cc020403f9ade33da009c3130166004c01f8fdc81770da47cc80bb052e0da41a18abd00ba20fc5334343897e165405d829700ba0da453387ff128211ac26c8e1b068628321b4c4a301760a5c02e836910d210a4273893287b33704530436981760a5c1b483d908d6139e18584bf09b21b6464d8ea11c36111625f810914690f6618584bf072704244724369897e0174273846b09b21b6464d8ea11c3627fa16cc4e7072621fc25f84d90db6194416c88e4852f02ec7bf82971282037450684c106d10a5e222849f017625b422283ef052e0f62222c3251efe03741f780bb0aa228e4222891a8aa30fbc05d855106a625ca2a8cf7f07de02ec1928445064a11ac0d38e511ef61b6c2eb813f194207ec6f98ada89e325b46cc894e86d3128c23584d90db21b6c64d8c97194213c47858c631be604fc2eb81fb15350d7610b8a1e829f0274250835c81773f8405d846700ba12847bf84bf09b61b6436d8ca1039637cc1948a630596099c7538e1b13ed02ee70d8467094202ec0a7836881773dfc233805d0942137436d86df0dba3284356864b01760a445a983e71be2175c48889fd1be627e40fd813f140201a47d283590bce0e3a05dc4dd0db63284233805d09423dfc25f8b530bae380c4458df31ef602ec453453f9c0621d42c988a68a7702747bc452786da1262278cca11c36358c278451f9ba2147a233c3ef1fc1105623384148a3f26044fc84ef1221146e6e8893a892f13544bf8469092d126664b8c9b099e38347858c63093217aa287c50f013602744d0450f914a21da284c3251225141623584671bc10f1e23183c6897312b425c402b8056352a246c12d0919140e2248c9c84171194105422b865208aa0e1c5130385113e22787ce89ff017400044fd843e3572121c32f04850106674821f06560c4402044fb82ca147a27cc3f5131511162c2844489cf017445644d7860218d2222c46b1a450f66250849f1631096636d86e519421a6c12c43c786b2082a0d9c05d03650d3625f834c811f) (ReplayFast.packedGroup 6 0x235a120c235001208dc51180b3008609041af81871cbe37942398a2513f6025c510835908f9090602e8f69112108de1f08712834f1174500417d894a127c4c6414b849e247a073cf710cd50356186834e810f104453f4043810e03547e28042810f021c0048a070982039c54c40d5810e035453140e786020e2a06ac009140e1304185838a817f2eec77d40879ac6128c1a683b70012010c04384c10946136436d8ca102fa04bc0738aa91cbe02fc27f83af154d021e11a8a0880b32eec72e404380b224f412783e100b2010c54f8059127a002413b8a0680870164551893d049e3dfc0048a07098210741298a6309fe376c021405980123dfc043824f00b2376c0a584a508d60c3c25f80d509b1052e1218982810f016414d808711fa12941a8894507c602ca043cddb01663e641a8894480b3021c02c824f02962f444a0405987c20162043c0590876244a02cc059049e052c182891280b309f4187805900ba13fc18a84bd010e23f472e8fcb0db616e43288cc3022a37b2043c08704fa016402e831509fe0c3c0a1832904ce0b2c64984dd0db61b743258da310ee09644ca408784fa016402e8913010e223202cc30f046e1304120846b034e1b6c13382cb1b46016213ec27d00ba13fc05f8315097a128c08a84d90db21b6c64b86bd1dfa06d4507427d846e1304120824388d60ca413382cb1d4e1402120c9491fae24b211bc913142613c44fb417d936a360455440e7941213045548f5f0211002676b80091fc102de4df883f1341021e18a84dd09fe1b74312864b0dbe189c33a863d0db61af4187808704ce0a3a043c9bf1376127c04380e7132901664df83d91341002600480dd001210ac11a8a99127e093c25f893f0c5626d40998aa8801310ac2918009127a093c25f817f008726cc0998a9c80130024059824f128225141d7894280131354004827d097a010c18a817f11fa14fc2ba8e5d02fa1b6a021c4a309aa002413e805905061b6c05b8575008605f616582408087128c14186dd0c96114c18788770bb6010c13382cb048502de25182830db6328432883890aa1016602c80b680130c3c004805d02fa08dc25f8109128505f602e846b0aa205f425f81331c2229a22a8c9a1028226ea29fc86311fa3844496417d82fa22fa291c42b046a148c49f80010bb611ac02185c11551148e02e8a65097e0c2c0848aa88a3f026c04c8a708a3704cc46545099db62b8227cc9a31fae272a273c05d09cd13c623583d889df17044e344e788d2000226bc4a306a105fe26983130d3a05fc76f442b9dae10aa1b0c05d06c1123e25283508903117470844699d761c9c35b8d8e885736b42154445822a1c72215ce1b00020a1421541df8012077a02cc32d0596016470a443b87c2093a215c7711d75002625b871f00120682214cc8b14e50c562148453062910a64a184491289105623585ec87b711a426e43bd85fe1294695438b82122a721b6c49f117d0d2e1a58efa86d312941a6434b86961b621b0c00106a33bec79c86d88697325c39c43498b9e00e401981028687170c2f987030e0a1b14650842a83b70c4c0ed414982923cf2089c2ed02250a260b28288808f0c9c2ed804684b7164412d43379712317408143318596099c7c585551c5614d41a8426188ca098203fc07f197108ce184823283bb072415f854503b90a2622c828883b315940ec42e5859e0b92179c073002d0b961338522837b1004226813c837706ec0de868883ef16140fb42e18986176c6e78d031b090a6e193850884e70c9c38e42698b860c1c2fd423b8986176c6fc8dce846f0c3418588fa836b10041b0415f8fde36c2050c5db126d002e05083eb0015028600580a1036a3abc0af80a1036a25c42568f0712aa087c19582b1124106d64b88947036a3c1c4aa84ad064a33dc3878c971b623aca0dac971095a251c49081b510de3c1c4aa865b1c9106d61f7800a8143057c0da815f12e224e42b78237121602847634237927209c418985c3014624ac0ed857d0aed06d66b1895482c312b4172415f92c225c400583ef10de3c1c4aa815f095a09cc67b8e7712421c6449c8341005a06d4485415f92c2002c1f7886f1e0e255417d8947063a0aec19b8691193639244908c971d763aca079cd9f09021be2075c5850b3102a65a78c6f1699002e005860a813f15f4605400b8c1a002c275809f12e639f4499409f8c1a002c275809f1276146c2b784bb0e1e243464d8c970256248c7858c63027e175c0fd89790afa300204fc00b09d6159c5f2400b87da002c4b9809f12362de405489410b0a0f5c5f340a9813e343448d409f90d225cc37f89410656087c7928f4b120a1c3c6bc80e5013e03ac07484f0813f33a410f83110535002e1f6800b10e212b404f84b519f604ac054892302be25240688e491b1a197433185d719421c9c67b8ebb12ae25f4079816103f5057e09589231af20cac10f8f4b19d21c3c67b828712ad027e438890d1d9e196438d82f28017159c256800b013e057c67d812b012e1be4489415f87da027c00582370b0a057c78c82e111f2032c5bc415f90ba217c18686a31eba130c0af8080846f218c78c88fc813f002c2b384ad07da027c67d80970df208dc38b86271b52028c49242378ace12b42fc85c11285027e04f88fd0dfe217204fcf19013d002e2b38269046e)) (q (ReplayFast.packedGroup 6 0xc94037817f02820d42050c4bf0086002403780ab09460d4c05083e112c502ae021806f00c6002407880b300020c9442b80ee80c702ac021846700de05fc03140ab8086128c233806f069a219a020ce710081028618e81c48087119c05080b7008606140558912830b0284021812d83420112092c1cd09fd036e0bc8503146902ae25184bf0539028605b80db01420f8405540a1864a028206dc4e7008902de05583e101660c14000406381660004084806301b502ae05580b714260c9451f849f024a0d84022412580c60d7449140b7897e02ac25184db0db21b6c64b8ca11b7e0612055cf8f03be04b4092830509fe000402284c10946136c36d865103d602dc2608043064e128c0e28207062612dc386857f0772032c1d384cf04be075c0554207808624fc10b8aa883d701140218e251c1e24b20efc4a3052204b609681df09fe011443188bf042e010a0efc36d017d04b609284c1025a23446df87270d6e077c27f83dd008a231c1ed886483bf1c9c35b8503119507367c08350825b089c27f804509460d4c0968870824b073409280b303be0c1455d41df81662f4400041258166034409286ff1b1a176c58d41cd81660c1404041b5863202e466e406f80de0112059c0b300ba01120d7cf4512b9068611384fe8337336c5f540878946021a096c2391139049e78a888681b7089c43240b590ba3d14435407380e62192042c539055d01be0428127091a01bc00680b8810b081c05a82f10632066c06d819e80df134c0968127091a021403740ab815606820d6cf7314f5069e1768fb8833b08d44a5417d85f607aa0aac2c104c1053e1878330829b12a40da414b89563ada020c31303bd004e0208012828f14144bb41418946002a09ec043154103660b280d880c709c4031410982ca093a07dc14d195a005a06acc5f1819021e6c484da808b021c76b80d51402011407d8e3b135503ee7c78a730fe2089c08f40d5810e035407d8e3b008903ee2608f8f19a213041e589a281af035c6a0406b88b601aa06ac0451c763b5c043814a814b3f5c5704087808a38ec04384671dae3e3c05280d50982383c251879d028d03567c78ed708ce021c05288cb1f02344467b40a5912e05f450d898d1e46384a043c0d507ce04f40228087062603542338ed71f1e15f42e080fb021202940a0800108e6301a0a0c4bd0c45042676b804508ce021c7c785c1093e035418980fb0afa15a4084847308ba0504640811509d60f1438f410980023e0c25e8d2481f7287c15183dd1431021e04384c1029e04247c7848109f1021e2338ed71f1e03ec0aa8f4519aa021a0aaca1f1cd226120a7c467033a03542608ddd0db2325c0a78154833b119c76b8f8f01f5053e29386d881ab3b5c7c780d5027a11743198a1682830a64311413d898206ba07dc88f027a21ca07cc70f1b3101ae03585470719037e5b68c5481af0bbc06f8d7a808b035c7c7804514da29f476b89fb09823342022c19d01ae08dc76b81651f1e128c0a08e4105860dcc26080fb08ba235c56384db0db61b7c33c863d0c4e01141f38484808b02742b58297034e03f407c81cd008a0f520a0c0d7033a3b5c0d6814f028106b611b80d71dae3e3c117419d835a035c76b82c3033a0892117c4a314462b14260822e835b035c76b8f8f094608942be83ad180e08c423981ad098234b20d6c1ad144108c626a80d71f1e0eb42be8613180e0fec23b422581ae08dc76b8f8f14462b1457984c102130c0c08441ad9ba21c5c35a87190d6e15bc0d68e03098228920d3c2311c7d051e2608fd705220d1206bc14701ae0acc7c7830109820424539414781ae3b5c11b89ff0942069c7c7814713f106c60ab8cb8833b13040e540d781ae06720d6c4a106b234a424483b4833b3e3c76b8237033a130417e82b302122b5a0cec4a31432061c51a419385d61b0c34841878b923e120c2ca0f1b32010a0b0c4230001051e17d84bf0642064a094c9c3118e384c5374113889218ca060c19d0226051c20180c082270ccc0d681b1024e04a424a8112827b3c6c32886db08ba112c09e413185b60c5c133868704ae372c098801682ab3bf4040414b884e26020a0c24309822242097c53b193e27fa07dc45d15e501ce0398271198a018a06cc0d9049d01ce7f080d9049e09c40318247025e1654059828500e5028605984d7029501ce2518073097e136436d83271942348c728852901420c2c52585fd0816158c28580fa81b30f847f040a784c6264a04ac22501b20ea4053809481532d3c0548c6f072a2d5200ec54b0a9e0072097c2711a1a018e0318469008503be4ad84a106a1018e6b1806281ab12fc18582b71a5101e603c82f2814b117451f408787b22642039c91102822472031c07301ae018c0048a27046e0294260808701aa274a043c0011cbe021a052c24f12bd01ce0318237001228dc57a84c10602042458b40638482018c0218713014a01cc1f784a105220c042ea81611ecd02961208063046e1c4c2608043060237241f7839280c708dc02182410e26018c25184c1014a01cc077845d13a212ec53e40ef8982136436d8ca11ba226942138a7c814b2bcc1e589ce80e70fbc27f4063894602cc14880631cbe13fa031c12f064613040778243197a061c6f28491088e029468a807302aa032c0c282db053e018a121c8a9035e) (q (ReplayFast.packedGroup 6 0x2ad205ac009150902ce0598ae5016a272c6bb8ae0816702d405989ca816f0c240a940b5801202d44ab8ae709ca2b842be846503fd02d60048ae7016a2b941f68010816b0024573847115c215f42e08c0708c20f9456a40b380122b9c570857d1db636042e08d9512ae1c3c08a8471192e301c63185e508c21024604839715a902b60a4813a808b066c02240ab89fa0f5c7a740a58c1a35e43054091812203fc7a040a18b2a1832043c40d084a2faa039c62915c101c62e1837e80df01bc15085df18ca17a4642406f8b721b4c2ef8c7f0bde319a022cc07008a302202ec009038d01162f28bea808338ec3d4402d801201144674011805a0104008813105c9010601683170022087c19d402d9c763804004802d1c762b2c004802d0022343450e8041032629d2020c0110086182a016ce3b10ae002418380110b86010457b80c1005a28a2020c009095a09a476a401783da3cc2008c01700ba37dc008806f025635e45038041153901be00b805d1bee004454c86291539004602e8df7002e00440958d79022a01bc6bc8115025637dc30483251b621c743928a1b15c219fc068848304a210a456b406f911e232c191871c802300446c9805c802301746fb801700de01c418080110c52286a038c4b51bee28541918db10e4232840388a6d1de22b1a038c319033e1114563406f80ba37dc00b88c50c52232a02ec01700ba3c1c09e405d9dae38ec00b8f0700b901ae00488ee80bb002456580090602233c0088a1c80b3002456f40539fa215a42b38a88802f3b5c00b40459b3223ba00bc857008a0fac00b40459c76002451483070b8600b62fd84a915f9005e305802d002e28246bc8045141d005e016860b002e0f7c183805d00d62ae200bc02d0c162ab40298a6504fe291c16a8aa906721c5c33d85690b8609c400b857d022a30f4374827904d5014e0298aa8805b182c01680591af20454038806f1af204542618dbf002e1c840ca8a0080df35e408a806f00e328fc192871c80df322c6bc8115060e130c1928f5d0e3a28d2016c02d0c160164191806f0dfe0174549815f07be2c62037c30719161bfc02e8b1900d7170c25685fa80bb01146bc405984e20eb47ab4053896a0c640cf8045822a005a016c02d111a227444b84c301c236fa016c60b005a22e46bc88bf00830454139402d8c1600b467d8d79012e0454262804119160c1c00b88f1022e22ba020c307002e23c47ae88e4805b182c46b84a911b612d467b80170e2e045433d86e9033e025c18c88a9043a1b5200bc401089a249a008c4c51b9100267c78467001204241f080588013005c01684bf00120044043806e805b005c25f8011010e146c039401780b20044043802d015623fa004c0410022021c27f800900a601742248950801300b4043804100b2002425184ff002223fc08480bb0aea005c4c24041802201640438041008a0104252834d09fe0104008808712963a5c5634045808a02ac4a581b9125d01160208011010e01cc1fa88c48083021c0168235138100460228fc5008a0164050804107c200440438009158a3f647578a18808302842528041010e0d2c462405d89fe114c0294059810e002425f84a300ba0164056806b014a01c4539405980ba128c25f8087005a136436d8651198601640298045077638445398133125d016602e84bf010e01ac0998059033902b6043845f0892010427f807300df383c497406b86d22b1a02cc05d094a12fc26c80410db6194401680091d2a01641b4841a80bb021c01689c713960284037802d010e002402e80ed130901760168087093e21e402e89a31f4e270425f84db0dbe1ab436d86510db20024293849902520d9c6a9806b132d01be043802d11fe12fc4e3849f09b61b6464d89c903c601bc4c240a1810e00b44e38009005a021c24f80411d2a02fc4c240719ca6136a029c00909fe0c4412e8e5c802f0cbc10f831119f20bdc05e80ad04da01c41e18016805b03640298f8f010e128c016834d129500b60298f8f010e00247f0802d129e0ba4497830b097e0b9a016cfe100120cac0298f8f010e12fc0bc81cb0db224bc10f8f4b005a2452043c4bf010d01be686800880c70b44797405380a6018c19084a306a20102031c0451916002402280630322087c18c8e3b06762852031c009008a064425180411b12036a029c4a3017e0102021c31901ca164419780d319e50106022846709fd0026021800900a612fc7368053008601040318009042e26ea029c04100c6010c0048ed711fa3d144a1404180860104084817f00de018c00484a300a6081a020c04300de018c4a1804308ce0024050804102260002050c49f00c6010c0378009030e24fa031c063014202ae1f081088143018c7e7804300c60424050817f00121b6436d8c970ca213dc712821713d10286031810907c2018c08481650086002405083dd097e3f040be849681431374031810907c21b6464b80430012018c372869b075613dc10b8afe80c702ac0508063064a010c00480f10166123c27f85c31e8a3a7449a40b3920e105431940ab9dae010a050c0a100c6010c00480dd016502860b380630142010c00481af120102860508043001203c409640a180c6028405540b3814202d2055c325097e119c42e83bd10cd02861928467024a0112031c06301e2010c05080410002) (ReplayFast.packedGroup 6 0x358c4e140f9824e276c07c8903089e276207cc10901f2364c4c440f9824e276c1938efd04ee1c8464b89031942276409389db0bb62fac04a871d01f23614685811513860be414941279c36049c094887d1312277c0c889cd0dfe26dc195810907be275c2b3813d06220c6a09ec0c709d607145b3412987d60422093c3ed021104963488ff0823f0f7c004410388ca235a07fc18f0202330a076c9191cce28b200bc32f002d036630780ff01b2059c0768141032a03be675811e81db03640b3814501fd03663d480ed028203fc2588cf70e1e325c06c81bc81db0b2c64840d99d7606e206bc2c100e502be10a8556812b13b43c340799c3216d2009c60b00260cac7f982a704b501662be8044802701e400983ed1ac60b4c16882b5012a016400440958afa0b4416983f907e6356c0d74059833e32dc38c83410e2a18942be818f012a0fec0578199082e0162057c18f1d3e13ec2a28126812b023423f81470bee2ebc27d85490201004e1f680130b2a182a009c07905a2358c1f780d900e6004c6ed81db0b8606840ce84eb0afa307a03cc0d7065e3fcc6b18d4105da0c4415582ad03da095419b80ed012a0fdc03c8349015e169c077810302a601cc2b48be5179615741024103857a2f345ce81c9039903be09e8eed033502be07781251e2a04a203cc0af029201e4081411789660e9c5db40ed87da182c6a083111ac60cbc17682ab04aa07b419b8ff30b4603b41028bca81db045c07784bb01d906be0cf847f028e06bc63e41d78a56079a0d6c09d035a02644e741cd8232029a093c0730232049a0e2c5a1013b026c04e80a6837b34340c940db859a1d02047c30d0b96131c047407f837a2be41948d6101b601fc1f6811280ff01fc00481bd15f2036c03981c513ca35e408a82c1039a2c2c75a86491942366458c41cd87ca036a0e3c2c11d0d071603f8f15001106f603f800906420b1c6098b1880ff183406d807f00e637dc4f28d93028a28e203fc271038a064457c8073056a0afc52e830700fe2c6c05189e5037a2c6203fc32901b6343c5478d93147211c40ab807f1aa6044c1248abc838b064457c82d3038d064619a87a8824f01cc08e89e88227071403985c3024e236c089889d11e212a472587150d7e06444388e0703710646089889d1b2606420e2c1910226227447881c51b2621c20e2c12711b6392c38c8341022622740c88ed3085a221a0dcce1b0101049e6b180730b86049c43882c10226227405c88871c36020422c8dde824f044c44e80b9110e0644351813f1ce2020411d88f08227049c43887a9022638ec443411382263d144784127824e02040a1811301630b040584127822606e446d819102ca09c40938d7919f600e40e584e50389072e2028138838b064426481131cde1c3c67b84ad11d60efc02441138226236c1948d6100e506e618f82c7182623c2089c31f19ae23c2047c567011d02c626185db08b20d0a053c0a7134a0c8405840a78226029c4c081c5135a130c351813f0bb618244d881cb014e26046df81b883971c8c67f8dcf135507160538e1b130106e668689a08163335c4d540a78226029c4d281cd11f602c44d881df10ea1bfc4d082d31aa6264c78281c4814f077c43a80b113621bfc4d08327039a23ec08980a71e520cfc06586910d2e325c79383df0d5a379c6318db105aa26a42bf81b9135a264c4d3854503ad029e0ef8875016226c437f89a105760b1405340b193560c9c0ef88750396269472580b118261c3c3ae89a0814f029c4d141d789320d9c4d584611e9907360eb89ab039a26940e589b1134e078c0f089a883c712a42e0856706b217e438a8d630d7e082c4d141e187be044a0efc3ed0225075e1f281128353131c1938ec90351073618f83571355072e3048112838f070403941c5838a15140e585c3038d072e2a28bf31e3e2fc20e2c0f1057e01cc2a281c5038f268c1868e7507be29c20e2c01107ca15f40e28a730002155c53784711ae507162e185c114e506e62eb85db0002055c784416d97d6176c0004163994638ba0aecb5916ee05b45c3415b8a1e02644dc415988b20912095c569135103a62b3856913fd038e0ad8a3881bb26c42b789e48173386c05c4031806600c47ee40b9865a306c06e8001002205640ae816301ba0004008815902ba0794004812b01c63f7405c8d4b08f205a416581b881c7057406e8001002205640f280090256038c07481b988f20a240cf83b08267188413240b387c2061a047c30d05ea1d2c58a870f004e326c0dd81a9011e06aa002cb2f01e22f5c10081f917963cac0f0800518d501ce0e28ae5026602cc50f81b9139604ac0398acc838b02cc70d8a1e8373002c2848956801704cc0598d93143d0026004800a835f002452a41a180122a5a0cfc0091ea506760048a8c8337002449c419580121d1a0c9c0091185064600488f6830f0024474418580122c320bfc009147905f60048b1082f3002451841678012226a0afc00915dd054e0048a7482830024467413d80122552099c00915cd04c60048968825b00244594129801224aa092c0091499045e0048a42822700244d741098012277207fc009110903be004899c81db002452d40e58012228a070c00910dd036e0048b1c81b300244f640d3801220da060c009161102fe00488e0817b002456940bb8012)))) (q (q (ReplayFast.packedGroup 6 0x4a4611401f83ea03d429b80e9179604a41e985af172e154c289804916d60f4400f40498a6e16bc3358c450bc2311c07680e901c20b54004814712ea0efc2198048825316bc1c8401f803e18bc31686690cda00a40258c5a821b0bec0f441019b6202843908115194235e408d8d84815304fc3514097820202a2038c0b1116d019e0978a2500e228040f8806680e304a444b817f00e237c40964071825e28940bf8137025e2894507832b00ce05fc098898d1af233ec1898039012e324c673807102722dd410d810c826304a47348896825f05fc0988a3f064204ba0a0c0bb0b3d04c61f5817e80cf1ea40338141147d019e0a58a01061627d4094889702622474033817f0a8a39d451a814d07e2022c5a1414d8b2a05fc1f885568297052c5078ce9028228fc4fa85450252225c098891d00ce2f8c0578b2e8297050451f89f50a8a04c448e82c90296263478a8a1b0596053c5f8414b82fe33ec6458097083228d20a0c60902fd04c60bf8131026f182451f413193ea3f14500854502fe09fc2b48a1b1bee058c4c6412f86aa04b61ef8a3482530fb40bf411b861a0c2c053410182022f1464140f985a603e208cc0bb02250446204849281ff044407f40f981f21832088c11101a603bc5fa411197fa03245fb40f987d603e2080c421083e2f1a07fcc431896030462940f985a6183a002c38f000903d61c1800481e70e1400240ef87020012076c461000903a6236800481cb0d6c00240e388ae0012070c455000903661be800481a70dec00240cb86f20012064c377000903061ba8004817f0e1c00240bd8a92001205dc5430009028622680a080db03c4036404b8096075a05ac435022102ce2318004815f0e7c0574087810e2ee2054cc7b18f22f0c220816080d301a400240a18e3a05342e084a905be1afc6d5409f81d2038a036c15b013a299a035c129025d018e16388d480b706340b4800880b3084c2ab40518232046c53940439b1604646b4402d80da001200dc0a90009003e1ac800480171ea46b187a901b2028c0058193001e04b40a0821d0c1603940e4801b0165003e016860b07c2061c7e280e102821c5435f806b078e0f9c002400b8c16036400580430259002e0a085c3060e036471d80e101460394005849d0bfa01ac38a811d0d0a06fa005c0d9014603940a085c31c76038438f8115037e1a1438a802c800b001407c800b03220144576800f14422bac0af85c1196e1c546c986bf02962562028c00b0322003c70d8a20801f002c0c88aeb013e234c00280f90b8236047a28e9d0e1e2b0c53c8c9b1c923314552400b801e0164028800501f2002c73383df160a3b3c6d688de8017003c005811e80b30164028800b000a03fc07c405980b200140a280f880b30144005800501da03e2028c05b00b20144328800501f23b6c516822115a1016e007864f00b21a8c09f8b79099a1b141f684e3079e126c70d83ff000211642ed8ee480b3196438d800b000a366c07c4051801e09c40058005020202342be8d9d1749003e00280f9001604c476d81848017003c02886091b26016c02c800b1f8a27f2005c00501f20514031883b01de002a031c3271e32023a02dc00501f220ac51580ef028a2b3a02cc005097603e2028c00f000a03e40608fc5097602d2007c3df001e386c0bc80d3000a03e40a280ef0179003e1ef817d07be003c0bc8ce500c5003e00280f9028a33ac05e4005800a0f7c30583e1000b0644002800f15e20fac02c400580b20fac04f80b900b20c4c25a800f161628cc471800504523a0c6a28cb1156e0cac70f857f105d001605c800f14662c2c02c8d79150e001455b832b043e33a4256828705622b52002c3131b8a02e40078a33013e238c02c8e490cc218f4068824719f6025c52b8b9101ea351c028806700b625ac6fb8004813f0fb402cc05900c7167405e40598322358c0af401385923c0a007c00f0322057c6b1800f017a06440af80c10ace03243878059017e004c0c8815f192e02e40bc8de901750166007859501e20ff2007c16700b2003c03181951ba23d1c4638d6b14dd018e387800f00b2028405c81670b2a018c4498a171ad6170c275809e80c7325c64d800f00b202840b385951c6237a4065806309d635ac09b88ba801f028405c8167001e28ac0ca8ca10441003e050815300b202e40b3800f1ad6224c46f8d970441003e050815319f6025c05c8d7902ce165427580f30e2e328433d8221145a27f42e0830b18163754146800f141503ce6e885f90b822a0a031c57d1b3a302a02cc0a119f6025c05c831302ce03cc031832b1af212b402c8dd10bf217046ce8275150501660788cfb012e02e418984b50b2a1c3c38b8ca10d6a189c25c8da9074a325c79a89f30aae132c6318efd1c1a08842eb8001085e0162031c16701420c4c05c8cfb012e03cc5158063032b054c2fc85c11609018e26383270e1e1c5c64d862703563c2c6d480cb027e018c52840f381e628ac37f8aae81e703cc2568ab10b8217e438b86271b52371452441678abe059c6b58319032a02e46bc856711ba28ac37f8aaf0656087c0868eb903de06d20cac1910ace2ba20b3c5670ad22a020a9c4a9095a2c1209ec2cd03f9040608a8d79020104be43c809d138904a628f8e34824f04bc0d98894821302744f08099151103e60c889cd01f2) (q (ReplayFast.packedGroup 6 0x12a05ec123009502c608f804a815b045c02540ab8862012a054cd790095029667d804a814711d4025409f8c12012a04bc4e50095024e270804a811f12d4025402b8bb600aa042c3df009501e61f2804a80370e8c00d407188a2012a036c557002a154a02ec0d300ba025c61f406386523254607405d81a6025c07a8b3e80b7012c03280f100ba047c272805a80bb0f94034405b805e0b4c6844027809611c40ab802705aa041c30a807b0f52138c6078e3b1ac6069c09d828b079a10da013c04b08e20f7c028815700b60b3c7568f8d03160fac6f7802706de03fa02dc04b08e201440ab80f9031618540208f5480a30fb402540278aae0b5400a8023010a154a011c557002f00542ac400b802e044c304800a802f0c3400984af0ace378c3878717192e189c00b83e90046386c013888d00a222242a2859680a3386c6b1888f002602ac01d819700cd009e00984af061a159c00b83e91bc61c3c64b80231c361c5c313867b046600ec01381f11111009e2a280ea80471b440404017804e16142bf8013061a378c38a8625095e063c00580231c3622346b183e5111e02ec01f800905a6055c399801700760774444403f858200fa011c0810016358c011800900a21a8c686813f00e1014644785c302b1008e6b180810026159c2ca800b1b260b4c446888f19d2176c2e180c709d6049c01180791719009e0098327011d004e00988c900da017443f805b112a0c7c19a80131192014403182c51142098c09e88bd004e22b202ec0131192002c6fb8009058e014602d8895063e0142009c7a900ba0024160804d02260c1c47281c100260b44450405d91ca0174020887e80bb002c18382d31b0a1c5435f870f192e0ca4138805b112a063c1e4808108e2055c30a818b18c600cc2eb80ac80b7386c040809311920174004800b00b6235405886a28127016c036cd6311a901766c9800a80b7386c000862911c9014660988e4807722bc01d88a90642335a01dc0510102386c445803b014e0514053800b115e386c4458327098e12a402d870f192e18142eb8329114e3c54430847102ae0b4c0a4840680770144040800b115e386c4458327098e12a402d870f192e18142eb87150c4a33ec6bc80391ac638ec02e88a7115e0ca400584c910c2072c01d8155087e0b4423780bd113d01760ab8d4880b733dc6b188a680a3014445488af0016040416f832705c202a44454053802a155a028c629115d01361f5804b9e0e0172024cec1034500ae2618321191e371a002c40f00090096007848a804722d42758c0c803f0c3c16b8c9303a63ea42218d86802b032c09480a30252007c28c8515009604a41948129003e0d1c1f683df09ca04a428a8513002a007c28c82ed06220094011801f0a26145427484ed0bba0352012c0c70012060c04680c702ba01442e9806a8047041c0ab820f055100562a68e3d01960f7c1f68025003e146428985150a9a1834024829500b60294015804d00a6031c06180150622008a029c5170a2a024c0888052809b01ec16080088093153406583df004a153c00f85190a2614540248033025e00ac28c85170a2a2fa413d8133165501262a6860d01960f7c1f684cb004a007c28c85130a2a13a4276812f005601b4087810b10720f3421e80010bba0124026406d814604ea025ce91045500962a6860b004a007c28c85130a9a183466083df07da007c28b854d0a9e150445a812d0146031c025800901d22fba025c07b045a027c0fb8b611aa601b2015c60d19822112012c1310a9a182c272854d0a9e007c28c85170a2a07d4096820f0c160f7c03f8bed0766039401585071796009461e8c21172a0f440258c3a80570f4c0158b7101822dca099cd3901ea2f3a098c54d0a2a38f45f485ef17c104be7d48c930c1904b65f78b3101ea2fb2012cc33186a030461b401f8a32085428b854d0a9e00941e9801f025a184416e847e825b153c28b8519042a00941e984e5003f007c069c0d31891009628c8bcb041a085428b85130a2a153c28381f50196139401240cb8a9a182a012c01f18b2309c62a8b41188200940658c491732012c1e88c56807f03a42e1803e8257064453d41298a9a1832091c4e501fd00b6164802d02e9041e23881b081df042c71940dd81ba029c2b5812a80a3014405340ed8c862eb2064cb3701922cd2013cf97043a1a4c18686511942187c6618c61196e36040138107024616ec09940d981c202ec62940d39682032c620409781b2025a058c13f016103260778b32812f0304599404f809e2e145c180c116fd013e0278b7d01922e02027c0d301de2dea024c27b012d00be0088000805302f459b4023840608f200fcbcb003e1e6c0fa8215041a012401480d901ea31440178c25187e14542978ce10b5e19ac27983c1189a05442868022805303b459d8b3f169607442f08b3d1692145c67085af0cd62c94279802907822d12014c531009e00a46aa8666809303845e581c300922cec59f8b45009e14c40608b3d19c22c941b58028809314d406c80f5187e16bc0b7402f989e1784628401f8f3614dc5e581f5042a083400f8b3b00922cf4017851107a62c9c2d785530a2614545a28b4900960f445a3404b836e14ac025855b0cde19cc1d08c1c80930e4467083d30b4a16ac5928b27168e2d140148cb30095007e10680f5003e) (ReplayFast.packedGroup 6 0x5c13180218042021a009c7a9014a02a401c81150046016c0b283291ac63fcc01282b50b8601bc0bb80770c92072c65080ad1956004a010c06d0f3600a2004c02b00f202140c7802100160024034806300a601742638013013a02ec5338d53006500860c7802100ea006c0314021864e0bfc0928ff100a2326c64b81bb0d261a5c009812b1c623c2c6f38c630ca218f4313805d015601cc03881050b02160c2ec804f028200840ec402b80f2021401580e9006900ae042802b006b006c00440338f3601b459b402b832200cc015803303223b6c03f8af2805701a400980350116014c32a863d008e015c662802a806b02bc02140338066002c0048069165d00ce0058311031e01b40598033006a01140ea80a101790116005818f0166011411f40358a4a00d2019c0590065018e004806901d2025c5b280b3166901461908092809b159c16c4005809a018a000c0050001010e0268042806701340194035809a00d2017c051005d001e026800680930144024404b809a012a02dc05b000102ce0288486803f013400f40af809a035a02cc04d00b102ae05b800080d301a400040a380a2353a035c05100d50286028833c813f013406e409d9cae000204dc1350001026602680e6812b092400040939d520002045cecf000102260268844810301445e4407f9e32000203dce49000101ce066800080e3033c000406d80a2022a02ec0990001015e068800080a7026c000404f81fa0002023c0f7000100fe02684ea807b01440624037809a27a2015c04d155900960268072803b01344ea4017809a26fa00ac04d1321004e026807e8023025c5fe400f808a025c602400380a201340458003003e39e2000c07900a2004404080850002002c0048013095a003c0278014801f013402881130022020405d8037010a0004005800901c6004c0078047002e358c04a83bb011a03b200bc0850002002c00480b91ac6005a008c097009a01440008085001600240098113002212b405d803f002b358c465401180a201340428045083a000400580090026044c059800f17ca22d405d801118e2014c03680570f36039c00a84f509e614e463681f5003a14b40444011800202140558643007a0252000c04d00a200ac46b8011010a000400480130226040c2b385c10bf21c5438b86bf0d6a01e4012401180a200ac0428013094e235a000c04d00a200ac042801302260004008887b00ba3c8417a405d9dae01ea000c051000100960268051010a004c25681130ace009201dc00f01d201c2015c04d00a2044c04280131fde1c6c34d830100560934004401d80a2024c00e821100ba0d9401d402b80a20c040158001804e000200bc051010211642ed888f0b86005c603409580a2002c1dd8051001634f42be808d1761014e029809e81270134057408f80360e72043c04d133d014e026805281070ae4086407d89520b0408e8cf7198e05da03dc32700a20c84448407580a206b4047801280df0b040e3845902860b7c04940639e2a018c18382710afa278405189e90582159c30087170c4e36a44cc82d103e213ac63440638b920474138857d001609ba030c27700ed0016163833f0d2e1a54356864b0c4a119403480bb02ee00142fb40178412300a003c051000e0004043806100a2005c0454061806e03fa021c07f008601ca02fc11d024223e2027c5c319ee35d40ac4037803611ea016c0e9005900d66b3823e80670c44111402f9e22353a011c07901d1006e3d4800b812e009c028802f009a000400d8c0f0622021427588b518aa0214005401b810a006c0138051005e3f14063401b8046009c00d805101f20004017804d006e01ec03e80350066155c022823f0312013c04e80d900fd013e01380f9009e0ca460782ed00bd00de013805101f2000401b804502f601840708b6480c3009c02880f9000200bc08d8109014234ec17040378036020c01b806101f201346b1857d039e1914715806280c3009c02880f9000200bc7e28109023602841708115027e01d201bc027003603e404a84e901060ca40a4806301f638dc0f94023803600dc01380f907320d8c04a839b006e0e641b1852100dd006e00d82d31ac638ec0c680ef0315006e0118027003601e403082d3031610e403140238046009c05a4023809a01e401140b580a205b2013c079004d028e2e184ee812705cc1718280808712bc021408f854a21ea01dc23f01be00ea001c003030101de02880008093023c054831300060122005c44d0016220203ac0a30311015e29b806c809714cc0364045812e01340608075001214740748071008a300c0798b34808b01dc02683cd0126012c22180570a7a011203bc51d01fd01d628e80ff00ea147405f4075809a02d403b807509a20dc2003c0071a6102fe05f80d3019102fe04b80bf019102d630680b51f8a13aa05ac009016a155c04b80d5166e300c0b580d31aca2e8a06ac009016a155c04b8051023201a435380c8816b01442ab809701ca035404580f909be02d403740e5812e104c2ab80ff01260f3402540d5811603e42098557012e06246f7805701fd02fe05f80f300e1034e60180f517f10306268806c813f027c2ac4089986230bc2f18c2c80ef01dc041802680ef022403b80268113030404440cb8a6e030e026806c818301f4013408980a201e4044404b9072))) (q (ReplayFast.packedGroup 4 0x1647b882951db62612004c00101d2000c0338007000a059403687a9001226142e082d7002e02645f940098002000c03380e900ca0c347f640078002000c76d8014800b00040b2802f0006019c03687a904e20b0402f85c70afa0b445d5400380061ea405c87a9010a0012001c08500061ea41968c9300061ea437180b9012207c43d480b9007e02240358b668007059403c806c800301e400080410162002c0008041034a03a4034801701960214001841d00120e6c04780068013025c59a4003801603a400b80c30a7202143cd81f500d20004004852d00061ea2004c0cb0021000e02080a9014a2cb40018bd88003004c03080790026002c00481a501d2000400b879b0096030c042853900d203a40b2800f013e007c0028019009a02344d9824b01022ca2000c0e9002e021406586430002274424c867c8003000401d89ce802f02ec04b8c028027006c058400b8012004c0588041004e01dc005801700ae3b32005c00b004e01dc020801d1dfa215c39480250d36098c7528086802700240b28013004601e403480211aa6005c194806901d2015c6c685d7005204fc0fd803700fa0092014c07b0cbe192c03480e9035200b40b882b50582021c08a802501b6029c08d809480470074163831f02ca01e40748069006e020c01284c70136) (q (ReplayFast.packedGroup 1 0x405480a50062012464980a305ae003402a80030432074c042803c8007016404c8fa880030004074800300ce001c0028165005e002415a80170186) (ReplayFast.packedGroup 0 0xd80b1012e01e403480e9166a01e40b2806d0f52))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19985 : (runProg 6 (evenMask 217) (s19985,get4 s19985 0) p19985).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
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
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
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
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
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
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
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
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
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
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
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
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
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
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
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
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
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
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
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
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4097 := (m.poolC true [11, 42] [16] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4161 := (m.poolC true [13, 41] [16] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4341 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4385 := (m.poolC true [22, 37] [16] 0 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4569 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [12] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  intro h16 h24 h60 h62 h63 h64 h80 h88 h91 h103 h104 h106 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u27 := (R u91 Z1360 91)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u40 := (R u104 Z2030 104)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u13 := (R (R (R (R Z6301 u16 16) u24 24) u80 80) u88 88)
  have u77 := (R (R (R (R Z6302 u16 16) u24 24) u80 80) u88 88)
  have u125 := (R (R (R (R Z6304 u16 16) u24 24) u80 80) u88 88)
  have u128 := (R (R (R (R (R Z7433 u16 16) u24 24) u64 64) u80 80) u88 88)
  have good : Claims4 f s19985 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),Z4386,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z999,(R Z5215 u106 106),Z999,Z999⟩,⟨(R u45 Z2084 45),(R (R Z7459 u16 16) u80 80),(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R u62 (R Z3183 u61 61) 62)⟩,⟨⟨Z186,(R Z4761 u106 106),Z186,Z186⟩,⟨Z1330,Z5464,Z1330,Z1330⟩,⟨(R u45 Z2297 45),Z7824,(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3560⟩,⟨⟨(R u104 Z392 104),Z4910,(R u104 Z392 104),(R u104 Z392 104)⟩,⟨(R u62 (R u29 Z1504 29) 62),Z5738,(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,(R u113 Z2518 113),Z3854⟩,⟨⟨Z606,Z5058,Z606,Z606⟩,⟨Z1832,Z7002,Z1832,Z1832⟩,(R u63 Z2789 63),Z4130⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4526 u106 106),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u93 Z1076 93),Z5258,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z2198,(R (R Z7567 u24 24) u88 88),Z2198,Z2198⟩,Z3326⟩,⟨⟨Z267,Z4790,Z267,Z267⟩,⟨(R u91 Z1391 91),Z5516,(R u91 Z1391 91),(R u91 Z1391 91)⟩,(R u45 Z2331 45),Z3633⟩,⟨⟨Z478,Z4932,Z478,Z478⟩,⟨(R u63 (R u29 Z1557 29) 63),(R Z5839 u106 106),(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,(R u113 Z2556 113),Z3882⟩,⟨⟨(R (R Z721 u77 77) u80 80),Z5088,(R (R Z721 u77 77) u80 80),(R (R Z721 u77 77) u80 80)⟩,⟨Z1864,(R (R Z7195 u16 16) u80 80),Z1864,Z1864⟩,Z2867,(R Z4163 u106 106)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4594 u106 106),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1145 u88 88),Z5299,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2239,(R (R Z7645 u24 24) u88 88),Z2239,Z2239⟩,Z3417⟩,⟨⟨Z294,Z4820,Z294,Z294⟩,⟨(R u60 Z1429 60),Z5573,(R u60 Z1429 60),(R u60 Z1429 60)⟩,(R u45 Z2386 45),Z3712⟩,⟨⟨Z513,Z4970,Z513,Z513⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R Z6822 u24 24) u88 88),(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,Z2628,Z4016⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5116,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u104 Z1962 104),Z7318,(R u104 Z1962 104),(R u104 Z1962 104)⟩,(R u62 (R u60 Z2958 60) 62),Z4216⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4736,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1200,Z5408,Z1200,Z1200⟩,⟨(R u60 Z2256 60),Z7715,(R u60 Z2256 60),(R u60 Z2256 60)⟩,Z3464⟩,⟨⟨Z340,Z4863,Z340,Z340⟩,⟨(R u29 Z1470 29),(R Z5634 u106 106),(R u29 Z1470 29),(R u29 Z1470 29)⟩,(R u128 (R u104 Z2469 104) 128),Z3762⟩,⟨⟨(R u91 Z558 91),Z5007,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R Z1760 u106 106),(R (R Z6935 u16 16) u80 80),(R Z1760 u106 106),(R Z1760 u106 106)⟩,(R u62 Z2742 62),Z4079⟩,⟨⟨Z933,(R Z5158 u106 106),Z933,Z933⟩,⟨(R u104 (R u103 Z2059 103) 104),(R (R (R (R Z7427 u16 16) u24 24) u80 80) u88 88),(R u104 (R u103 Z2059 103) 104),(R u104 (R u103 Z2059 103) 104)⟩,(R u60 Z3055 60),(R Z4286 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4434,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1014 u24 24),Z5224,(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨Z2150,(R (R Z7476 u16 16) u80 80),Z2150,Z2150⟩,(R u128 Z3310 128)⟩,⟨⟨Z190,Z4768,Z190,Z190⟩,⟨Z1344,(R Z5474 u106 106),Z1344,Z1344⟩,(R u45 Z2303 45),Z3589⟩,⟨⟨(R u1 Z420 1),Z4915,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u29 Z1508 29),Z5756,(R u29 Z1508 29),(R u29 Z1508 29)⟩,(R u49 Z2526 49),Z3861⟩,⟨⟨(R Z614 u80 80),Z5063,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R Z1839 u40 40),Z7019,(R Z1839 u40 40),(R Z1839 u40 40)⟩,(R u63 Z2805 63),Z4138⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4539,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1095,Z5263,Z1095,Z1095⟩,⟨Z2211,(R (R Z7572 u24 24) u88 88),Z2211,Z2211⟩,Z3337⟩,⟨⟨Z281,Z4802,Z281,Z281⟩,⟨(R u91 Z1407 91),(R Z5535 u106 106),(R u91 Z1407 91),(R u91 Z1407 91)⟩,(R u62 (R u45 Z2335 45) 62),Z3653⟩,⟨⟨Z488,Z4946,Z488,Z488⟩,⟨(R u93 (R u91 Z1580 91) 93),(R (R Z6749 u16 16) u80 80),(R u93 (R u91 Z1580 91) 93),(R u93 (R u91 Z1580 91) 93)⟩,(R u49 Z2586 49),Z3886⟩,⟨⟨(R (R Z747 u13 13) u16 16),Z5093,(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨(R u109 Z1906 109),Z7243,(R u109 Z1906 109),(R u109 Z1906 109)⟩,(R u128 Z2877 128),Z4168⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4598,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1164,Z5330,Z1164,Z1164⟩,⟨Z2243,(R (R Z7653 u24 24) u88 88),Z2243,Z2243⟩,Z3433⟩,⟨⟨Z299,Z4829,Z299,Z299⟩,⟨(R u60 Z1433 60),Z5602,(R u60 Z1433 60),(R u60 Z1433 60)⟩,(R u109 Z2409 109),Z3719⟩,⟨⟨(R u91 Z541 91),Z4975,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z6826 u24 24) u88 88),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u60 Z2648 60),Z4035⟩,⟨⟨Z894,Z5121,Z894,Z894⟩,⟨(R u104 Z1966 104),(R (R Z7398 u16 16) u80 80),(R u104 Z1966 104),(R u104 Z1966 104)⟩,(R u62 Z2965 62),(R Z4226 u106 106)⟩⟩,⟨⟨⟨Z159,Z4742,Z159,Z159⟩,⟨(R u93 Z1286 93),(R Z5424 u106 106),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2260,Z7724,Z2260,Z2260⟩,Z3489⟩,⟨⟨(R u103 Z344 103),Z4871,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),Z5708,(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,(R u113 Z2506 113),Z3769⟩,⟨⟨Z579,Z5016,Z579,Z579⟩,⟨Z1789,(R (R Z6943 u16 16) u80 80),Z1789,Z1789⟩,(R u62 Z2749 62),Z4087⟩,⟨⟨(R Z960 u27 27),(R Z5174 u106 106),(R Z960 u27 27),(R Z960 u27 27)⟩,⟨(R u104 (R u103 Z2063 103) 104),(R (R (R (R Z7431 u16 16) u24 24) u80 80) u88 88),(R u104 (R u103 Z2063 103) 104),(R u104 (R u103 Z2063 103) 104)⟩,(R u60 Z3062 60),Z4318⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4446,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1030,Z5229,Z1030,Z1030⟩,⟨Z2157,(R (R Z7501 u24 24) u88 88),Z2157,Z2157⟩,(R u128 (R (R Z3315 u124 124) u127 127) 128)⟩,⟨⟨(R u65 Z221 65),Z4773,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1355,(R Z5488 u106 106),Z1355,Z1355⟩,(R u109 Z2314 109),Z3614⟩,⟨⟨(R u65 Z447 65),Z4922,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u93 Z1528 93),Z5774,(R u93 Z1528 93),(R u93 Z1528 93)⟩,(R u49 Z2532 49),Z3874⟩,⟨⟨(R (R Z692 u13 13) u16 16),Z5069,(R (R Z692 u13 13) u16 16),(R (R Z692 u13 13) u16 16)⟩,⟨Z1847,(R (R (R (R Z7070 u16 16) u24 24) u80 80) u88 88),Z1847,Z1847⟩,(R u103 Z2823 103),Z4150⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4563 u106 106),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1118 u24 24),Z5272,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z2220,Z7616,Z2220,Z2220⟩,Z3357⟩,⟨⟨Z286,Z4807,Z286,Z286⟩,⟨(R u91 Z1411 91),(R Z5544 u106 106),(R u91 Z1411 91),(R u91 Z1411 91)⟩,(R u62 (R u45 Z2339 45) 62),Z3672⟩,⟨⟨Z502,Z4955,Z502,Z502⟩,⟨(R u93 (R u91 Z1591 91) 93),(R (R Z6782 u16 16) u80 80),(R u93 (R u91 Z1591 91) 93),(R u93 (R u91 Z1591 91) 93)⟩,(R u49 Z2591 49),Z3983⟩,⟨⟨(R (R Z773 u77 77) u80 80),Z5098,(R (R Z773 u77 77) u80 80),(R (R Z773 u77 77) u80 80)⟩,⟨Z1934,Z7280,Z1934,Z1934⟩,(R u49 Z2895 49),Z4190⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4650 u106 106),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1172 u24 24),Z5373,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R u60 Z2248 60),(R (R Z7658 u24 24) u88 88),(R u60 Z2248 60),(R u60 Z2248 60)⟩,Z3452⟩,⟨⟨Z308,Z4834,Z308,Z308⟩,⟨(R u91 Z1444 91),(R Z5610 u106 106),(R u91 Z1444 91),(R u91 Z1444 91)⟩,(R u109 Z2421 109),Z3737⟩,⟨⟨Z545,(R Z4984 u106 106),Z545,Z545⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6842,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,Z2673,Z4055⟩,⟨⟨Z907,(R Z5141 u106 106),Z907,Z907⟩,⟨(R u104 (R u103 Z2009 103) 104),(R (R Z7402 u16 16) u80 80),(R u104 (R u103 Z2009 103) 104),(R u104 (R u103 Z2009 103) 104)⟩,(R (R Z2996 u106 106) u124 124),Z4235⟩⟩,⟨⟨⟨Z165,Z4747,Z165,Z165⟩,⟨Z1307,Z5434,Z1307,Z1307⟩,⟨Z2275,Z7748,Z2275,Z2275⟩,Z3505⟩,⟨⟨Z353,(R Z4885 u106 106),Z353,Z353⟩,⟨(R u93 Z1489 93),Z5713,(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R u113 Z2510 113),Z3820⟩,⟨⟨(R Z587 u16 16),Z5024,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1815,Z6983,Z1815,Z1815⟩,Z2764,(R Z4096 u106 106)⟩,⟨⟨(R u91 Z980 91),Z5195,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u104 Z2067 104),(R (R Z7438 u16 16) u80 80),(R u104 Z2067 104),(R u104 Z2067 104)⟩,(R u60 Z3072 60),(R Z4341 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4454,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1037 u88 88),Z5238,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z2161,Z7532,Z2161,Z2161⟩,Z3320⟩,⟨⟨Z261,Z4778,Z261,Z261⟩,⟨Z1359,Z5510,Z1359,Z1359⟩,(R u109 Z2322 109),Z3618⟩,⟨⟨Z471,Z4927,Z471,Z471⟩,⟨(R u93 Z1534 93),(R Z5798 u106 106),(R u93 Z1534 93),(R u93 Z1534 93)⟩,(R u113 Z2552 113),Z3878⟩,⟨⟨Z714,(R Z5081 u106 106),Z714,Z714⟩,⟨(R u104 Z1857 104),(R (R Z7111 u24 24) u88 88),(R u104 Z1857 104),(R u104 Z1857 104)⟩,(R (R Z2862 u24 24) u64 64),Z4155⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4572,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1139,Z5281,Z1139,Z1139⟩,⟨Z2235,(R (R Z7637 u24 24) u88 88),Z2235,Z2235⟩,Z3393⟩,⟨⟨Z290,Z4815,Z290,Z290⟩,⟨Z1425,(R Z5552 u106 106),Z1425,Z1425⟩,(R (R Z2381 u106 106) u126 126),Z3703⟩,⟨⟨(R Z509 u106 106),Z4961,(R Z509 u106 106),(R Z509 u106 106)⟩,⟨(R (R Z1628 u24 24) u64 64),(R (R Z6790 u16 16) u80 80),(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,(R u113 Z2605 113),Z4000⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5106,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1947 u40 40),(R (R Z7300 u16 16) u80 80),(R Z1947 u40 40),(R Z1947 u40 40)⟩,Z2946,Z4203⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4659 u106 106),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1196 u88 88),Z5384,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u60 Z2252 60),(R (R Z7670 u24 24) u88 88),(R u60 Z2252 60),(R u60 Z2252 60)⟩,Z3458⟩,⟨⟨Z329,Z4853,Z329,Z329⟩,⟨Z1451,Z5619,Z1451,Z1451⟩,(R (R Z2458 u16 16) u64 64),Z3758⟩,⟨⟨(R u91 Z550 91),Z5002,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1723,Z6912,Z1723,Z1723⟩,(R Z2680 u124 124),Z4066⟩,⟨⟨Z926,(R Z5150 u106 106),Z926,Z926⟩,⟨(R u103 Z2022 103),(R (R Z7416 u16 16) u80 80),(R u103 Z2022 103),(R u103 Z2022 103)⟩,(R u63 (R u60 Z3000 60) 63),Z4262⟩⟩,⟨⟨⟨Z178,Z4755,Z178,Z178⟩,⟨Z1321,Z5454,Z1321,Z1321⟩,⟨(R (R Z2291 u106 106) u124 124),Z7779,(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩,Z3528⟩,⟨⟨(R (R (R Z377 u16 16) u24 24) u40 40),Z4904,(R (R (R Z377 u16 16) u24 24) u40 40),(R (R (R Z377 u16 16) u24 24) u40 40)⟩,⟨Z1500,Z5721,Z1500,Z1500⟩,(R u113 Z2514 113),Z3827⟩,⟨⟨Z593,(R Z5038 u106 106),Z593,Z593⟩,⟨Z1822,Z6989,Z1822,Z1822⟩,(R Z2782 u126 126),Z4122⟩,⟨⟨Z992,Z5209,Z992,Z992⟩,⟨(R u104 Z2072 104),(R (R Z7447 u16 16) u80 80),(R u104 Z2072 104),(R u104 Z2072 104)⟩,(R (R u62 (R Z3179 u61 61) 62) u64 64),Z4346⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4426,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1003,Z5216,Z1003,Z1003⟩,⟨Z2107,(R (R Z7468 u16 16) u80 80),Z2107,Z2107⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩,⟨⟨Z187,Z4762,Z187,Z187⟩,⟨Z1333,(R Z5466 u106 106),Z1333,Z1333⟩,⟨(R u45 Z2298 45),Z7830,(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3561⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z4911,(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨(R u29 Z1505 29),Z5739,(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R u113 Z2519 113),Z3858⟩,⟨⟨Z611,Z5059,Z611,Z611⟩,⟨Z1833,Z7003,Z1833,Z1833⟩,(R u63 Z2792 63),Z4134⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4527 u106 106),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u93 Z1077 93),Z5259,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z2199,(R (R Z7568 u24 24) u88 88),Z2199,Z2199⟩,Z3331⟩,⟨⟨Z270,Z4794,Z270,Z270⟩,⟨(R u91 Z1393 91),Z5517,(R u91 Z1393 91),(R u91 Z1393 91)⟩,(R u62 (R u45 Z2332 45) 62),Z3642⟩,⟨⟨Z483,Z4933,Z483,Z483⟩,⟨(R u29 Z1567 29),(R (R Z6716 u16 16) u80 80),(R u29 Z1567 29),(R u29 Z1567 29)⟩,(R u113 Z2557 113),Z3883⟩,⟨⟨(R Z722 u77 77),Z5089,(R Z722 u77 77),(R Z722 u77 77)⟩,⟨Z1868,(R (R Z7196 u16 16) u80 80),Z1868,Z1868⟩,(R u128 Z2871 128),Z4165⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4595 u106 106),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1146,Z5322,Z1146,Z1146⟩,⟨Z2240,(R (R Z7646 u24 24) u88 88),Z2240,Z2240⟩,Z3418⟩,⟨⟨Z295,Z4821,Z295,Z295⟩,⟨Z1430,Z5598,Z1430,Z1430⟩,(R u63 (R u45 Z2394 45) 63),Z3715⟩,⟨⟨Z519,(R Z4972 u106 106),Z519,Z519⟩,⟨(R u128 Z1639 128),(R (R Z6823 u24 24) u88 88),(R u128 Z1639 128),(R u128 Z1639 128)⟩,(R u60 Z2645 60),(R Z4023 u106 106)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5117,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u104 Z1963 104),Z7367,(R u104 Z1963 104),(R u104 Z1963 104)⟩,(R u62 (R u60 Z2959 60) 62),Z4218⟩⟩,⟨⟨⟨Z139,Z4737,Z139,Z139⟩,⟨Z1254,Z5418,Z1254,Z1254⟩,⟨Z2257,Z7716,Z2257,Z2257⟩,Z3465⟩,⟨⟨(R u103 Z341 103),Z4864,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨(R u29 Z1473 29),Z5638,(R u29 Z1473 29),(R u29 Z1473 29)⟩,(R u128 (R u104 Z2475 104) 128),Z3763⟩,⟨⟨Z560,Z5008,Z560,Z560⟩,⟨Z1761,(R (R Z6937 u16 16) u80 80),Z1761,Z1761⟩,(R u62 Z2743 62),Z4083⟩,⟨⟨Z934,Z5159,Z934,Z934⟩,⟨(R u104 (R u103 Z2060 103) 104),(R (R (R (R Z7428 u16 16) u24 24) u80 80) u88 88),(R u104 (R u103 Z2060 103) 104),(R u104 (R u103 Z2060 103) 104)⟩,(R u60 Z3056 60),Z4294⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4442 u106 106),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1015 u24 24),Z5225,(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨Z2151,(R (R Z7480 u16 16) u80 80),Z2151,Z2151⟩,(R u128 (R (R (R Z3311 u124 124) u126 126) u127 127) 128)⟩,⟨⟨Z192,Z4769,Z192,Z192⟩,⟨Z1345,Z5475,Z1345,Z1345⟩,(R u45 Z2306 45),Z3591⟩,⟨⟨(R u65 Z434 65),Z4916,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u62 (R u29 Z1509 29) 62),Z5757,(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,(R u49 Z2527 49),Z3866⟩,⟨⟨(R Z616 u80 80),Z5064,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R Z1840 u40 40),Z7024,(R Z1840 u40 40),(R Z1840 u40 40)⟩,(R Z2810 u39 39),Z4140⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4553,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1101,Z5268,Z1101,Z1101⟩,⟨Z2212,(R (R Z7575 u24 24) u88 88),Z2212,Z2212⟩,Z3339⟩,⟨⟨Z282,Z4803,Z282,Z282⟩,⟨(R u91 Z1408 91),Z5536,(R u91 Z1408 91),(R u91 Z1408 91)⟩,(R u45 Z2336 45),Z3654⟩,⟨⟨Z491,Z4947,Z491,Z491⟩,⟨(R u93 Z1581 93),(R (R Z6779 u16 16) u80 80),(R u93 Z1581 93),(R u93 Z1581 93)⟩,(R u49 Z2588 49),Z3975⟩,⟨⟨(R (R Z748 u13 13) u16 16),(R Z5095 u106 106),(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨(R u109 (R u103 Z1912 103) 109),Z7245,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,(R u104 Z2878 104),Z4170⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4600,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1167,(R Z5345 u106 106),Z1167,Z1167⟩,⟨Z2244,(R (R Z7654 u24 24) u88 88),Z2244,Z2244⟩,Z3434⟩,⟨⟨Z300,(R Z4831 u106 106),Z300,Z300⟩,⟨(R u91 Z1440 91),Z5603,(R u91 Z1440 91),(R u91 Z1440 91)⟩,(R u109 (R u103 Z2410 103) 109),Z3722⟩,⟨⟨Z542,Z4980,Z542,Z542⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z6827 u24 24) u88 88),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,Z2664,Z4036⟩,⟨⟨Z895,Z5123,Z895,Z895⟩,⟨Z1975,(R (R (R (R Z7399 u16 16) u24 24) u80 80) u88 88),Z1975,Z1975⟩,(R (R (R Z2993 u106 106) u124 124) u126 126),(R Z4227 u106 106)⟩⟩,⟨⟨⟨Z160,(R Z4744 u106 106),Z160,Z160⟩,⟨(R u93 Z1287 93),Z5425,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u60 Z2261 60),Z7730,(R u60 Z2261 60),(R u60 Z2261 60)⟩,Z3493⟩,⟨⟨(R u103 Z345 103),Z4872,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R u93 Z1484 93),(R Z5710 u106 106),(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R u113 Z2507 113),Z3771⟩,⟨⟨Z580,Z5017,Z580,Z580⟩,⟨(R Z1791 u39 39),(R (R Z6972 u24 24) u88 88),(R Z1791 u39 39),(R Z1791 u39 39)⟩,Z2750,Z4088⟩,⟨⟨(R Z962 u27 27),Z5179,(R Z962 u27 27),(R Z962 u27 27)⟩,⟨(R u104 (R u103 Z2064 103) 104),(R (R (R (R Z7432 u16 16) u24 24) u80 80) u88 88),(R u104 (R u103 Z2064 103) 104),(R u104 (R u103 Z2064 103) 104)⟩,(R u60 Z3066 60),Z4326⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4450,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1031,Z5231,Z1031,Z1031⟩,⟨Z2158,(R (R Z7505 u24 24) u88 88),Z2158,Z2158⟩,(R u128 (R (R Z3316 u124 124) u126 126) 128)⟩,⟨⟨(R u65 Z232 65),Z4774,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1356,(R Z5490 u106 106),Z1356,Z1356⟩,(R u109 Z2315 109),Z3615⟩,⟨⟨(R Z455 u77 77),Z4923,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨(R u93 Z1529 93),Z5775,(R u93 Z1529 93),(R u93 Z1529 93)⟩,(R u113 Z2549 113),Z3875⟩,⟨⟨(R (R Z694 u13 13) u16 16),Z5073,(R (R Z694 u13 13) u16 16),(R (R Z694 u13 13) u16 16)⟩,⟨(R u104 Z1851 104),(R (R Z7071 u16 16) u80 80),(R u104 Z1851 104),(R u104 Z1851 104)⟩,(R Z2835 u127 127),Z4151⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4564 u106 106),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1119 u24 24),Z5273,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z2229,(R (R Z7633 u24 24) u88 88),Z2229,Z2229⟩,Z3372⟩,⟨⟨Z287,Z4808,Z287,Z287⟩,⟨(R u91 Z1412 91),Z5545,(R u91 Z1412 91),(R u91 Z1412 91)⟩,(R u109 Z2357 109),Z3674⟩,⟨⟨Z506,Z4957,Z506,Z506⟩,⟨(R u93 Z1593 93),(R (R Z6783 u16 16) u80 80),(R u93 Z1593 93),(R u93 Z1593 93)⟩,(R u113 Z2602 113),Z3984⟩,⟨⟨(R (R Z774 u77 77) u80 80),Z5102,(R (R Z774 u77 77) u80 80),(R (R Z774 u77 77) u80 80)⟩,⟨Z1943,Z7284,Z1943,Z1943⟩,(R u49 Z2908 49),Z4194⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4651 u106 106),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1186,Z5376,Z1186,Z1186⟩,⟨Z2249,(R (R Z7667 u24 24) u88 88),Z2249,Z2249⟩,Z3454⟩,⟨⟨Z314,Z4849,Z314,Z314⟩,⟨(R u91 Z1445 91),Z5612,(R u91 Z1445 91),(R u91 Z1445 91)⟩,(R u109 (R u103 Z2423 103) 109),Z3738⟩,⟨⟨(R u91 Z546 91),Z4985,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6849,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R Z2675 u124 124),Z4058⟩,⟨⟨Z920,Z5142,Z920,Z920⟩,⟨(R u104 (R u103 Z2010 103) 104),(R (R Z7404 u16 16) u80 80),(R u104 (R u103 Z2010 103) 104),(R u104 (R u103 Z2010 103) 104)⟩,(R (R Z2997 u106 106) u126 126),Z4239⟩⟩,⟨⟨⟨Z172,Z4751,Z172,Z172⟩,⟨Z1309,(R Z5436 u106 106),Z1309,Z1309⟩,⟨Z2277,Z7749,Z2277,Z2277⟩,Z3506⟩,⟨⟨Z354,Z4889,Z354,Z354⟩,⟨(R u93 Z1490 93),(R Z5718 u106 106),(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u113 Z2511 113),Z3821⟩,⟨⟨(R Z588 u16 16),Z5025,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1818,Z6985,Z1818,Z1818⟩,Z2773,Z4097⟩,⟨⟨Z985,Z5198,Z985,Z985⟩,⟨(R u104 Z2069 104),(R (R Z7441 u16 16) u80 80),(R u104 Z2069 104),(R u104 Z2069 104)⟩,(R (R u60 Z3075 60) u64 64),(R Z4342 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4515,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1042,(R Z5240 u106 106),Z1042,Z1042⟩,⟨Z2162,Z7537,Z2162,Z2162⟩,Z3321⟩,⟨⟨Z262,Z4779,Z262,Z262⟩,⟨(R u91 Z1388 91),Z5512,(R u91 Z1388 91),(R u91 Z1388 91)⟩,(R (R u109 (R Z2328 u77 77) 109) u125 125),Z3619⟩,⟨⟨Z472,Z4928,Z472,Z472⟩,⟨Z1553,Z5803,Z1553,Z1553⟩,(R u113 Z2553 113),Z3879⟩,⟨⟨(R (R Z718 u77 77) u80 80),Z5082,(R (R Z718 u77 77) u80 80),(R (R Z718 u77 77) u80 80)⟩,⟨Z1860,(R (R (R (R Z7190 u16 16) u24 24) u80 80) u88 88),Z1860,Z1860⟩,(R (R (R Z2864 u24 24) u40 40) u64 64),Z4156⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4573,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1142 u88 88),(R Z5292 u106 106),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2236,(R (R Z7639 u24 24) u88 88),Z2236,Z2236⟩,Z3394⟩,⟨⟨Z291,Z4816,Z291,Z291⟩,⟨(R u60 Z1426 60),Z5553,(R u60 Z1426 60),(R u60 Z1426 60)⟩,Z2382,Z3707⟩,⟨⟨(R Z510 u106 106),Z4962,(R Z510 u106 106),(R Z510 u106 106)⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R Z6806 u24 24) u88 88),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,(R u113 Z2614 113),Z4006⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z5108 u106 106),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R Z1948 u40 40),(R (R Z7305 u16 16) u80 80),(R Z1948 u40 40),(R Z1948 u40 40)⟩,(R u62 (R u60 Z2947 60) 62),Z4210⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4675,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1197 u88 88),Z5385,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2253,(R (R Z7678 u24 24) u88 88),Z2253,Z2253⟩,Z3460⟩,⟨⟨Z334,Z4855,Z334,Z334⟩,⟨Z1453,Z5621,Z1453,Z1453⟩,(R (R (R Z2459 u16 16) u40 40) u64 64),Z3759⟩,⟨⟨(R u91 Z554 91),Z5003,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1725,(R (R Z6932 u16 16) u80 80),Z1725,Z1725⟩,(R u49 Z2682 49),Z4070⟩,⟨⟨Z930,Z5151,Z930,Z930⟩,⟨(R u103 Z2029 103),(R (R (R (R Z7423 u16 16) u24 24) u80 80) u88 88),(R u103 Z2029 103),(R u103 Z2029 103)⟩,(R u63 (R u60 Z3005 60) 63),Z4264⟩⟩,⟨⟨⟨Z181,Z4757,Z181,Z181⟩,⟨Z1322,Z5455,Z1322,Z1322⟩,⟨(R (R Z2292 u106 106) u124 124),Z7794,(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,Z3531⟩,⟨⟨(R (R (R Z378 u16 16) u24 24) u40 40),Z4906,(R (R (R Z378 u16 16) u24 24) u40 40),(R (R (R Z378 u16 16) u24 24) u40 40)⟩,⟨(R u29 Z1501 29),(R Z5732 u106 106),(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R u113 Z2515 113),Z3829⟩,⟨⟨Z599,Z5042,Z599,Z599⟩,⟨Z1826,Z6992,Z1826,Z1826⟩,(R Z2784 u126 126),Z4123⟩,⟨⟨Z993,Z5211,Z993,Z993⟩,⟨(R u104 Z2075 104),(R (R Z7450 u16 16) u80 80),(R u104 Z2075 104),(R u104 Z2075 104)⟩,(R (R u62 (R Z3180 u61 61) 62) u64 64),Z4350⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z4427,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1004,Z5218,Z1004,Z1004⟩,⟨(R u109 Z2122 109),(R (R Z7469 u16 16) u80 80),(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩,⟨⟨Z188,Z4763,Z188,Z188⟩,⟨Z1335,Z5468,Z1335,Z1335⟩,⟨(R u45 Z2299 45),Z7840,(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3566⟩,⟨⟨(R u1 Z408 1),Z4912,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u29 Z1506 29),(R Z5754 u106 106),(R u29 Z1506 29),(R u29 Z1506 29)⟩,(R u113 Z2521 113),Z3859⟩,⟨⟨(R Z612 u80 80),Z5060,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1834,Z7016,Z1834,Z1834⟩,(R u63 Z2796 63),Z4135⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4531,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u93 Z1082 93),(R Z5261 u106 106),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z2209,(R (R Z7569 u24 24) u88 88),Z2209,Z2209⟩,Z3333⟩,⟨⟨Z275,Z4799,Z275,Z275⟩,⟨(R u91 Z1394 91),Z5532,(R u91 Z1394 91),(R u91 Z1394 91)⟩,(R u45 Z2333 45),Z3644⟩,⟨⟨Z484,Z4938,Z484,Z484⟩,⟨(R u63 (R u29 Z1568 29) 63),(R (R Z6719 u24 24) u88 88),(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,(R u113 Z2558 113),Z3884⟩,⟨⟨Z724,Z5091,Z724,Z724⟩,⟨Z1871,(R (R Z7199 u16 16) u80 80),Z1871,Z1871⟩,(R u104 Z2872 104),Z4166⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4596 u106 106),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1147 u88 88),Z5327,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2241,(R (R Z7649 u24 24) u88 88),Z2241,Z2241⟩,Z3422⟩,⟨⟨Z296,Z4827,Z296,Z296⟩,⟨(R u60 Z1431 60),Z5599,(R u60 Z1431 60),(R u60 Z1431 60)⟩,(R u45 Z2395 45),Z3716⟩,⟨⟨(R Z536 u27 27),Z4973,(R Z536 u27 27),(R Z536 u27 27)⟩,⟨(R u128 Z1645 128),(R (R Z6824 u24 24) u88 88),(R u128 Z1645 128),(R u128 Z1645 128)⟩,(R u60 Z2646 60),Z4025⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5118,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u104 Z1964 104),Z7380,(R u104 Z1964 104),(R u104 Z1964 104)⟩,(R u60 Z2961 60),Z4219⟩⟩,⟨⟨⟨Z141,Z4738,Z141,Z141⟩,⟨(R Z1278 u27 27),Z5420,(R Z1278 u27 27),(R Z1278 u27 27)⟩,⟨(R u60 Z2258 60),Z7720,(R u60 Z2258 60),(R u60 Z2258 60)⟩,Z3467⟩,⟨⟨(R u103 Z342 103),(R Z4869 u106 106),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R u29 Z1474 29),Z5639,(R u29 Z1474 29),(R u29 Z1474 29)⟩,(R u128 (R u104 Z2478 104) 128),Z3764⟩,⟨⟨Z565,(R Z5014 u106 106),Z565,Z565⟩,⟨(R Z1762 u106 106),(R (R Z6939 u16 16) u80 80),(R Z1762 u106 106),(R Z1762 u106 106)⟩,Z2747,Z4085⟩,⟨⟨Z936,Z5161,Z936,Z936⟩,⟨(R u104 (R u103 Z2061 103) 104),(R (R (R (R Z7429 u16 16) u24 24) u80 80) u88 88),(R u104 (R u103 Z2061 103) 104),(R u104 (R u103 Z2061 103) 104)⟩,(R u60 Z3060 60),Z4298⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4443 u106 106),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1024,Z5226,Z1024,Z1024⟩,⟨Z2152,(R (R Z7481 u16 16) u80 80),Z2152,Z2152⟩,(R u128 (R (R (R Z3312 u124 124) u126 126) u127 127) 128)⟩,⟨⟨Z193,Z4770,Z193,Z193⟩,⟨Z1349,Z5476,Z1349,Z1349⟩,(R (R u45 (R Z2312 u13 13) 45) u61 61),Z3595⟩,⟨⟨(R u65 Z440 65),Z4917,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u62 (R u29 Z1510 29) 62),(R Z5769 u106 106),(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,(R u49 Z2529 49),Z3868⟩,⟨⟨(R Z617 u80 80),(R Z5066 u106 106),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R Z1843 u40 40),Z7028,(R Z1843 u40 40),(R Z1843 u40 40)⟩,Z2817,Z4146⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4555,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1114,(R Z5270 u106 106),Z1114,Z1114⟩,⟨Z2215,Z7581,Z2215,Z2215⟩,Z3351⟩,⟨⟨Z283,Z4804,Z283,Z283⟩,⟨(R u91 Z1409 91),Z5538,(R u91 Z1409 91),(R u91 Z1409 91)⟩,(R u62 (R u45 Z2337 45) 62),Z3656⟩,⟨⟨Z496,Z4952,Z496,Z496⟩,⟨(R u93 Z1582 93),(R (R Z6780 u16 16) u80 80),(R u93 Z1582 93),(R u93 Z1582 93)⟩,(R u49 Z2589 49),Z3979⟩,⟨⟨(R (R Z771 u77 77) u80 80),Z5096,(R (R Z771 u77 77) u80 80),(R (R Z771 u77 77) u80 80)⟩,⟨Z1924,Z7250,Z1924,Z1924⟩,(R u128 (R u104 Z2880 104) 128),Z4171⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4603,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z1169 u24 24),Z5347,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R u60 Z2245 60),(R (R Z7655 u24 24) u88 88),(R u60 Z2245 60),(R u60 Z2245 60)⟩,Z3437⟩,⟨⟨Z302,Z4832,Z302,Z302⟩,⟨(R u91 Z1441 91),Z5604,(R u91 Z1441 91),(R u91 Z1441 91)⟩,(R u109 Z2412 109),Z3733⟩,⟨⟨Z543,Z4981,Z543,Z543⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6839,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,Z2667,Z4050⟩,⟨⟨Z901,Z5138,Z901,Z901⟩,⟨(R u104 (R u103 Z2004 103) 104),(R (R Z7400 u16 16) u80 80),(R u104 (R u103 Z2004 103) 104),(R u104 (R u103 Z2004 103) 104)⟩,(R (R Z2994 u124 124) u126 126),Z4231⟩⟩,⟨⟨⟨Z161,Z4745,Z161,Z161⟩,⟨(R u93 (R u91 Z1292 91) 93),Z5432,(R u93 (R u91 Z1292 91) 93),(R u93 (R u91 Z1292 91) 93)⟩,⟨(R u60 Z2262 60),Z7734,(R u60 Z2262 60),(R u60 Z2262 60)⟩,Z3498⟩,⟨⟨(R u103 Z346 103),(R Z4883 u106 106),(R u103 Z346 103),(R u103 Z346 103)⟩,⟨(R u93 Z1485 93),Z5711,(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u113 Z2508 113),Z3773⟩,⟨⟨Z581,(R Z5022 u106 106),Z581,Z581⟩,⟨(R u103 Z1796 103),(R (R Z6975 u24 24) u88 88),(R u103 Z1796 103),(R u103 Z1796 103)⟩,(R u62 Z2751 62),(R Z4094 u106 106)⟩,⟨⟨(R u91 Z967 91),Z5183,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u104 (R u103 Z2065 103) 104),(R (R Z7434 u16 16) u80 80),(R u104 (R u103 Z2065 103) 104),(R u104 (R u103 Z2065 103) 104)⟩,(R u60 Z3067 60),Z4331⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4451,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1035,Z5236,Z1035,Z1035⟩,⟨Z2159,(R (R Z7506 u24 24) u88 88),Z2159,Z2159⟩,Z3317⟩,⟨⟨(R Z244 u77 77),Z4775,(R Z244 u77 77),(R Z244 u77 77)⟩,⟨Z1357,Z5495,Z1357,Z1357⟩,(R u109 Z2318 109),Z3616⟩,⟨⟨Z459,Z4924,Z459,Z459⟩,⟨(R u93 Z1531 93),Z5779,(R u93 Z1531 93),(R u93 Z1531 93)⟩,(R u113 Z2550 113),Z3876⟩,⟨⟨(R (R Z695 u13 13) u16 16),Z5074,(R (R Z695 u13 13) u16 16),(R (R Z695 u13 13) u16 16)⟩,⟨Z1854,(R (R Z7107 u24 24) u88 88),Z1854,Z1854⟩,Z2840,Z4152⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4567,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1121 u24 24),(R Z5278 u106 106),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z2231,(R (R Z7634 u24 24) u88 88),Z2231,Z2231⟩,Z3385⟩,⟨⟨Z288,Z4809,Z288,Z288⟩,⟨Z1413,Z5546,Z1413,Z1413⟩,(R u109 Z2359 109),Z3675⟩,⟨⟨(R Z507 u106 106),(R Z4959 u106 106),(R Z507 u106 106),(R Z507 u106 106)⟩,⟨Z1606,(R (R Z6786 u16 16) u80 80),Z1606,Z1606⟩,(R u113 Z2603 113),Z3986⟩,⟨⟨(R Z776 u77 77),Z5104,(R Z776 u77 77),(R Z776 u77 77)⟩,⟨(R Z1945 u40 40),(R (R (R (R Z7295 u16 16) u24 24) u80 80) u88 88),(R Z1945 u40 40),(R Z1945 u40 40)⟩,(R u113 Z2921 113),Z4198⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4655 u106 106),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1193,Z5377,Z1193,Z1193⟩,⟨(R u60 Z2250 60),(R (R Z7668 u24 24) u88 88),(R u60 Z2250 60),(R u60 Z2250 60)⟩,Z3455⟩,⟨⟨Z317,Z4850,Z317,Z317⟩,⟨(R u91 Z1447 91),Z5613,(R u91 Z1447 91),(R u91 Z1447 91)⟩,Z2435,Z3741⟩,⟨⟨Z547,Z4986,Z547,Z547⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6850,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R Z2676 u124 124),Z4062⟩,⟨⟨Z921,Z5144,Z921,Z921⟩,⟨(R u104 (R u103 Z2012 103) 104),(R (R Z7408 u16 16) u80 80),(R u104 (R u103 Z2012 103) 104),(R u104 (R u103 Z2012 103) 104)⟩,(R (R (R Z2998 u106 106) u124 124) u126 126),Z4254⟩⟩,⟨⟨⟨Z175,Z4753,Z175,Z175⟩,⟨Z1315,Z5438,Z1315,Z1315⟩,⟨Z2286,Z7751,Z2286,Z2286⟩,Z3512⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z4890,(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨(R u93 Z1493 93),Z5719,(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u113 Z2512 113),Z3823⟩,⟨⟨(R Z590 u16 16),(R Z5036 u106 106),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1820,Z6986,Z1820,Z1820⟩,Z2776,Z4102⟩,⟨⟨Z989,(R Z5201 u106 106),Z989,Z989⟩,⟨(R u104 Z2070 104),(R (R Z7444 u16 16) u80 80),(R u104 Z2070 104),(R u104 Z2070 104)⟩,(R (R u60 Z3077 60) u64 64),(R Z4343 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z4517,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u29 Z1044 29),Z5242,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z2189,Z7550,Z2189,Z2189⟩,Z3323⟩,⟨⟨Z263,Z4780,Z263,Z263⟩,⟨(R u91 Z1389 91),(R Z5514 u106 106),(R u91 Z1389 91),(R u91 Z1389 91)⟩,Z2329,Z3620⟩,⟨⟨Z475,(R Z4930 u106 106),Z475,Z475⟩,⟨(R u29 Z1555 29),Z5807,(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R u113 Z2554 113),Z3880⟩,⟨⟨(R (R Z719 u77 77) u80 80),Z5083,(R (R Z719 u77 77) u80 80),(R (R Z719 u77 77) u80 80)⟩,⟨(R u104 Z1861 104),(R (R Z7191 u16 16) u80 80),(R u104 Z1861 104),(R u104 Z1861 104)⟩,(R (R (R Z2865 u24 24) u40 40) u64 64),(R Z4161 u106 106)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4575,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1143 u88 88),(R Z5293 u106 106),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2237,(R (R Z7640 u24 24) u88 88),Z2237,Z2237⟩,Z3395⟩,⟨⟨Z292,Z4817,Z292,Z292⟩,⟨Z1427,Z5555,Z1427,Z1427⟩,(R u45 Z2383 45),Z3708⟩,⟨⟨(R Z511 u106 106),Z4966,(R Z511 u106 106),(R Z511 u106 106)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R Z6819 u24 24) u88 88),(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,(R u113 Z2615 113),Z4011⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5109,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R Z1950 u40 40),Z7311,(R Z1950 u40 40),(R Z1950 u40 40)⟩,(R u60 Z2950 60),Z4211⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4733,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1198 u88 88),Z5386,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u60 Z2254 60),Z7712,(R u60 Z2254 60),(R u60 Z2254 60)⟩,Z3462⟩,⟨⟨(R u103 Z335 103),Z4859,(R u103 Z335 103),(R u103 Z335 103)⟩,⟨Z1456,(R Z5632 u106 106),Z1456,Z1456⟩,(R (R (R Z2460 u16 16) u40 40) u64 64),Z3760⟩,⟨⟨(R u91 Z555 91),(R Z5005 u106 106),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1736,(R (R Z6933 u16 16) u80 80),Z1736,Z1736⟩,(R u113 Z2708 113),Z4072⟩,⟨⟨Z931,Z5152,Z931,Z931⟩,⟨(R u104 (R u103 Z2057 103) 104),(R (R (R (R Z7424 u16 16) u24 24) u80 80) u88 88),(R u104 (R u103 Z2057 103) 104),(R u104 (R u103 Z2057 103) 104)⟩,(R (R Z3046 u124 124) u127 127),Z4270⟩⟩,⟨⟨⟨Z182,Z4758,Z182,Z182⟩,⟨Z1327,(R Z5457 u106 106),Z1327,Z1327⟩,⟨(R Z2293 u124 124),Z7820,(R Z2293 u124 124),(R Z2293 u124 124)⟩,Z3536⟩,⟨⟨(R (R (R Z379 u16 16) u24 24) u40 40),Z4907,(R (R (R Z379 u16 16) u24 24) u40 40),(R (R (R Z379 u16 16) u24 24) u40 40)⟩,⟨(R u29 Z1502 29),(R Z5733 u106 106),(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R u113 Z2516 113),Z3830⟩,⟨⟨Z600,Z5043,Z600,Z600⟩,⟨Z1827,Z6994,Z1827,Z1827⟩,(R Z2786 u126 126),Z4124⟩,⟨⟨Z997,Z5212,Z997,Z997⟩,⟨(R u104 Z2082 104),(R (R Z7454 u16 16) u80 80),(R u104 Z2082 104),(R u104 Z2082 104)⟩,(R (R u62 (R Z3181 u61 61) 62) u64 64),Z4370⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4430,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1010 u24 24),Z5222,(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨(R Z2133 u106 106),(R (R Z7471 u16 16) u80 80),(R Z2133 u106 106),(R Z2133 u106 106)⟩,(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩,⟨⟨Z189,Z4764,Z189,Z189⟩,⟨Z1336,Z5469,Z1336,Z1336⟩,(R u45 Z2302 45),Z3569⟩,⟨⟨(R u1 Z414 1),(R Z4914 u106 106),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u62 (R u29 Z1507 29) 62),Z5755,(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,Z2522,Z3860⟩,⟨⟨(R Z613 u80 80),Z5062,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1838,Z7017,Z1838,Z1838⟩,(R u63 Z2802 63),Z4136⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4535,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u93 Z1083 93),Z5262,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z2210,(R (R Z7571 u24 24) u88 88),Z2210,Z2210⟩,Z3335⟩,⟨⟨Z277,Z4800,Z277,Z277⟩,⟨(R u91 Z1395 91),Z5533,(R u91 Z1395 91),(R u91 Z1395 91)⟩,(R u45 Z2334 45),Z3649⟩,⟨⟨Z486,Z4939,Z486,Z486⟩,⟨(R u63 (R u29 Z1569 29) 63),(R (R Z6736 u24 24) u88 88),(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,(R u49 Z2579 49),Z3885⟩,⟨⟨(R (R Z745 u13 13) u16 16),Z5092,(R (R Z745 u13 13) u16 16),(R (R Z745 u13 13) u16 16)⟩,⟨(R u109 (R u103 Z1899 103) 109),Z7210,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,(R u128 (R u104 Z2874 104) 128),Z4167⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4597,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1148,Z5329,Z1148,Z1148⟩,⟨Z2242,(R (R Z7650 u24 24) u88 88),Z2242,Z2242⟩,Z3424⟩,⟨⟨Z297,Z4828,Z297,Z297⟩,⟨(R u60 Z1432 60),(R Z5601 u106 106),(R u60 Z1432 60),(R u60 Z1432 60)⟩,(R u63 (R u45 Z2398 45) 63),Z3718⟩,⟨⟨Z539,Z4974,Z539,Z539⟩,⟨(R (R Z1653 u80 80) u88 88),(R (R Z6825 u24 24) u88 88),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,Z2647,Z4029⟩,⟨⟨Z883,(R Z5120 u106 106),Z883,Z883⟩,⟨(R u104 Z1965 104),Z7395,(R u104 Z1965 104),(R u104 Z1965 104)⟩,(R u60 Z2962 60),Z4220⟩⟩,⟨⟨⟨Z158,Z4740,Z158,Z158⟩,⟨(R u93 (R u91 Z1281 91) 93),Z5422,(R u93 (R u91 Z1281 91) 93),(R u93 (R u91 Z1281 91) 93)⟩,⟨(R u60 Z2259 60),Z7721,(R u60 Z2259 60),(R u60 Z2259 60)⟩,Z3488⟩,⟨⟨Z343,Z4870,Z343,Z343⟩,⟨(R u29 Z1477 29),Z5643,(R u29 Z1477 29),(R u29 Z1477 29)⟩,(R u49 Z2505 49),Z3767⟩,⟨⟨Z569,Z5015,Z569,Z569⟩,⟨Z1765,(R (R Z6941 u16 16) u80 80),Z1765,Z1765⟩,(R u62 Z2748 62),Z4086⟩,⟨⟨Z959,(R Z5172 u106 106),Z959,Z959⟩,⟨(R u104 (R u103 Z2062 103) 104),(R (R (R (R Z7430 u16 16) u24 24) u80 80) u88 88),(R u104 (R u103 Z2062 103) 104),(R u104 (R u103 Z2062 103) 104)⟩,(R u60 Z3061 60),Z4314⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4444 u106 106),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1025,(R Z5228 u106 106),Z1025,Z1025⟩,⟨Z2156,(R (R Z7489 u24 24) u88 88),Z2156,Z2156⟩,(R u128 (R (R (R Z3313 u124 124) u126 126) u127 127) 128)⟩,⟨⟨(R u1 Z195 1),Z4771,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1354,Z5477,Z1354,Z1354⟩,(R u109 Z2313 109),Z3613⟩,⟨⟨(R u65 Z441 65),Z4921,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u93 Z1527 93),(R Z5770 u106 106),(R u93 Z1527 93),(R u93 Z1527 93)⟩,(R u49 Z2531 49),Z3873⟩,⟨⟨Z671,Z5067,Z671,Z671⟩,⟨(R Z1844 u40 40),(R (R Z7068 u16 16) u80 80),(R Z1844 u40 40),(R Z1844 u40 40)⟩,Z2820,Z4147⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4556,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1117 u24 24),Z5271,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z2217,Z7615,Z2217,Z2217⟩,Z3352⟩,⟨⟨Z284,(R Z4806 u106 106),Z284,Z284⟩,⟨(R u91 Z1410 91),Z5542,(R u91 Z1410 91),(R u91 Z1410 91)⟩,(R u45 Z2338 45),Z3671⟩,⟨⟨Z497,Z4953,Z497,Z497⟩,⟨(R u93 (R u91 Z1590 91) 93),(R (R (R (R Z6781 u16 16) u24 24) u80 80) u88 88),(R u93 (R u91 Z1590 91) 93),(R u93 (R u91 Z1590 91) 93)⟩,(R u49 Z2590 49),Z3980⟩,⟨⟨(R (R Z772 u77 77) u80 80),Z5097,(R (R Z772 u77 77) u80 80),(R (R Z772 u77 77) u80 80)⟩,⟨Z1930,Z7275,Z1930,Z1930⟩,(R u128 (R u104 Z2883 104) 128),Z4175⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4607,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1170 u24 24),Z5367,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z2246,(R (R Z7657 u24 24) u88 88),Z2246,Z2246⟩,Z3451⟩,⟨⟨Z305,Z4833,Z305,Z305⟩,⟨(R u91 Z1442 91),Z5608,(R u91 Z1442 91),(R u91 Z1442 91)⟩,(R u109 (R u103 Z2419 103) 109),Z3735⟩,⟨⟨(R u91 Z544 91),Z4982,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6841,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,Z2670,Z4051⟩,⟨⟨Z906,Z5139,Z906,Z906⟩,⟨(R u104 (R u103 Z2007 103) 104),(R (R Z7401 u16 16) u80 80),(R u104 (R u103 Z2007 103) 104),(R u104 (R u103 Z2007 103) 104)⟩,(R (R (R Z2995 u106 106) u124 124) u126 126),Z4232⟩⟩,⟨⟨⟨Z162,Z4746,Z162,Z162⟩,⟨(R u93 (R u91 Z1293 91) 93),Z5433,(R u93 (R u91 Z1293 91) 93),(R u93 (R u91 Z1293 91) 93)⟩,⟨Z2273,Z7735,Z2273,Z2273⟩,Z3500⟩,⟨⟨Z347,(R Z4884 u106 106),Z347,Z347⟩,⟨(R u93 Z1486 93),Z5712,(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R u113 Z2509 113),Z3774⟩,⟨⟨Z585,Z5023,Z585,Z585⟩,⟨(R u103 Z1809 103),(R (R Z6979 u24 24) u88 88),(R u103 Z1809 103),(R u103 Z1809 103)⟩,(R u62 Z2754 62),(R Z4095 u106 106)⟩,⟨⟨(R u91 Z979 91),Z5193,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u104 (R u103 Z2066 103) 104),(R (R Z7437 u16 16) u80 80),(R u104 (R u103 Z2066 103) 104),(R u104 (R u103 Z2066 103) 104)⟩,(R u60 Z3068 60),Z4332⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4452,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1036 u88 88),Z5237,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z2160,(R (R Z7509 u24 24) u88 88),Z2160,Z2160⟩,Z3319⟩,⟨⟨Z247,(R Z4777 u106 106),Z247,Z247⟩,⟨Z1358,Z5499,Z1358,Z1358⟩,(R u109 Z2319 109),Z3617⟩,⟨⟨Z460,Z4926,Z460,Z460⟩,⟨(R u93 Z1532 93),(R Z5796 u106 106),(R u93 Z1532 93),(R u93 Z1532 93)⟩,(R u113 Z2551 113),Z3877⟩,⟨⟨(R Z696 u13 13),Z5075,(R Z696 u13 13),(R Z696 u13 13)⟩,⟨(R u104 Z1856 104),(R (R Z7108 u24 24) u88 88),(R u104 Z1856 104),(R u104 Z1856 104)⟩,(R (R Z2861 u40 40) u64 64),Z4153⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4569,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1128,Z5279,Z1128,Z1128⟩,⟨Z2232,(R (R Z7636 u24 24) u88 88),Z2232,Z2232⟩,Z3392⟩,⟨⟨Z289,Z4813,Z289,Z289⟩,⟨Z1424,Z5547,Z1424,Z1424⟩,(R u109 Z2364 109),Z3677⟩,⟨⟨(R Z508 u106 106),Z4960,(R Z508 u106 106),(R Z508 u106 106)⟩,⟨(R (R Z1627 u16 16) u24 24),(R (R Z6787 u16 16) u80 80),(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,(R u113 Z2604 113),Z3998⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5105,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1946 u40 40),(R (R Z7298 u16 16) u80 80),(R Z1946 u40 40),(R Z1946 u40 40)⟩,(R u113 Z2933 113),Z4202⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4656 u106 106),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1195 u88 88),Z5378,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2251,(R (R Z7669 u24 24) u88 88),Z2251,Z2251⟩,Z3456⟩,⟨⟨(R Z323 u39 39),(R Z4852 u106 106),(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1450,(R Z5618 u106 106),Z1450,Z1450⟩,(R (R Z2456 u40 40) u64 64),Z3756⟩,⟨⟨(R u91 Z548 91),Z4987,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6863,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R Z2679 u124 124),Z4065⟩,⟨⟨Z923,Z5148,Z923,Z923⟩,⟨(R u104 (R u103 Z2013 103) 104),(R (R (R (R Z7411 u16 16) u24 24) u80 80) u88 88),(R u104 (R u103 Z2013 103) 104),(R u104 (R u103 Z2013 103) 104)⟩,Z2999,Z4258⟩⟩,⟨⟨⟨Z176,Z4754,Z176,Z176⟩,⟨Z1316,Z5439,Z1316,Z1316⟩,⟨(R (R Z2289 u106 106) u124 124),Z7776,(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,Z3527⟩,⟨⟨(R (R Z375 u16 16) u40 40),Z4894,(R (R Z375 u16 16) u40 40),(R (R Z375 u16 16) u40 40)⟩,⟨(R (R u93 (R Z1499 u77 77) 93) u125 125),Z5720,(R (R u93 (R Z1499 u77 77) 93) u125 125),(R (R u93 (R Z1499 u77 77) 93) u125 125)⟩,(R u113 Z2513 113),Z3826⟩,⟨⟨(R Z591 u16 16),(R Z5037 u106 106),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1821,Z6987,Z1821,Z1821⟩,(R Z2781 u126 126),Z4103⟩,⟨⟨Z991,Z5208,Z991,Z991⟩,⟨(R u104 Z2071 104),(R (R Z7446 u16 16) u80 80),(R u104 Z2071 104),(R u104 Z2071 104)⟩,(R (R u60 Z3078 60) u64 64),Z4345⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4518,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u93 Z1070 93),Z5243,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z2197,Z7558,Z2197,Z2197⟩,Z3325⟩,⟨⟨Z265,Z4784,Z265,Z265⟩,⟨(R u91 Z1390 91),Z5515,(R u91 Z1390 91),(R u91 Z1390 91)⟩,(R u45 Z2330 45),Z3632⟩,⟨⟨Z476,Z4931,Z476,Z476⟩,⟨(R u29 Z1556 29),(R Z5838 u106 106),(R u29 Z1556 29),(R u29 Z1556 29)⟩,(R u113 Z2555 113),Z3881⟩,⟨⟨(R (R Z720 u77 77) u80 80),Z5084,(R (R Z720 u77 77) u80 80),(R (R Z720 u77 77) u80 80)⟩,⟨(R u104 Z1863 104),(R (R Z7192 u16 16) u80 80),(R u104 Z1863 104),(R u104 Z1863 104)⟩,(R (R (R Z2866 u24 24) u40 40) u64 64),(R Z4162 u106 106)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4576,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1144 u88 88),(R Z5294 u106 106),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2238,(R (R Z7643 u24 24) u88 88),Z2238,Z2238⟩,Z3399⟩,⟨⟨Z293,(R Z4819 u106 106),Z293,Z293⟩,⟨(R u60 Z1428 60),(R Z5566 u106 106),(R u60 Z1428 60),(R u60 Z1428 60)⟩,(R u63 (R u45 Z2385 45) 63),Z3710⟩,⟨⟨Z512,Z4968,Z512,Z512⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R Z6820 u24 24) u88 88),(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,(R u113 Z2617 113),Z4015⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5111,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u104 Z1954 104),Z7313,(R u104 Z1954 104),(R u104 Z1954 104)⟩,(R u62 (R u60 Z2957 60) 62),Z4215⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4734,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1199 u88 88),Z5404,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2255,Z7713,Z2255,Z2255⟩,Z3463⟩,⟨⟨(R u103 Z336 103),(R Z4861 u106 106),(R u103 Z336 103),(R u103 Z336 103)⟩,⟨(R u29 Z1468 29),(R Z5633 u106 106),(R u29 Z1468 29),(R u29 Z1468 29)⟩,(R (R (R Z2461 u16 16) u40 40) u64 64),Z3761⟩,⟨⟨(R u91 Z557 91),Z5006,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R Z1759 u106 106),(R (R (R (R Z6934 u16 16) u24 24) u80 80) u88 88),(R Z1759 u106 106),(R Z1759 u106 106)⟩,Z2734,Z4078⟩,⟨⟨Z932,Z5153,Z932,Z932⟩,⟨(R u104 (R u103 Z2058 103) 104),(R (R (R (R Z7425 u16 16) u24 24) u80 80) u88 88),(R u104 (R u103 Z2058 103) 104),(R u104 (R u103 Z2058 103) 104)⟩,(R u60 Z3054 60),Z4278⟩⟩,⟨⟨⟨Z184,Z4759,Z184,Z184⟩,⟨Z1329,Z5458,Z1329,Z1329⟩,⟨(R (R Z2294 u106 106) u124 124),Z7821,(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,Z3540⟩,⟨⟨Z380,Z4908,Z380,Z380⟩,⟨(R u29 Z1503 29),(R Z5734 u106 106),(R u29 Z1503 29),(R u29 Z1503 29)⟩,(R u113 Z2517 113),Z3832⟩,⟨⟨Z605,Z5047,Z605,Z605⟩,⟨Z1828,Z6995,Z1828,Z1828⟩,Z2787,Z4126⟩,⟨⟨Z998,Z5213,Z998,Z998⟩,⟨Z2083,(R (R Z7456 u16 16) u80 80),Z2083,Z2083⟩,(R (R u62 (R Z3182 u61 61) 62) u64 64),Z4385⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19985 ok19985)
