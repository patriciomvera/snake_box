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
private def s37080 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3211625) (lf 9076861023945032040484) (lf 57349)) (node (lf 7046766631) (lf 783712102706954268) (lf 7046766631) (lf 7046766631)) (node (lf 57730333745223) (lf 9372026947921477763116) (lf 57730333745223) (lf 57730333745223)) (node (lf 139104127639725) (lf 1130485979237498892) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 900812293645844612) (lf 819744752982736926) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 61026049777679) (lf 774706003769131038) (lf 61026049777679) (lf 61026049777679)) (node (lf 64327403610133) (lf 100067638165556) (lf 64327403610133) (lf 64327403610133)) (node (lf 2007157) (lf 1130522264866586662) (lf 2007157) (lf 2007157))) (node (node (lf 99516339626117) (lf 107214061436974) (lf 99516339626117) (lf 99516339626117)) (node (lf 65424767508503) (lf 774711501327269928) (lf 65424767508503) (lf 65424767508503)) (node (lf 6241820749) (lf 117659958689846) (lf 6241820749) (lf 6241820749)) (node (lf 14093884496544902398014) (lf 639585918575034376) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 10671546511) (lf 1597524) (lf 10671546511) (lf 10671546511)) (node (lf 8389140541) (lf 9372026945722454507560) (lf 8389140541) (lf 8389140541)) (node (lf 15638241477) (lf 9298122895628379537484) (lf 15638241477) (lf 15638241477)) (node (lf 3244337) (lf 7969822179145682452492) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1335443) (lf 3277173) (lf 1098979471933358136) (lf 1335443)) (node (lf 101716168335497) (lf 864776895999770652) (lf 101716168335497) (lf 101716168335497)) (node (lf 15638012041) (lf 819750795330633774) (lf 15638012041) (lf 15638012041)) (node (lf 9298240007367613317292) (lf 137998239318030) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 5167620109) (lf 878296496611885096) (lf 5167620109) (lf 5167620109)) (node (lf 532527) (lf 6715425577628246376478) (lf 532527) (lf 532527)) (node (lf 135804250415255) (lf 9371846808334429126708) (lf 135804250415255) (lf 135804250415255)) (node (lf 1135041812513980596) (lf 107756837699611) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 118209782145171) (lf 1144013272338382900) (lf 118209782145171) (lf 118209782145171)) (node (lf 135801968418983) (lf 7379508369780556333096) (lf 135801968418983) (lf 135801968418983)) (node (lf 8523603999) (lf 918839882737614912) (lf 8523603999) (lf 8523603999)) (node (lf 141304291786944) (lf 6789140484234552836104) (lf 141304291786944) (lf 141304291786944))) (node (node (lf 1368227) (lf 138549404860512) (lf 1368227) (lf 1368227)) (node (lf 4228243487) (lf 7379508371979579588652) (lf 4228243487) (lf 4228243487)) (node (lf 7449927719) (lf 138546787385428) (lf 7449927719) (lf 7449927719)) (node (lf 3440961) (lf 6124994650483552600078) (lf 3440961) (lf 3440961)))) (node (node (node (lf 10000375941) (lf 3383707) (lf 8560262135479863541828) (lf 10000375941)) (node (lf 11611234443) (lf 85768350105628) (lf 11611234443) (lf 11611234443)) (node (lf 12249052438445024641036) (lf 109962840309806) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 140203773485231) (lf 1130531059751780372) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 2080497675) (lf 1134999473395925027) (lf 2080497675) (lf 2080497675)) (node (lf 12148170899) (lf 9298023791147809767454) (lf 12148170899) (lf 12148170899)) (node (lf 6510288969) (lf 9371909858729212428340) (lf 6510288969) (lf 6510288969)) (node (lf 1144050111280365782) (lf 138005084799046) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 5973155863) (lf 12886237248) (lf 5973155863) (lf 5973155863)) (node (lf 35737953542185) (lf 8855301938875533361192) (lf 35737953542185) (lf 35737953542185)) (node (lf 942187) (lf 1080969471202164800) (lf 942187) (lf 942187)) (node (lf 3375377) (lf 882780298453483528) (lf 3375377) (lf 3375377))) (node (node (lf 125906229502117) (lf 17047249022) (lf 125906229502117) (lf 125906229502117)) (node (lf 12953575609) (lf 7527136367765052981292) (lf 12953575609) (lf 12953575609)) (node (lf 13282160193960348811304) (lf 139652339056726) (lf 13282160193960348811304) (lf 13282160193960348811304)) (node (lf 3293515) (lf 7969669061156398088212) (lf 3293515) (lf 3293515)))) (node (node (node (lf 4765048839) (lf 878307490923020316) (lf 1153052360986968152) (lf 4765048839)) (node (lf 95119165653132) (lf 139648446742556) (lf 95119165653132) (lf 95119165653132)) (node (lf 130856783528078) (lf 117659421818926) (lf 130856783528078) (lf 130856783528078)) (node (lf 16175194345) (lf 1130538756467507222) (lf 16175194345) (lf 16175194345))) (node (node (lf 82814444134824463330082835) (lf 1080958479508570156) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 134702591025331) (lf 1080950779504492574) (lf 134702591025331) (lf 134702591025331)) (node (lf 1810635) (lf 105565330604086) (lf 1810635) (lf 1810635)) (node (lf 68727329366077) (lf 1130537662727225452) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1269907) (lf 112163272949836) (lf 1269907) (lf 1269907)) (node (lf 516147) (lf 963862685006069800) (lf 516147) (lf 516147)) (node (lf 1990851) (lf 1144024264971288648) (lf 1990851) (lf 1990851)) (node (lf 3359007) (lf 1153049057083326472) (lf 3359007) (lf 3359007))) (node (node (lf 127004935774343) (lf 8855193845887406506012) (lf 127004935774343) (lf 127004935774343)) (node (lf 97926681115941660810297348) (lf 94564443127852) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16040960235) (lf 1130484879457419272) (lf 16040960235) (lf 16040960235)) (node (lf 3391835) (lf 9002839852772854530070) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 1106053) (lf 3342697) (lf 1153022670817132582) (lf 1106053)) (node (lf 3825541157) (lf 95667980976156) (lf 3825541157) (lf 3825541157)) (node (lf 48933166948361) (lf 6715425586424339398702) (lf 48933166948361) (lf 48933166948361)) (node (lf 139104396091597) (lf 137998105100300) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 1006739467) (lf 107212987596830) (lf 1006739467) (lf 1006739467)) (node (lf 131403384938639) (lf 9371720695450234617886) (lf 131403384938639) (lf 131403384938639)) (node (lf 102762089264516544363790356) (lf 7527136372163099492404) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 68727329300565) (lf 1130537658029604902) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 98966046916740) (lf 13087653934) (lf 98966046916740) (lf 98966046916740)) (node (lf 93696104703966975552176150) (lf 6641611585233067819048) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 6241755165) (lf 1135007169977778230) (lf 6241755165) (lf 6241755165)) (node (lf 9445881521099734106302) (lf 5534689829625983565832) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 14966579343) (lf 139646433132611) (lf 14966579343) (lf 14966579343)) (node (lf 4094009373) (lf 6641611587432091074604) (lf 4094009373) (lf 4094009373)) (node (lf 15906676901) (lf 1135019264605683788) (lf 15906676901) (lf 15906676901)) (node (lf 3408183) (lf 7969876222341210996748) (lf 3408183) (lf 3408183)))) (node (node (node (lf 872488965) (lf 3277175) (lf 9002983986652628320312) (lf 872488965)) (node (lf 128105521160357) (lf 9371810766343270563868) (lf 128105521160357) (lf 128105521160357)) (node (lf 7181279307) (lf 100067235512366) (lf 7181279307) (lf 7181279307)) (node (lf 69826438291503) (lf 1130534357884059662) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 112710479093899) (lf 864783498371137576) (lf 112710479093899) (lf 112710479093899)) (node (lf 532525) (lf 98966650126366) (lf 532525) (lf 532525)) (node (lf 9076798002144061571222) (lf 8855355988668131672116) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 69826975260727) (lf 1130522266879852612) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 118209782145159) (lf 100066497658934) (lf 118209782145159) (lf 118209782145159)) (node (lf 135801968320663) (lf 98967321215016) (lf 135801968320663) (lf 135801968320663)) (node (lf 2089183) (lf 112163071557696) (lf 2089183) (lf 2089183)) (node (lf 3195139) (lf 6789149491433807593480) (lf 3195139) (lf 3195139))) (node (node (lf 88253503491431971867082756) (lf 139646433230915) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 12953575599) (lf 810742497369554988) (lf 12953575599) (lf 12953575599)) (node (lf 16040927463) (lf 1144046255204073556) (lf 16040927463) (lf 16040927463)) (node (lf 3178821) (lf 8560036925811680657422) (lf 3178821) (lf 3178821)))) (node (node (node (lf 13221666949) (lf 3539327) (lf 1153051260133146692) (lf 13221666949)) (node (lf 8633859947400709554314) (lf 1144000075715477532) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 13758931085) (lf 918829987938271278) (lf 13758931085) (lf 13758931085)) (node (lf 16040911023) (lf 1130538756333289492) (lf 16040911023) (lf 16040911023))) (node (node (lf 11745222795) (lf 878297596391964716) (lf 11745222795) (lf 11745222795)) (node (lf 16308920467) (lf 7896125284738862252062) (lf 16308920467) (lf 16308920467)) (node (lf 14564376776) (lf 1144013269855109172) (lf 14564376776) (lf 14564376776)) (node (lf 1144050110474928310) (lf 1130531064315183192) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 5973155849) (lf 1135014321366990912) (lf 5973155849) (lf 5973155849)) (node (lf 106115288719541) (lf 7896107275837910876200) (lf 106115288719541) (lf 106115288719541)) (node (lf 1892581) (lf 131954281152576) (lf 1892581) (lf 1892581)) (node (lf 3391763) (lf 972852292208869384) (lf 3391763) (lf 3391763))) (node (node (lf 8412526037914533249156) (lf 6198817663272125448220) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 565315) (lf 8855301941074556616748) (lf 565315) (lf 565315)) (node (lf 128108608430249) (lf 16912449632) (lf 128108608430249) (lf 128108608430249)) (node (lf 3539277) (lf 8781478922788425629716) (lf 3539277) (lf 3539277)))) (node (node (node (lf 10134610055) (lf 85768349966364) (lf 1153055660595642472) (lf 10134610055)) (node (lf 129753983254668) (lf 7379454321087469649950) (lf 129753983254668) (lf 129753983254668)) (node (lf 16174915785) (lf 11677728814) (lf 16174915785) (lf 16174915785)) (node (lf 17248952557) (lf 1130511269615927332) (lf 17248952557) (lf 17248952557))) (node (node (lf 12013723795) (lf 1135014320024813612) (lf 12013723795) (lf 12013723795)) (node (lf 101716973625493) (lf 131951999451166) (lf 101716973625493) (lf 101716973625493)) (node (lf 1827019) (lf 109963377180726) (lf 1827019) (lf 1827019)) (node (lf 14020088513050138345532) (lf 1130537662861443182) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 10478164980977407000588) (lf 1135019267223158860) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1564851) (lf 1134999473396285480) (lf 1564851) (lf 1564851)) (node (lf 7315726437) (lf 131954818023496) (lf 7315726437) (lf 7315726437)) (node (lf 3490079) (lf 7969633027961332547596) (lf 3490079) (lf 3490079))) (node (node (lf 6715398561535624495238) (lf 6420241642551826022428) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 8412634141899923931268) (lf 1144008871808499756) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 9224444023324234301610) (lf 1130504670667014152) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3408225) (lf 1153040261929697302) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 1597573) (lf 3244397) (lf 9076861025044543668262) (lf 1597573)) (node (lf 57728185999397) (lf 98966515908636) (lf 57728185999397) (lf 57728185999397)) (node (lf 14564270277) (lf 7896017207143898185774) (lf 14564270277) (lf 14564270277)) (node (lf 139104127590573) (lf 1130533258238197772) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 11476770955) (lf 1080971123556745246) (lf 11476770955) (lf 11476770955)) (node (lf 1071961176664260750) (lf 7527055295275178770462) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 48934106488855) (lf 105565196386356) (lf 48934106488855) (lf 48934106488855)) (node (lf 13724936101522781798452) (lf 138001057890360) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 3691175955) (lf 918833290969448500) (lf 3691175955) (lf 3691175955)) (node (lf 101717107957911) (lf 7527055300772736909352) (lf 101717107957911) (lf 101717107957911)) (node (lf 16980353181) (lf 9372026953419035902006) (lf 16980353181) (lf 16980353181)) (node (lf 141304359002353) (lf 8781316786604770230280) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 12886196380) (lf 14362001475) (lf 12886196380) (lf 12886196380)) (node (lf 1564735) (lf 7895990184446622285868) (lf 1564735) (lf 1564735)) (node (lf 9003074085041038983332) (lf 138552156323916) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3359035) (lf 9076770938758344933388) (lf 3359035) (lf 3359035)))) (node (node (node (lf 4630618117) (lf 3375485) (lf 1153049060304551992) (lf 4630618117)) (node (lf 1044936279962468516) (lf 918820091528314908) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 15772262603) (lf 7527136368864564609070) (lf 15772262603) (lf 15772262603)) (node (lf 132507192090799) (lf 140754333843470) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 112711552835717) (lf 918826693899681832) (lf 112711552835717) (lf 112711552835717)) (node (lf 7583834153) (lf 819742000042917918) (lf 7583834153) (lf 7583834153)) (node (lf 1777753) (lf 1080962874132299828) (lf 1777753) (lf 1777753)) (node (lf 13798700558169410289718) (lf 1130537660042870852) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 963870385950048390) (lf 918839882200670272) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 9076626847213796245654) (lf 7896026211044618059816) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1585320401457348696) (lf 12885590080) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3350935) (lf 1153012773199069192) (lf 3350935) (lf 3350935))) (node (node (lf 88255274414894044026257412) (lf 16107724912) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12819292319) (lf 9371756731943835041836) (lf 12819292319) (lf 12819292319)) (node (lf 16040911015) (lf 1080981565830070358) (lf 16040911015) (lf 16040911015)) (node (lf 3162439) (lf 1153022669206519822) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1543577607) (lf 878294296783290396) (lf 1108015258624950342) (lf 1543577607)) (node (lf 7315234853) (lf 9371909845535072895004) (lf 7315234853) (lf 7315234853)) (node (lf 130306960629901) (lf 963865983540953134) (lf 130306960629901) (lf 130306960629901)) (node (lf 62129856946281) (lf 1130504671606538262) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 11745353871) (lf 900827139401121836) (lf 11745353871) (lf 11745353871)) (node (lf 31339638464533) (lf 1080950779504394270) (lf 31339638464533) (lf 31339638464533)) (node (lf 1007709) (lf 138550545711156) (lf 1007709) (lf 1007709)) (node (lf 1040507) (lf 1130538760896692312) (lf 1040507) (lf 1040507))) (node (node (lf 1261056277933637640) (lf 963880284506996808) (lf 1261056277933637640) (lf 1261056277933637640)) (node (lf 105565532897460) (lf 9298059825442386935848) (lf 105565532897460) (lf 105565532897460)) (node (lf 1876131) (lf 139650862661696) (lf 1876131) (lf 1876131)) (node (lf 3424537) (lf 1098953083654291464) (lf 3424537) (lf 3424537))) (node (node (lf 88859811120685952419553314) (lf 86871887822876) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 1614019) (lf 109962706092076) (lf 1614019) (lf 1614019)) (node (lf 1080992019110461640) (lf 139654083887216) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3424597) (lf 9076861015148939018260) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1122313) (lf 10940022812) (lf 1122313) (lf 1122313)) (node (lf 7449468971) (lf 92369580261406) (lf 7449468971) (lf 7449468971)) (node (lf 102158438002440724053245970) (lf 9298239972726016966702) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 7986896979) (lf 1130531060825522212) (lf 7986896979) (lf 7986896979))) (node (node (lf 1946329107) (lf 819750800632234030) (lf 1946329107) (lf 1946329107)) (node (lf 828761849185206420) (lf 139648580960286) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 1728667) (lf 8855355989767643299894) (lf 1728667) (lf 1728667)) (node (lf 1153060609606975724) (lf 140754334679156) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 14832345237) (lf 117653516222531) (lf 14832345237) (lf 14832345237)) (node (lf 1466523) (lf 117659019165736) (lf 1466523) (lf 1466523)) (node (lf 7852630117) (lf 9372081006510169096264) (lf 7852630117) (lf 7852630117)) (node (lf 3260709) (lf 8707529812508821061644) (lf 3260709) (lf 3260709))) (node (node (lf 8486322024707295297670) (lf 774704904257503260) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12027664485213765386246) (lf 9298122878036193493036) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 68727060930605) (lf 1130522262853320712) (lf 68727060930605) (lf 68727060930605)) (node (lf 3514795) (lf 6789149506826970382372) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1597575) (lf 3285391) (lf 8707746009480191049784) (lf 1597575)) (node (lf 57728185999369) (lf 819740900531290140) (lf 57728185999369) (lf 57728185999369)) (node (lf 119310502109321) (lf 9371756733043346669614) (lf 119310502109321) (lf 119310502109321)) (node (lf 9298240007368016167084) (lf 140746884603916) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 1155085) (lf 1134993975838007326) (lf 1155085) (lf 1155085)) (node (lf 385069) (lf 8855220868584682405918) (lf 385069) (lf 385069)) (node (lf 103367511432038939215151126) (lf 7896107282434980642868) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 138554908754148) (lf 1130534360702631992) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 5838921751) (lf 12080930868) (lf 5838921751) (lf 5838921751)) (node (lf 101717107859607) (lf 8855220874082240544808) (lf 101717107859607) (lf 101717107859607)) (node (lf 8523620447) (lf 900825484228100160) (lf 8523620447) (lf 8523620447)) (node (lf 141304291885296) (lf 675614715594063880) (lf 141304291885296) (lf 141304291885296))) (node (node (lf 319523) (lf 131954482479200) (lf 319523) (lf 319523)) (node (lf 8523358271) (lf 9297942734051098345516) (lf 8523358271) (lf 8523358271)) (node (lf 7047274567) (lf 14362001492) (lf 7047274567) (lf 7047274567)) (node (lf 3277117) (lf 1153051256375050252) (lf 3277117) (lf 3277117)))) (node (node (node (lf 9463472261) (lf 3473789) (lf 1153055657374416952) (lf 9463472261)) (node (lf 1044936279962452104) (lf 112160655638556) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 1679437) (lf 105564793733166) (lf 1679437) (lf 1679437)) (node (lf 17114734831) (lf 1130504671472320532) (lf 17114734831) (lf 17114734831))) (node (node (lf 918828891447050372) (lf 1080971124227833896) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1466419) (lf 9371765731446508404766) (lf 1466419) (lf 1466419)) (node (lf 6510288983) (lf 963869282746941492) (lf 6510288983) (lf 6510288983)) (node (lf 140204310323415) (lf 138003205521478) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 3825393685) (lf 105559559266368) (lf 3825393685) (lf 3825393685)) (node (lf 35737953558581) (lf 7379562412976084877352) (lf 35737953558581) (lf 35737953558581)) (node (lf 193520556802136) (lf 8855401031261475225664) (lf 193520556802136) (lf 193520556802136)) (node (lf 3547567) (lf 8707691939896383438856) (lf 3547567) (lf 3547567))) (node (node (lf 99517145063557) (lf 16912769148) (lf 99517145063557) (lf 99517145063557)) (node (lf 17114325151) (lf 7896026213243641315372) (lf 17114325151) (lf 17114325151)) (node (lf 13282160193960349040712) (lf 131955757547606) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3457353) (lf 9003074035555431710734) (lf 3457353) (lf 3457353)))) (node (node (node (lf 2617368583) (lf 810733699330375708) (lf 1153049062452035672) (lf 2617368583)) (node (lf 95119232770189) (lf 131951865233436) (lf 95119232770189) (lf 95119232770189)) (node (lf 1958111) (lf 1135002771931168814) (lf 1958111) (lf 1958111)) (node (lf 132507192107241) (lf 1130531059885998102) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 122889) (lf 94568939520044) (lf 122889) (lf 122889)) (node (lf 93089501971846011145191444) (lf 8855401012569777553438) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 680011) (lf 864791189650931766) (lf 680011) (lf 680011)) (node (lf 2056435) (lf 1130537662458789992) (lf 2056435) (lf 2056435))) (node (node (lf 221203) (lf 13423370312) (lf 221203) (lf 221203)) (node (lf 516157) (lf 918826689403387944) (lf 516157) (lf 516157)) (node (lf 1892515) (lf 963880277192114248) (lf 1892515) (lf 1892515)) (node (lf 3440925) (lf 8781623031379431981064) (lf 3440925) (lf 3440925))) (node (node (lf 96218610196615) (lf 7527028272577902870556) (lf 96218610196615) (lf 96218610196615)) (node (lf 46734412161093) (lf 112161729380396) (lf 46734412161093) (lf 46734412161093)) (node (lf 1080992019110232232) (lf 137999849668635) (lf 1080992019110232232) (lf 1080992019110232232)) (node (lf 3424599) (lf 747680006213517334) (lf 3424599) (lf 3424599)))) (node (node (node (lf 110512261111943) (lf 1144003926019784732) (lf 110512261111943) (lf 110512261111943)) (node (lf 4228243471) (lf 6641602572536254922782) (lf 4228243471) (lf 4228243471)) (node (lf 1089988771729391762) (lf 7084369478396991160372) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16577880275) (lf 140754334023716) (lf 16577880275) (lf 16577880275))) (node (node (lf 5704687637) (lf 918841538044854318) (lf 5704687637) (lf 5704687637)) (node (lf 1098979476296204436) (lf 7084324435803647606824) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 6510321749) (lf 12214501430) (lf 6510321749) (lf 6510321749)) (node (lf 2089087) (lf 1152998479547695112) (lf 2089087) (lf 2089087))) (node (node (lf 10551816850382935736334) (lf 131948912214083) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 1126004372394033306) (lf 1134999473396383784) (lf 1126004372394033306) (lf 1126004372394033306)) (node (lf 7852564517) (lf 1135019264605585484) (lf 7852564517) (lf 7852564517)) (node (lf 3211559) (lf 8707538819708075819020) (lf 3211559) (lf 3211559))) (node (node (lf 22542605918217) (lf 9371720694350722990108) (lf 22542605918217) (lf 22542605918217)) (node (lf 1646665) (lf 1135001672419639340) (lf 1646665) (lf 1646665)) (node (lf 110016382146554406048989228) (lf 1130537656016338952) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (node (lf 3228003) (lf 8560118002699601379364) (lf 3228003) (lf 3228003)))))) (node (node (node (node (node (lf 286725) (lf 3228009) (lf 1153055656032239652) (lf 286725)) (node (lf 31338833174537) (lf 7895990175650529263644) (lf 31338833174537) (lf 31338833174537)) (node (lf 48933166964745) (lf 138550008840236) (lf 48933166964745) (lf 48933166964745)) (node (lf 130307900154029) (lf 1130493675819008012) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 900812293645844612) (lf 900827138461597726) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 96218744414351) (lf 8855211861385427648542) (lf 96218744414351) (lf 96218744414351)) (node (lf 64327672045637) (lf 9297978767246163886132) (lf 64327672045637) (lf 64327672045637)) (node (lf 68727329415253) (lf 1130531060959739942) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 810733704834072708) (lf 1080959579020197934) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 65424633159703) (lf 94569274638376) (lf 65424633159703) (lf 65424633159703)) (node (lf 8389369941) (lf 9371909859828724056118) (lf 8389369941) (lf 8389369941)) (node (lf 14093884496544365527102) (lf 7969633025762309292040) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 12819095703) (lf 138549404860500) (lf 12819095703) (lf 12819095703)) (node (lf 4094074925) (lf 138549740404776) (lf 4094074925) (lf 4094074925)) (node (lf 15638241445) (lf 9371909871923351961676) (lf 15638241445) (lf 15638241445)) (node (lf 3391797) (lf 8707691942095406694412) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1597587) (lf 3309941) (lf 8560262128882793775160) (lf 1597587)) (node (lf 128105521160359) (lf 864776896805077020) (lf 128105521160359) (lf 128105521160359)) (node (lf 128107668906121) (lf 7896026214343152943150) (lf 128107668906121) (lf 128107668906121)) (node (lf 1957999) (lf 1130531059349127182) (lf 1957999) (lf 1957999))) (node (node (lf 5167751181) (lf 783718705078321192) (lf 5167751181) (lf 5167751181)) (node (lf 7583834159) (lf 7527082316872943042590) (lf 7583834159) (lf 7583834159)) (node (lf 135804116164759) (lf 918833285667848244) (lf 135804116164759) (lf 135804116164759)) (node (lf 138554908639412) (lf 138001863196740) (lf 138554908639412) (lf 138554908639412))) (node (node (lf 100615985488007) (lf 1144021519816441908) (lf 100615985488007) (lf 100615985488007)) (node (lf 135801968418967) (lf 810740297540993064) (lf 135801968418967) (lf 135801968418967)) (node (lf 1827031) (lf 7896125303430559924288) (lf 1827031) (lf 1827031)) (node (lf 141304157569216) (lf 7969732104954111623176) (lf 141304157569216) (lf 141304157569216))) (node (node (lf 1400995) (lf 138546787385411) (lf 1400995) (lf 1400995)) (node (lf 8523341871) (lf 7527082324569524437036) (lf 8523341871) (lf 8523341871)) (node (lf 7986798663) (lf 139646433230932) (lf 7986798663) (lf 7986798663)) (node (lf 3506497) (lf 6789077437138304417806) (lf 3506497) (lf 3506497)))) (node (node (node (lf 11074117765) (lf 3408255) (lf 1153040265016705092) (lf 11074117765)) (node (lf 15772000427) (lf 1080949679992766492) (lf 15772000427) (lf 15772000427)) (node (lf 12249124504285601153036) (lf 9371846805035894243374) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 16040943791) (lf 1130533258775068692) (lf 16040943791) (lf 16040943791))) (node (node (lf 3154370575) (lf 1135014319756378152) (lf 3154370575) (lf 3154370575)) (node (lf 16308936883) (lf 900806793335734302) (lf 16308936883) (lf 16308936883)) (node (lf 14564376776) (lf 1080962874132398132) (lf 14564376776) (lf 14564376776)) (node (lf 1144050111280365750) (lf 138005219033158) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 3825377289) (lf 12885450816) (lf 3825377289) (lf 3825377289)) (node (lf 4362543157) (lf 105564391079976) (lf 4362543157) (lf 4362543157)) (node (lf 876611) (lf 12885688384) (lf 876611) (lf 876611)) (node (lf 3457297) (lf 7969876220142187741192) (lf 3457297) (lf 3457297))) (node (node (lf 6641602578041397330052) (lf 1144052854756982908) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 17248559295) (lf 864785692092792876) (lf 17248559295) (lf 17248559295)) (node (lf 13282160193960214593576) (lf 16107044960) (lf 13282160193960214593576) (lf 13282160193960214593576)) (node (lf 3391821) (lf 8707538824106122330132) (lf 3391821) (lf 3391821)))) (node (node (node (lf 9597689991) (lf 900827138327379996) (lf 1153055659521900632) (lf 9597689991)) (node (lf 129753983303844) (lf 9372080982320913285148) (lf 129753983303844) (lf 129753983303844)) (node (lf 1679561) (lf 9298122879135705120814) (lf 1679561) (lf 1679561)) (node (lf 17248952559) (lf 140754333909014) (lf 17248952559) (lf 17248952559))) (node (node (lf 10134659219) (lf 1080971124496269356) (lf 10134659219) (lf 10134659219)) (node (lf 99517816152213) (lf 10603986974) (lf 99517816152213) (lf 99517816152213)) (node (lf 2056413) (lf 9298023804341949300790) (lf 2056413) (lf 2056413)) (node (lf 14020088513050675347548) (lf 1108015261108060268) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 1269899) (lf 112156629106755) (lf 1269899) (lf 1269899)) (node (lf 516123) (lf 92365419872296) (lf 516123) (lf 516123)) (node (lf 1990819) (lf 117661166649416) (lf 1990819) (lf 1990819)) (node (lf 3408159) (lf 9076861008551869251592) (lf 3408159) (lf 3408159))) (node (node (lf 100617059360903) (lf 92369446043676) (lf 100617059360903) (lf 100617059360903)) (node (lf 125907571875973) (lf 1080958476085788716) (lf 125907571875973) (lf 125907571875973)) (node (lf 15906726091) (lf 1130485978969063432) (lf 15906726091) (lf 15906726091)) (node (lf 3440987) (lf 9076626829067826954262) (lf 3440987) (lf 3440987))))) (node (node (node (node (lf 1138821) (lf 3506539) (lf 8781623047872106397734) (lf 1138821)) (node (lf 2751766537) (lf 9371729701549977747484) (lf 2751766537) (lf 2751766537)) (node (lf 57729259970569) (lf 7084360467899201519662) (lf 57729259970569) (lf 57729259970569)) (node (lf 139104396091565) (lf 972862741059141644) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 5033271307) (lf 89620801650718) (lf 5033271307) (lf 5033271307)) (node (lf 855780147877691534) (lf 6641611579735509680158) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 102762974726248130400632852) (lf 864790090139303988) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 68727329300533) (lf 1130538757541249062) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 98966516703364) (lf 1135002774548742190) (lf 98966516703364) (lf 98966516703364)) (node (lf 93696104730989123407757334) (lf 6715398561528040243240) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 8389369885) (lf 1144014369366736950) (lf 8389369885) (lf 8389369885)) (node (lf 9445881521099733975230) (lf 6789068426640514777096) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 8191210140077751713934) (lf 139651063988308) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 8389107757) (lf 7084333445201925619756) (lf 8389107757) (lf 8389107757)) (node (lf 16443547845) (lf 1144026463994642508) (lf 16443547845) (lf 16443547845)) (node (lf 3424567) (lf 8560262104693537964044) (lf 3424567) (lf 3424567)))) (node (node (node (lf 2483101701) (lf 3449251) (lf 1153040264211398712) (lf 2483101701)) (node (lf 128104447385737) (lf 109961632350236) (lf 128104447385737) (lf 128104447385737)) (node (lf 5167996939) (lf 9297978763947629002798) (lf 5167996939) (lf 5167996939)) (node (lf 13503521126143666995246) (lf 1130537656418992142) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 112711552835723) (lf 878307491728326696) (lf 112711552835723) (lf 112711552835723)) (node (lf 7583834157) (lf 9297969747952281223198) (lf 7583834157) (lf 7583834157)) (node (lf 1108004270019068054) (lf 112162266251316) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 69826975162455) (lf 1130531062973005892) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 819742003734659206) (lf 13087719478) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 7010591510958326464662) (lf 9297969753449839362088) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1826975) (lf 9298077853035035983936) (lf 1826975) (lf 1826975)) (node (lf 3219847) (lf 747672309632122888) (lf 3219847) (lf 3219847))) (node (node (lf 88255274414894044227608610) (lf 139651063988320) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 12953575583) (lf 8855247897879028072492) (lf 12953575583) (lf 12953575583)) (node (lf 16577798375) (lf 16912449620) (lf 16577798375) (lf 16577798375)) (node (lf 3195205) (lf 1153012773601722382) (lf 3195205) (lf 3195205)))) (node (node (node (lf 13221798021) (lf 131954482479139) (lf 1044953867785797702) (lf 13221798021)) (node (lf 1417261) (lf 963856088607408156) (lf 1417261) (lf 1417261)) (node (lf 15906611405) (lf 8855355985369596788782) (lf 15906611405) (lf 15906611405)) (node (lf 17114718383) (lf 140754333892628) (lf 17114718383) (lf 17114718383))) (node (node (lf 96217938911367) (lf 864785697394393132) (lf 96217938911367) (lf 96217938911367)) (node (lf 8929043885775664726162) (lf 8855355976573503766558) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1777864) (lf 131953475846196) (lf 1777864) (lf 1777864)) (node (lf 9372058511608756486326) (lf 1130533263338471512) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 1261038683465875464) (lf 109956800512067) (lf 1261038683465875464) (lf 1261038683465875464)) (node (lf 101717107974313) (lf 900812290893873192) (lf 101717107974313) (lf 101717107974313)) (node (lf 1925349) (lf 9298239982621621616704) (lf 1925349) (lf 1925349)) (node (lf 3178773) (lf 1044909887320539144) (lf 3178773) (lf 3178773))) (node (node (lf 8412526040113556504708) (lf 7526983236581629083676) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 581699) (lf 105564659515436) (lf 581699) (lf 581699)) (node (lf 132506789388457) (lf 17046683744) (lf 132506789388457) (lf 132506789388457)) (node (lf 3162451) (lf 9002839851673342902292) (lf 3162451) (lf 3162451)))) (node (node (node (lf 11208351879) (lf 107212853477404) (lf 9076870070726705397868) (lf 11208351879)) (node (lf 1433647) (lf 7527028273677414498334) (lf 1433647) (lf 1433647)) (node (lf 16107798728) (lf 1135002771931267118) (lf 16107798728) (lf 16107798728)) (node (lf 17248952553) (lf 90170355925028) (lf 17248952553) (lf 17248952553))) (node (node (lf 14161207443) (lf 1144021519279570988) (lf 14161207443) (lf 14161207443)) (node (lf 134702591025317) (lf 9298239963929923944478) (lf 134702591025317) (lf 134702591025317)) (node (lf 2056415) (lf 918834385179476022) (lf 2056415) (lf 2056415)) (node (lf 114852565098911132447113276) (lf 1130538762373087342) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 10478164998020038606868) (lf 1135019269370642508) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1564843) (lf 1144006672785244200) (lf 1564843) (lf 1564843)) (node (lf 7852597349) (lf 9372026963314640552008) (lf 7852597349) (lf 7852597349)) (node (lf 3522847) (lf 9002650696090946486284) (lf 3522847) (lf 3522847))) (node (node (lf 8486322024707362447522) (lf 6641602571436743295004) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1026930679425286276) (lf 963864884700430380) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1941613) (lf 1130511267736879112) (lf 1941613) (lf 1941613)) (node (lf 3440993) (lf 9076861016248450646038) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 1138823) (lf 3309933) (lf 1153052357631524902) (lf 1138823)) (node (lf 3825541129) (lf 9297969746852769595420) (lf 3825541129) (lf 3825541129)) (node (lf 15638012101) (lf 810743596881182766) (lf 15638012101) (lf 15638012101)) (node (lf 130307497500845) (lf 1130534357749841932) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 13624254603) (lf 10603749406) (lf 13624254603) (lf 13624254603)) (node (lf 1071961176664227982) (lf 783713202218582046) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 65426780905495) (lf 9298023803242437673012) (lf 65426780905495) (lf 65426780905495)) (node (lf 13724904574675183108148) (lf 1130522266074546232) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 3691241495) (lf 98966986031156) (lf 3691241495) (lf 3691241495)) (node (lf 135802102669491) (lf 783718699776720936) (lf 135802102669491) (lf 135802102669491)) (node (lf 138553297830044) (lf 138550679928886) (lf 138553297830044) (lf 138553297830044)) (node (lf 141304359002305) (lf 1153002877594271752) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 1573022) (lf 14362894422) (lf 1573022) (lf 1573022)) (node (lf 4362592311) (lf 783720899605282860) (lf 4362592311) (lf 4362592311)) (node (lf 1892455) (lf 139651667968076) (lf 1892455) (lf 1892455)) (node (lf 3391803) (lf 1153040261258608652) (lf 3391803) (lf 3391803)))) (node (node (node (lf 2483200005) (lf 3391869) (lf 9003074058645175894072) (lf 2483200005)) (node (lf 1044928033423917192) (lf 7896125283639350624284) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 13758980235) (lf 864786791604420654) (lf 13758980235) (lf 13758980235)) (node (lf 140203907735783) (lf 1130485979774369812) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 112711552966797) (lf 918841537642201128) (lf 112711552966797) (lf 112711552966797)) (node (lf 925737) (lf 8855256897381701435422) (lf 925737) (lf 925737)) (node (lf 53332287348821) (lf 12080283700) (lf 53332287348821) (lf 53332287348821)) (node (lf 140204310421719) (lf 1130538759554515012) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 963870386419851398) (lf 918841539252813888) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 9076653869361651826838) (lf 819747497601056808) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1585320401457348696) (lf 1135012667535818816) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3416479) (lf 828737102924939272) (lf 3416479) (lf 3416479))) (node (node (lf 99517413531813) (lf 1135039058432458864) (lf 99517413531813) (lf 99517413531813)) (node (lf 17114325175) (lf 7084369473998944649260) (lf 17114325175) (lf 17114325175)) (node (lf 16577781927) (lf 14362083414) (lf 16577781927) (lf 16577781927)) (node (lf 3211591) (lf 9076770939857856561166) (lf 3211591) (lf 3211591)))) (node (node (node (lf 2617319431) (lf 878296495806578716) (lf 140753863868486) (lf 2617319431)) (node (lf 7315234829) (lf 1080949679992864796) (lf 7315234829) (lf 7315234829)) (node (lf 8707854107422429315212) (lf 95663954755630) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7584211053) (lf 1130511268676403222) (lf 7584211053) (lf 7584211053))) (node (node (lf 783713206178758790) (lf 918841537910636588) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 64325255864357) (lf 10603888670) (lf 64325255864357) (lf 64325255864357)) (node (lf 761883) (lf 139650057355316) (lf 761883) (lf 761883)) (node (lf 1007723) (lf 140754334449752) (lf 1007723) (lf 1007723))) (node (node (lf 1261056277933621256) (lf 1080973869248479267) (lf 1261056277933621256) (lf 1261056277933621256)) (node (lf 101717040857256) (lf 9371846801737359360040) (lf 101717040857256) (lf 101717040857256)) (node (lf 1925351) (lf 9372081002112122585152) (lf 1925351) (lf 1925351)) (node (lf 3490073) (lf 140746615734280) (lf 3490073) (lf 3490073))) (node (node (lf 88859811084653856798556166) (lf 6346436651858344083484) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1663171) (lf 7896125292435443646508) (lf 1663171) (lf 1663171)) (node (lf 1080992019110461608) (lf 9372081028500401651824) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3539285) (lf 1153051256911921172) (lf 3539285) (lf 3539285)))) (node (node (node (lf 73735) (lf 10469531676) (lf 73735) (lf 73735)) (node (lf 4228243495) (lf 9297915704756752678942) (lf 4228243495) (lf 4228243495)) (node (lf 16309215443) (lf 9372026949020989390894) (lf 16309215443) (lf 16309215443)) (node (lf 16577896691) (lf 1130533259848810532) (lf 16577896691) (lf 16577896691))) (node (node (lf 5704425491) (lf 864786796906020910) (lf 5704425491) (lf 5704425491)) (node (lf 1098979476296319140) (lf 9372080983420424912926) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 2056395) (lf 112162400469046) (lf 2056395) (lf 2056395)) (node (lf 1153060609606975708) (lf 140754334695542) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 14832345229) (lf 117660831105108) (lf 14832345229) (lf 14832345229)) (node (lf 2056371) (lf 9371909852132142661672) (lf 2056371) (lf 2056371)) (node (lf 7315693637) (lf 963882476215369804) (lf 7315693637) (lf 7315693637)) (node (lf 3309861) (lf 1153002877862707212) (lf 3309861) (lf 3309861))) (node (node (lf 1384489) (lf 8855211860285916020764) (lf 1384489) (lf 1384489)) (node (lf 12027736542807803314182) (lf 9371909854331165917228) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 62129722466349) (lf 1130531058946473992) (lf 62129722466349) (lf 62129722466349)) (node (lf 3539297) (lf 7969741127546529169444) (lf 3539297) (lf 3539297))))) (node (node (node (node (lf 1204363) (lf 3342703) (lf 9002893914660080746552) (lf 1204363)) (node (lf 101716168335525) (lf 100066027552796) (lf 101716168335525) (lf 101716168335525)) (node (lf 128106595131529) (lf 7084369475098456277038) (lf 128106595131529) (lf 128106595131529)) (node (lf 8855504637150434525356) (lf 140754333827084) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 1946263563) (lf 1135014319085289502) (lf 1946263563) (lf 1946263563)) (node (lf 7583686701) (lf 95668115193886) (lf 7583686701) (lf 7583686701)) (node (lf 135804250415315) (lf 900818887963639860) (lf 135804250415315) (lf 135804250415315)) (node (lf 1135041812513980596) (lf 1130537659237564472) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 47832447049751) (lf 12080144436) (lf 47832447049751) (lf 47832447049751)) (node (lf 135802102669479) (lf 95668786282536) (lf 135802102669479) (lf 135802102669479)) (node (lf 6510338079) (lf 900825485033406528) (lf 6510338079) (lf 6510338079)) (node (lf 1157564759124345024) (lf 7969669054559328321544) (lf 1157564759124345024) (lf 1157564759124345024))) (node (node (lf 352291) (lf 1335392) (lf 352291) (lf 352291)) (node (lf 4228309039) (lf 9371729710346070769708) (lf 4228309039) (lf 4228309039)) (node (lf 7047274535) (lf 1135024762163740756) (lf 7047274535) (lf 7047274535)) (node (lf 3350935) (lf 9003083041655174840332) (lf 3350935) (lf 3350935)))) (node (node (node (lf 10000343173) (lf 3506557) (lf 972885277557702724) (lf 10000343173)) (node (lf 1400875) (lf 9298077833243826683932) (lf 1400875) (lf 1400875)) (node (lf 42336231399437) (lf 9298023799943902789678) (lf 42336231399437) (lf 42336231399437)) (node (lf 140203907735727) (lf 1130511268542185492) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 918828892453707914) (lf 11274616867) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 3691421747) (lf 7527136360068471586846) (lf 3691421747) (lf 3691421747)) (node (lf 53332287332425) (lf 8855401024664405458996) (lf 53332287332425) (lf 53332287332425)) (node (lf 140204310323383) (lf 138004279394374) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 5972877333) (lf 107215269396544) (lf 5972877333) (lf 5972877333)) (node (lf 3825655861) (lf 7527136365566029725736) (lf 3825655861) (lf 3825655861)) (node (lf 843877) (lf 117660629778496) (lf 843877) (lf 843877)) (node (lf 3383707) (lf 8781478916191355863048) (lf 3383707) (lf 3383707))) (node (node (lf 125906229469349) (lf 16912449603) (lf 125906229469349) (lf 125906229469349)) (node (lf 1581121) (lf 819749696624312364) (lf 1581121) (lf 1581121)) (node (lf 13282160193960349040680) (lf 9298239994716249522262) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3162443) (lf 9076861011850404134926) (lf 3162443) (lf 3162443)))) (node (node (node (lf 4764852231) (lf 819740898585133084) (lf 8781713147352444665944) (lf 4764852231)) (node (lf 130303739125925) (lf 9298239962830412316700) (lf 130303739125925) (lf 130303739125925)) (node (lf 1826959) (lf 1144009971320127534) (lf 1826959) (lf 1826959)) (node (lf 141303419363565) (lf 1130533258909286422) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 106505) (lf 94564442988588) (lf 106505) (lf 106505)) (node (lf 93091568025198314593337380) (lf 117658348077086) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 104576584825608356753915930) (lf 7896071254737473241142) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 2056427) (lf 1130538761970434152) (lf 2056427) (lf 2056427))) (node (node (lf 221195) (lf 1135017070347386952) (lf 221195) (lf 221195)) (node (lf 499763) (lf 8855355982071061905448) (lf 499763) (lf 499763)) (node (lf 1990891) (lf 1080973869248577608) (lf 1990891) (lf 1990891)) (node (lf 3473693) (lf 9002983960264349253640) (lf 3473693) (lf 3473693))) (node (node (lf 127005338443943) (lf 756690504942682140) (lf 127005338443943) (lf 127005338443943)) (node (lf 97926681115943860034904130) (lf 9298077842039919706156) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1080992018976014504) (lf 138004279394331) (lf 1080992018976014504) (lf 1080992018976014504)) (node (lf 3490135) (lf 1153012774138593302) (lf 3490135) (lf 3490135)))) (node (node (node (lf 110512261111941) (lf 1144021518205829148) (lf 110512261111941) (lf 110512261111941)) (node (lf 7449468943) (lf 7527046288075924013086) (lf 7449468943) (lf 7449468943)) (node (lf 64327135158341) (lf 7379517383576880857140) (lf 64327135158341) (lf 64327135158341)) (node (lf 16577880243) (lf 1130504672680280102) (lf 16577880243) (lf 16577880243))) (node (node (lf 46732801187861) (lf 107214061338670) (lf 46732801187861) (lf 46732801187861)) (node (lf 1499191) (lf 7527046293573482151976) (lf 1499191) (lf 1499191)) (node (lf 6510321741) (lf 1144014369366638646) (lf 6510321741) (lf 6510321741)) (node (lf 69826975227999) (lf 6124958618387998687240) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 10551960965571011592206) (lf 131954482479188) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 4362575925) (lf 1144006672785342504) (lf 4362575925) (lf 4362575925)) (node (lf 6778560549) (lf 1144026463994544204) (lf 6778560549) (lf 6778560549)) (node (lf 3309863) (lf 1153003977374351372) (lf 3309863) (lf 3309863))) (node (node (lf 57727112241189) (lf 6641611578635998052380) (lf 57727112241189) (lf 57727112241189)) (node (lf 48933166964805) (lf 1144008871808598060) (lf 48933166964805) (lf 48933166964805)) (node (lf 139104396091627) (lf 1130538755527983112) (lf 139104396091627) (lf 139104396091627)) (node (lf 3260771) (lf 8707691955289546227748) (lf 3260771) (lf 3260771)))))) (node (node (node (node (node (lf 548871) (lf 3260777) (lf 7969822193439333613606) (lf 548871)) (node (lf 57728185999399) (lf 783712103512260636) (lf 57728185999399) (lf 57728185999399)) (node (lf 57729259986953) (lf 139649520484396) (lf 57729259986953) (lf 57729259986953)) (node (lf 139104396091621) (lf 1130494775330652172) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 109962438189190) (lf 918823944785068062) (lf 109962438189190) (lf 109962438189190)) (node (lf 131403384971431) (lf 94568603549726) (lf 131403384971431) (lf 131403384971431)) (node (lf 64327135043605) (lf 9371765743541136310324) (lf 64327135043605) (lf 64327135043605)) (node (lf 68727329415221) (lf 1130533259983028262) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 85771907383428) (lf 1080971124630487086) (lf 85771907383428) (lf 85771907383428)) (node (lf 93694038668630720082395158) (lf 9297933724652820332584) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 6241820701) (lf 1080963973644025910) (lf 6241820701) (lf 6241820701)) (node (lf 141304358953199) (lf 8559928836122088685576) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 14966579351) (lf 138546787287107) (lf 14966579351) (lf 14966579351)) (node (lf 4094074909) (lf 139649252048936) (lf 4094074909) (lf 4094074909)) (node (lf 16443613413) (lf 1080976068271931468) (lf 16443613413) (lf 16443613413)) (node (lf 3424565) (lf 9076626823570268815372) (lf 3424565) (lf 3424565)))) (node (node (node (lf 7158066364012550996100) (lf 3228023) (lf 8707836081472738623544) (lf 7158066364012550996100)) (node (lf 128104447402121) (lf 8855301932278463594524) (lf 128104447402121) (lf 128104447402121)) (node (lf 1044953874296242312) (lf 819750796135940142) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 69826572574767) (lf 1130533258372415502) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 42334217805837) (lf 878297596123529256) (lf 42334217805837) (lf 42334217805837)) (node (lf 925743) (lf 810734800788160542) (lf 925743) (lf 925743)) (node (lf 1108007568621101266) (lf 7896125296833490157620) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 2023543) (lf 972885277557686299) (lf 2023543) (lf 2023543))) (node (node (lf 118208171532423) (lf 900827140072210486) (lf 118208171532423) (lf 118208171532423)) (node (lf 105015642742935) (lf 7896017203845363302440) (lf 105015642742935) (lf 105015642742935)) (node (lf 17114587351) (lf 918839883542921280) (lf 17114587351) (lf 17114587351)) (node (lf 3162371) (lf 8560027915313891016712) (lf 3162371) (lf 3162371))) (node (node (lf 1466531) (lf 138551552344160) (lf 1466531) (lf 1466531)) (node (lf 8523341855) (lf 810742496564248620) (lf 8523341855) (lf 8523341855)) (node (lf 7986798631) (lf 16107044948) (lf 7986798631) (lf 7986798631)) (node (lf 3522881) (lf 7969669057857863204878) (lf 3522881) (lf 3522881)))) (node (node (node (lf 13221601413) (lf 3441023) (lf 1153049061109858372) (lf 13221601413)) (node (lf 11745452171) (lf 10469670940) (lf 11745452171) (lf 11745452171)) (node (lf 13758980237) (lf 918829987132964910) (lf 13758980237) (lf 13758980237)) (node (lf 17114718439) (lf 1130534358286712852) (lf 17114718439) (lf 17114718439))) (node (node (lf 96217938911371) (lf 1144006672784883747) (lf 96217938911371) (lf 96217938911371)) (node (lf 12282388627) (lf 109961766567966) (lf 12282388627) (lf 12282388627)) (node (lf 1777878) (lf 12080382004) (lf 1777878) (lf 1777878)) (node (lf 1144050111280234678) (lf 17180876870) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 5972860937) (lf 13087801408) (lf 5972860937) (lf 5972860937)) (node (lf 3825639465) (lf 7527172394363048755240) (lf 3825639465) (lf 3825639465)) (node (lf 942147) (lf 1135012667535917120) (lf 942147) (lf 942147)) (node (lf 3522833) (lf 8560172030501967134728) (lf 3522833) (lf 3522833))) (node (node (lf 8412526040113757855906) (lf 1144052852273938499) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 17248559289) (lf 7896071249239915102252) (lf 17248559289) (lf 17248559289)) (node (lf 132506789404873) (lf 1135039055815114848) (lf 132506789404873) (lf 132506789404873)) (node (lf 3457357) (lf 7969822183543728963604) (lf 3457357) (lf 3457357)))) (node (node (node (lf 10134560903) (lf 918841536836894748) (lf 1153056759033544792) (lf 10134560903)) (node (lf 129753983303820) (lf 6346436652957855711262) (lf 129753983303820) (lf 129753983303820)) (node (lf 1974477) (lf 9371909855430677545006) (lf 1974477) (lf 1974477)) (node (lf 141303419347177) (lf 1130494776941264932) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 12013707411) (lf 11544059948) (lf 12013707411) (lf 12013707411)) (node (lf 134702322573477) (lf 1134993975838244894) (lf 134702322573477) (lf 134702322573477)) (node (lf 1810587) (lf 900819987475267638) (lf 1810587) (lf 1810587)) (node (lf 14020088513050675347516) (lf 1130538762238869612) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 1286173) (lf 1080976073842098252) (lf 1286173) (lf 1286173)) (node (lf 1007679) (lf 1080956277062533160) (lf 1007679) (lf 1007679)) (node (lf 8929278100447367282850) (lf 13422559304) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3440927) (lf 1153055654153191432) (lf 3440927) (lf 3440927))) (node (node (lf 127005875364007) (lf 9297915703657241051164) (lf 127005875364007) (lf 127005875364007)) (node (lf 1026932878649893058) (lf 11543412780) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 15906726059) (lf 1130493675550572552) (lf 15906726059) (lf 15906726059)) (node (lf 3318163) (lf 1153022669743390742) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1204357) (lf 3178861) (lf 1153040263003439142) (lf 1204357)) (node (lf 7046766629) (lf 810733701276532764) (lf 7046766629) (lf 7046766629)) (node (lf 57730333745161) (lf 7527082325669036064814) (lf 57730333745161) (lf 57730333745161)) (node (lf 132507057627309) (lf 1130522263121756172) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 80396297311661228071944203) (lf 86867861594142) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 1071961176664260774) (lf 6715398556030482104350) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1761367) (lf 864790090944610356) (lf 1761367) (lf 1761367)) (node (lf 68727329169461) (lf 140754334040102) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1237015) (lf 1135014320159031342) (lf 1237015) (lf 1237015)) (node (lf 93696104730988573316399126) (lf 7084333443002902364200) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 16980353229) (lf 131953610063926) (lf 16980353229) (lf 16980353229)) (node (lf 9445881521099197104318) (lf 7969660047360073564168) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 12953313437) (lf 117654187327555) (lf 12953313437) (lf 12953313437)) (node (lf 8389107741) (lf 7379481350381815316524) (lf 8389107741) (lf 8389107741)) (node (lf 16443547813) (lf 131955086458956) (lf 16443547813) (lf 16443547813)) (node (lf 3506487) (lf 8707836057283482812428) (lf 3506487) (lf 3506487)))) (node (node (node (lf 4630585349) (lf 3187075) (lf 8707908139066776682552) (lf 4630585349)) (node (lf 128105521160329) (lf 9298059818845317169180) (lf 128105521160329) (lf 128105521160329)) (node (lf 12175328511995280900106) (lf 9371765740242601426990) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 140203907735787) (lf 1130538755930636302) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 95118293049477) (lf 900812289282998307) (lf 95118293049477) (lf 95118293049477)) (node (lf 925741) (lf 9371756724247253647390) (lf 925741) (lf 925741)) (node (lf 1108007568621101206) (lf 9298077846437966217268) (lf 1108007568621101206) (lf 1108007568621101206)) (node (lf 69826975162423) (lf 1130533261996294212) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 963857191810515078) (lf 1135014320695902262) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 9076653869361651925158) (lf 7379517376979811090472) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 17114587295) (lf 105559559405632) (lf 17114587295) (lf 17114587295)) (node (lf 3293443) (lf 7969741112153366380552) (lf 3293443) (lf 3293443))) (node (node (lf 88255274378863047984037892) (lf 16107044899) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 17114341567) (lf 98967589650476) (lf 17114341567) (lf 17114341567)) (node (lf 15638257831) (lf 17046683732) (lf 15638257831) (lf 15638257831)) (node (lf 3293509) (lf 7969822180245194080270) (lf 3293509) (lf 3293509)))) (node (node (node (lf 7231862348606289805445) (lf 734173611149213724) (lf 140751984590918) (lf 7231862348606289805445)) (node (lf 3020251173) (lf 8855401011470265925660) (lf 3020251173) (lf 3020251173)) (node (lf 15906480269) (lf 112161863598126) (lf 15906480269) (lf 15906480269)) (node (lf 9372026984762366017710) (lf 1130493676490096662) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 10671480967) (lf 864785690951942188) (lf 10671480967) (lf 10671480967)) (node (lf 1482805) (lf 112160789856286) (lf 1482805) (lf 1482805)) (node (lf 778333) (lf 9298239976024551850036) (lf 778333) (lf 778333)) (node (lf 2056315) (lf 1130534362850115672) (lf 2056315) (lf 2056315))) (node (node (lf 1261056275651919880) (lf 109964249694280) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 106115288719529) (lf 8855337967672552390696) (lf 106115288719529) (lf 106115288719529)) (node (lf 1990885) (lf 9372026958916594040896) (lf 1990885) (lf 1990885)) (node (lf 3375385) (lf 1062924286098456584) (lf 3375385) (lf 3375385))) (node (node (lf 1368103) (lf 711654509474201628) (lf 1368103) (lf 1368103)) (node (lf 614467) (lf 9371810775139363586092) (lf 614467) (lf 614467)) (node (lf 128108474212521) (lf 1144052852273938528) (lf 128108474212521) (lf 128108474212521)) (node (lf 3277139) (lf 8781623037976501747732) (lf 3277139) (lf 3277139)))) (node (node (node (lf 11208417415) (lf 1080953531236483100) (lf 9076897092324469669996) (lf 11208417415)) (node (lf 3154468903) (lf 756691605259616286) (lf 3154468903) (lf 3154468903)) (node (lf 1728595) (lf 1144009971320225838) (lf 1728595) (lf 1728595)) (node (lf 1153054011731837160) (lf 137999715713060) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 7748434236364146507923) (lf 810743601377476654) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 134702591025301) (lf 9372026940224896368670) (lf 134702591025301) (lf 134702591025301)) (node (lf 1728715) (lf 7896125297933001785398) (lf 1728715) (lf 1728715)) (node (lf 141304224719085) (lf 140754334629998) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 10478164998020038606860) (lf 1144026466477916236) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 2056383) (lf 963862685677174824) (lf 2056383) (lf 2056383)) (node (lf 7047258181) (lf 138551887888456) (lf 7047258181) (lf 7047258181)) (node (lf 3178789) (lf 1152999579327774732) (lf 3178789) (lf 3178789))) (node (node (lf 8486285992611741450374) (lf 774704903452196892) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1026932878448541828) (lf 8855401020266358947884) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 68726792478797) (lf 74771488530440) (lf 68726792478797) (lf 68726792478797)) (node (lf 3473761) (lf 1153052356557783062) (lf 3473761) (lf 3473761))))) (node (node (node (node (lf 1204359) (lf 3162479) (lf 1153055656166457382) (lf 1204359)) (node (lf 7046897705) (lf 9371756723147742019612) (lf 7046897705) (lf 7046897705)) (node (lf 13490495625) (lf 98967723868206) (lf 13490495625) (lf 13490495625)) (node (lf 139104127393965) (lf 1130537656284774412) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 11476787339) (lf 13087522846) (lf 11476787339) (lf 11476787339)) (node (lf 8781505959233624260750) (lf 7895990176750040891422) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 103367511432038939215151174) (lf 9371810779537410097204) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 139104664576181) (lf 1130531062167699512) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 5838725143) (lf 98962489499700) (lf 5838725143) (lf 5838725143)) (node (lf 105015777091751) (lf 7895990182247599030312) (lf 105015777091751) (lf 105015777091751)) (node (lf 1826911) (lf 139650191573046) (lf 1826911) (lf 1826911)) (node (lf 141304358904001) (lf 6124994647185017716744) (lf 141304358904001) (lf 141304358904001))) (node (node (lf 1573020) (lf 1135024766928781398) (lf 1573020) (lf 1573020)) (node (lf 4362592303) (lf 8855220876281263800364) (lf 4362592303) (lf 4362592303)) (node (lf 7449944167) (lf 117654187327572) (lf 7449944167) (lf 7449944167)) (node (lf 3440955) (lf 9003056020057410568204) (lf 3440955) (lf 3440955)))) (node (node (node (lf 4630683653) (lf 3416479) (lf 9076861034940148318264) (lf 4630683653)) (node (lf 8560118005452542083208) (lf 918820092333621276) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 1925323) (lf 7896071250339426730030) (lf 1925323) (lf 1925323)) (node (lf 16175194343) (lf 1130493676355878932) (lf 16175194343) (lf 16175194343))) (node (node (lf 774704907278172292) (lf 107213658685480) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 925761) (lf 100066161770526) (lf 925761) (lf 925761)) (node (lf 5973401685) (lf 1135006070466052148) (lf 5973401685) (lf 5973401685)) (node (lf 140204310421687) (lf 140754334285892) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 7896026205551422750854) (lf 105558753960000) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 9076653868811560468630) (lf 100066832859176) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 193520556818524) (lf 1144019866924777536) (lf 193520556818524) (lf 193520556818524)) (node (lf 3449251) (lf 7969822176946659196936) (lf 3449251) (lf 3449251))) (node (node (lf 95119098552453) (lf 1135039060579942512) (lf 95119098552453) (lf 95119098552453)) (node (lf 12819226783) (lf 7379517379178834346028) (lf 12819226783) (lf 12819226783)) (node (lf 1108016365787996326) (lf 1135024762163822678) (lf 1108016365787996326) (lf 1108016365787996326)) (node (lf 3293511) (lf 1153040261392826382) (lf 3293511) (lf 3293511)))) (node (node (node (lf 4764803079) (lf 783715955829489692) (lf 8707908156658962727000) (lf 4764803079)) (node (lf 59926403915789) (lf 10469769244) (lf 59926403915789) (lf 59926403915789)) (node (lf 1958091) (lf 1080959575597416494) (lf 1958091) (lf 1958091)) (node (lf 7584211049) (lf 137998776188950) (lf 7584211049) (lf 7584211049))) (node (node (lf 1006739465) (lf 94563637682220) (lf 1006739465) (lf 1006739465)) (node (lf 64325255864341) (lf 1134993975838146590) (lf 64325255864341) (lf 64325255864341)) (node (lf 778323) (lf 9372080995515052818484) (lf 778323) (lf 778323)) (node (lf 2072827) (lf 1130533264412213352) (lf 2072827) (lf 2072827))) (node (node (lf 237595) (lf 1080973874818842696) (lf 237595) (lf 237595)) (node (lf 105565532897448) (lf 918826688598081576) (lf 105565532897448) (lf 105565532897448)) (node (lf 1990887) (lf 918844281589432392) (lf 1990887) (lf 1990887)) (node (lf 3375389) (lf 8560262102494514708488) (lf 3375389) (lf 3375389))) (node (node (lf 88859811120682653817520134) (lf 6641584557038233780252) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1728707) (lf 918828888426643500) (lf 1728707) (lf 1728707)) (node (lf 8855486620552901755048) (lf 139654889193596) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3359063) (lf 1153052356423565332) (lf 3359063) (lf 3359063)))) (node (node (node (lf 335881) (lf 13087506460) (lf 335881) (lf 335881)) (node (lf 3154436111) (lf 9371702681051725103134) (lf 3154436111) (lf 3154436111)) (node (lf 14430134419) (lf 138550143057966) (lf 14430134419) (lf 14430134419)) (node (lf 16443662547) (lf 1130537657895387172) (lf 16443662547) (lf 16443662547))) (node (node (lf 3557007381) (lf 900827139535339566) (lf 3557007381) (lf 3557007381)) (node (lf 1098979476296319124) (lf 6641602578033813061672) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 9224371956932425629850) (lf 9298077847537477845046) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 1153060609606910172) (lf 6789032397843495747592) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 990878240020267148) (lf 6443139139) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1400987) (lf 1080956277062631464) (lf 1400987) (lf 1400987)) (node (lf 7315693605) (lf 1080976068271833164) (lf 7315693605) (lf 7315693605)) (node (lf 3326245) (lf 6789077436038792790028) (lf 3326245) (lf 3326245))) (node (node (lf 2751782949) (lf 94568469331996) (lf 2751782949) (lf 2751782949)) (node (lf 98531217821732469624815622) (lf 1080958476085887020) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 68726792233005) (lf 1130533257969762312) (lf 68726792233005) (lf 68726792233005)) (node (lf 3162467) (lf 8560036937906308562980) (lf 3162467) (lf 3162467))))) (node (node (node (node (lf 1335435) (lf 3482023) (lf 972878680487936056) (lf 1335435)) (node (lf 92919941079177) (lf 9297978754052024352796) (lf 92919941079177) (lf 92919941079177)) (node (lf 15638143177) (lf 7379517380278345973806) (lf 15638143177) (lf 15638143177)) (node (lf 9298240007368015970476) (lf 1130494775464869902) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 5167489029) (lf 1144003926154002462) (lf 5167489029) (lf 5167489029)) (node (lf 385065) (lf 9297942726354516951070) (lf 385065) (lf 385065)) (node (lf 119311441748119) (lf 109963242962996) (lf 119311441748119) (lf 119311441748119)) (node (lf 138554908754100) (lf 1130538758749208632) (lf 138554908754100) (lf 138554908754100))) (node (node (lf 100615985488019) (lf 1135006073083625524) (lf 100615985488019) (lf 100615985488019)) (node (lf 135802102669463) (lf 9297942731852075089960) (lf 135802102669463) (lf 135802102669463)) (node (lf 8523604055) (lf 109964048269376) (lf 8523604055) (lf 8523604055)) (node (lf 141304291885248) (lf 8707538817509052563464) (lf 141304291885248) (lf 141304291885248))) (node (node (lf 417827) (lf 786499) (lf 417827) (lf 417827)) (node (lf 4228309023) (lf 6715425585324827770924) (lf 4228309023) (lf 4228309023)) (node (lf 7986864231) (lf 1144031961552699476) (lf 7986864231) (lf 7986864231)) (node (lf 3375425) (lf 6789068429939049660430) (lf 3375425) (lf 3375425)))) (node (node (node (lf 11074084997) (lf 3539325) (lf 1044942872669372484) (lf 11074084997)) (node (lf 3154485291) (lf 9371864809538799108124) (lf 3154485291) (lf 3154485291)) (node (lf 59928551661581) (lf 7896107279136445759534) (lf 59928551661581) (lf 59928551661581)) (node (lf 16175194287) (lf 137998641971220) (lf 16175194287) (lf 16175194287))) (node (node (lf 918828892453707908) (lf 11275624488) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 7717969971) (lf 7896071241543333707806) (lf 7717969971) (lf 7717969971)) (node (lf 6510288981) (lf 117659824472116) (lf 6510288981) (lf 6510288981)) (node (lf 140204310192311) (lf 138004547862598) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 3825393673) (lf 1080969474624847936) (lf 3825393673) (lf 3825393673)) (node (lf 4362543159) (lf 7896071247040891846696) (lf 4362543159) (lf 4362543159)) (node (lf 942183) (lf 9298122889031309770816) (lf 942183) (lf 942183)) (node (lf 3358987) (lf 9076626821371245559816) (lf 3358987) (lf 3358987))) (node (node (lf 125905424130181) (lf 16913031292) (lf 125905424130181) (lf 125905424130181)) (node (lf 4362575929) (lf 100067101294636) (lf 4362575929) (lf 4362575929)) (node (lf 108807456308923179341512744) (lf 9372026971011221946454) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3244363) (lf 1153052356020912142) (lf 3244363) (lf 3244363)))) (node (node (node (lf 2617434119) (lf 878301993364799516) (lf 9076861052532334362712) (lf 2617434119)) (node (lf 130303739125901) (lf 9372026939125384740892) (lf 130303739125901) (lf 130303739125901)) (node (lf 1958031) (lf 963865984212058158) (lf 1958031) (lf 1958031)) (node (lf 16175194349) (lf 1130534358420930582) (lf 16175194349) (lf 16175194349))) (node (node (lf 149534520999944) (lf 107213927219244) (lf 149534520999944) (lf 149534520999944)) (node (lf 93091568025198314593337364) (lf 9298122870339612098590) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1827037) (lf 864791190456238134) (lf 1827037) (lf 1827037)) (node (lf 2072701) (lf 140754334580840) (lf 2072701) (lf 2072701))) (node (node (lf 1286299) (lf 1144024269602144328) (lf 1286299) (lf 1286299)) (node (lf 499739) (lf 112161460944936) (lf 499739) (lf 499739)) (node (lf 1925315) (lf 13422461000) (lf 1925315) (lf 1925315)) (node (lf 3490077) (lf 9076770936559321677832) (lf 3490077) (lf 3490077))) (node (node (lf 100616656707719) (lf 7895963154052764991516) (lf 100616656707719) (lf 100616656707719)) (node (lf 97926090784102505085681668) (lf 9371864818334892130348) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7449976939) (lf 1130480481410842632) (lf 7449976939) (lf 7449976939)) (node (lf 3539287) (lf 7969822184643240591382) (lf 3539287) (lf 3539287)))) (node (node (node (lf 92368171745412) (lf 878296495940796446) (lf 92368171745412) (lf 92368171745412)) (node (lf 25841409253391) (lf 774706002963824670) (lf 25841409253391) (lf 25841409253391)) (node (lf 64327403610181) (lf 819754093865517108) (lf 64327403610181) (lf 64327403610181)) (node (lf 16309182643) (lf 1130511269750145062) (lf 16309182643) (lf 16309182643))) (node (node (lf 83418980840616371454885892) (lf 95668451147822) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 31339772698647) (lf 774711500521963560) (lf 31339772698647) (lf 31339772698647)) (node (lf 8389402717) (lf 963870382258569270) (lf 8389402717) (lf 8389402717)) (node (lf 69826975227967) (lf 6789041405042750504968) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 10551960982613777399830) (lf 1335380) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 4362575917) (lf 131952670539816) (lf 4362575917) (lf 4362575917)) (node (lf 15906709733) (lf 8855401037858544992332) (lf 15906709733) (lf 15906709733)) (node (lf 3326247) (lf 1153011673955860492) (lf 3326247) (lf 3326247))) (node (node (lf 3825541159) (lf 6715398554930970476572) (lf 3825541159) (lf 3825541159)) (node (lf 57729259987013) (lf 131952938975276) (lf 57729259987013) (lf 57729259987013)) (node (lf 132507057873069) (lf 140754333794312) (lf 132507057873069) (lf 132507057873069)) (node (lf 3309923) (lf 1153022670682914852) (lf 3309923) (lf 3309923)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3309929) (lf 8560118003799113007142) (lf 77978150488493595035746308)) (node (lf 57727112241161) (lf 8855220867485170778140) (lf 57727112241161) (lf 57727112241161)) (node (lf 57730333745221) (lf 9372080991117006307372) (lf 57730333745221) (lf 57730333745221)) (node (lf 132507057823917) (lf 1130504670935449612) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 109962438189188) (lf 918841536971112478) (lf 109962438189188) (lf 109962438189188)) (node (lf 131403384971407) (lf 9297933719155262193694) (lf 131403384971407) (lf 131403384971407)) (node (lf 102762974726248130400632900) (lf 7379562419573154644020) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 64329148440629) (lf 1130534359494672422) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 98966516703378) (lf 11678277678) (lf 98966516703378) (lf 98966516703378)) (node (lf 93696104730989123407855638) (lf 9371720700947792756776) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8389369933) (lf 12214599734) (lf 8389369933) (lf 8389369933)) (node (lf 141304358887647) (lf 1152999579059339272) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 12819095695) (lf 138551552344148) (lf 12819095695) (lf 12819095695)) (node (lf 8389107765) (lf 9372080988917983051816) (lf 8389107765) (lf 8389107765)) (node (lf 15906676933) (lf 13690994764) (lf 15906676933) (lf 15906676933)) (node (lf 3359031) (lf 1153022669072302092) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1089541) (lf 3252619) (lf 8781623057767711047736) (lf 1089541)) (node (lf 101716168319113) (lf 105563585773596) (lf 101716168319113) (lf 101716168319113)) (node (lf 1663051) (lf 8855256906177794457646) (lf 1663051) (lf 1663051)) (node (lf 69826438324271) (lf 1071941932995690510) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 95118293049483) (lf 810740302842593320) (lf 95118293049483) (lf 95118293049483)) (node (lf 368681) (lf 8855247890182446678046) (lf 368681) (lf 368681)) (node (lf 999917878962176150) (lf 918833286473154612) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 69826975260759) (lf 972885279906660420) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 118209782210711) (lf 918834390481076278) (lf 118209782210711) (lf 118209782210711)) (node (lf 135802505322663) (lf 810740298346299432) (lf 135802505322663) (lf 135802505322663)) (node (lf 14967038111) (lf 8855355995265201438784) (lf 14967038111) (lf 14967038111)) (node (lf 3187075) (lf 1153011673687425032) (lf 3187075) (lf 3187075))) (node (node (lf 1351717) (lf 139648916504672) (lf 1351717) (lf 1351717)) (node (lf 12953575607) (lf 7896017206044386557996) (lf 12953575607) (lf 12953575607)) (node (lf 6912794663) (lf 1135039055815114836) (lf 6912794663) (lf 6912794663)) (node (lf 3547567) (lf 1153003977508569102) (lf 3547567) (lf 3547567)))) (node (node (node (lf 11074183301) (lf 3506559) (lf 9076861041537218084932) (lf 11074183301)) (node (lf 15772016811) (lf 1134992876326518812) (lf 15772016811) (lf 15772016811)) (node (lf 15906480325) (lf 7896125293534955274286) (lf 15906480325) (lf 15906480325)) (node (lf 140203773452463) (lf 1130537656821645332) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 10671480971) (lf 1144006675268616232) (lf 10671480971) (lf 10671480971)) (node (lf 16308953267) (lf 918821191039942686) (lf 16308953267) (lf 16308953267)) (node (lf 14564376776) (lf 1135006070466150452) (lf 14564376776) (lf 14564376776)) (node (lf 1112522164304265398) (lf 17181925446) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 5973155861) (lf 1135012670153392192) (lf 5973155861) (lf 5973155861)) (node (lf 4362543145) (lf 900812290088566824) (lf 4362543145) (lf 4362543145)) (node (lf 106994141370981130044981282) (lf 1144019866924875840) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3358995) (lf 1153029265873731592) (lf 3358995) (lf 3358995))) (node (node (lf 8412490009117514285188) (lf 1144052856904466556) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 140750441922744) (lf 864785692898099244) (lf 140750441922744) (lf 140750441922744)) (node (lf 132506789404841) (lf 1144046255204073568) (lf 132506789404841) (lf 132506789404841)) (node (lf 3490125) (lf 8707691946493453205524) (lf 3490125) (lf 3490125)))) (node (node (node (lf 11208302727) (lf 107212853379100) (lf 9076861061328427384936) (lf 11208302727)) (node (lf 1062944631225090188) (lf 6420223629252828135454) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1974473) (lf 1080959575597514798) (lf 1974473) (lf 1974473)) (node (lf 16175177961) (lf 1130504672546062372) (lf 16175177961) (lf 16175177961))) (node (node (lf 14161191059) (lf 13087637548) (lf 14161191059) (lf 14161191059)) (node (lf 134702322573461) (lf 1144001175227203614) (lf 134702322573461) (lf 134702322573461)) (node (lf 1827027) (lf 8855337975369133785142) (lf 1827027) (lf 1827027)) (node (lf 14020088513050675216444) (lf 140754334613612) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 10478020865789331144716) (lf 13691805772) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 94905178124558540946620442) (lf 11274977320) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1876069) (lf 1144024264971386952) (lf 1876069) (lf 1876069)) (node (lf 3473695) (lf 6789041407241773760524) (lf 3473695) (lf 3473695))) (node (node (lf 127005338427527) (lf 9371702679952213475356) (lf 127005338427527) (lf 127005338427527)) (node (lf 918844288368394372) (lf 1135001672419541036) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 16040943787) (lf 1130494775062216712) (lf 16040943787) (lf 16040943787)) (node (lf 3375457) (lf 9002983967960930648086) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 1335429) (lf 3195245) (lf 1153049059096592422) (lf 1335429)) (node (lf 31338833158153) (lf 8855247889082935050268) (lf 31338833158153) (lf 31338833158153)) (node (lf 12101460469257547055112) (lf 810743596075876398) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 139104127590605) (lf 1130531059214909452) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 9597722763) (lf 107212987695134) (lf 9597722763) (lf 9597722763)) (node (lf 1071952929991475342) (lf 7379481342685233922078) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 65426915254343) (lf 8855301945472603127860) (lf 65426915254343) (lf 65426915254343)) (node (lf 13724936101522781798484) (lf 1130511270958104632) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 2080563219) (lf 1144009973803499566) (lf 2080563219) (lf 2080563219)) (node (lf 101717107957927) (lf 7379481348182792060968) (lf 101717107957927) (lf 101717107957927)) (node (lf 14832738461) (lf 9298239977124063477814) (lf 14832738461) (lf 14832738461)) (node (lf 9408965512754617893054) (lf 8707529810309797806088) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 1294492) (lf 1080981571400237142) (lf 1294492) (lf 1294492)) (node (lf 95509714830349899516968988) (lf 783720898799976492) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 15369543845) (lf 9298239989218691383372) (lf 15369543845) (lf 15369543845)) (node (lf 3522871) (lf 8781623033578455236620) (lf 3522871) (lf 3522871)))) (node (node (node (lf 2483134469) (lf 3219847) (lf 9003056044246666379320) (lf 2483134469)) (node (lf 828755251310133384) (lf 9371846795140289593372) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 1679563) (lf 7379562416274619760686) (lf 1679563) (lf 1679563)) (node (lf 16175194347) (lf 140747891392526) (lf 16175194347) (lf 16175194347))) (node (node (lf 112710479093893) (lf 900827139132686376) (lf 112710479093893) (lf 112710479093893)) (node (lf 532521) (lf 7527091324072197799966) (lf 532521) (lf 532521)) (node (lf 1108007568553951382) (lf 98962489638964) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 69826975031351) (lf 1130534361507938372) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 963870386419851410) (lf 1144014371850010678) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 9076653869361651925142) (lf 7527091329569755938856) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1585320401457348696) (lf 1080969471202066496) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3318163) (lf 8560036922513145774088) (lf 3318163) (lf 3318163))) (node (node (lf 88255274414891845003001860) (lf 16107044931) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12819292335) (lf 9297969755648862617644) (lf 12819292335) (lf 12819292335)) (node (lf 16577847527) (lf 1144052852273938516) (lf 16577847527) (lf 16577847527)) (node (lf 3342661) (lf 9076626824669780443150) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1105927) (lf 878288799225069596) (lf 140753058463814) (lf 1105927)) (node (lf 3020201997) (lf 117658213859356) (lf 3020201997) (lf 3020201997)) (node (lf 130305886822541) (lf 9298077843139431333934) (lf 130305886822541) (lf 130305886822541)) (node (lf 1974385) (lf 1130494776001740822) (lf 1974385) (lf 1974385))) (node (node (lf 11745222791) (lf 878307491996762156) (lf 11745222791) (lf 11745222791)) (node (lf 64325255864371) (lf 9298077834343338311710) (lf 64325255864371) (lf 64325255864371)) (node (lf 761939) (lf 9372026952319524274228) (lf 761939) (lf 761939)) (node (lf 1024123) (lf 1130537661385048152) (lf 1024123) (lf 1024123))) (node (node (lf 1261056277933637652) (lf 963880282359513160) (lf 1261056277933637652) (lf 1261056277933637652)) (node (lf 106115288703145) (lf 109962437656616) (lf 106115288703145) (lf 106115288703145)) (node (lf 1876163) (lf 138551351017536) (lf 1876163) (lf 1876163)) (node (lf 3408153) (lf 1071931485487415304) (lf 3408153) (lf 3408153))) (node (node (lf 30239724216359) (lf 8855148809891132719132) (lf 30239724216359) (lf 30239724216359)) (node (lf 680003) (lf 900814489917128748) (lf 680003) (lf 680003)) (node (lf 132506789159081) (lf 138554572243056) (lf 132506789159081) (lf 132506789159081)) (node (lf 3391829) (lf 1153040261795479572) (lf 3391829) (lf 3391829)))) (node (node (node (lf 747680011046158471) (lf 1080971123422527516) (lf 747680011046158471) (lf 747680011046158471)) (node (lf 3154468879) (lf 8855193846986918133790) (lf 3154468879) (lf 3154468879)) (node (lf 5839167571) (lf 131953073193006) (lf 5839167571) (lf 5839167571)) (node (lf 7986913395) (lf 1130522264732368932) (lf 7986913395) (lf 7986913395))) (node (node (lf 1220629) (lf 819750793317302307) (lf 1220629) (lf 1220629)) (node (lf 134702322458773) (lf 138549069316126) (lf 134702322458773) (lf 134702322458773)) (node (lf 2056403) (lf 918834385984782390) (lf 2056403) (lf 2056403)) (node (lf 141304224719069) (lf 1130538762775740532) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 10537312397) (lf 1144026468625399884) (lf 10537312397) (lf 10537312397)) (node (lf 1466539) (lf 8855401018067335692328) (lf 1466539) (lf 1466539)) (node (lf 7047258149) (lf 139651399532616) (lf 7047258149) (lf 7047258149)) (node (lf 3195173) (lf 7969660049559096819724) (lf 3195173) (lf 3195173))) (node (node (lf 8486322021408760414342) (lf 7895981168451274506268) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 12027736550504451858498) (lf 117659287601196) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 68727060930637) (lf 137997836664840) (lf 68727060930637) (lf 68727060930637)) (node (lf 3490145) (lf 1153055655092715542) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 1335431) (lf 3244399) (lf 7969876246530466807864) (lf 1335431)) (node (lf 7046766601) (lf 7527091322972686172188) (lf 7046766601) (lf 7046766601)) (node (lf 128107668906181) (lf 9297969756748374245422) (lf 128107668906181) (lf 128107668906181)) (node (lf 9298240007368016167116) (lf 1130538755796418572) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 7453250302387237781643) (lf 1134996726899245086) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 4362461229) (lf 783713203023888414) (lf 4362461229) (lf 4362461229)) (node (lf 103366625961301253300994070) (lf 900818887158333492) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 139104664461493) (lf 1130533261190987832) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 5838659591) (lf 107214464090164) (lf 5838659591) (lf 5838659591)) (node (lf 135802505339063) (lf 783718700582027304) (lf 135802505339063) (lf 135802505339063)) (node (lf 6510338135) (lf 9372080996614564446262) (lf 6510338135) (lf 6510338135)) (node (lf 141304224686273) (lf 6789077433839769534472) (lf 141304224686273) (lf 141304224686273))) (node (node (lf 303139) (lf 131948912312387) (lf 303139) (lf 303139)) (node (lf 4362592287) (lf 95669054717996) (lf 4362592287) (lf 4362592287)) (node (lf 7986815079) (lf 1080981565829988436) (lf 7986815079) (lf 7986815079)) (node (lf 3506491) (lf 9076861010750892507148) (lf 3506491) (lf 3506491)))) (node (node (node (lf 4630814725) (lf 3441021) (lf 1153052358839484472) (lf 4630814725)) (node (lf 1044936279962468488) (lf 8855355975473992138780) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 1663115) (lf 864786792409727022) (lf 1663115) (lf 1663115)) (node (lf 132507192058031) (lf 1130494775867523092) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 918820095354028164) (lf 92365419511843) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 11216124835161132335144) (lf 9297978755151535980574) (lf 11216124835161132335144) (lf 11216124835161132335144)) (node (lf 53332287348809) (lf 1144013269855010868) (lf 53332287348809) (lf 53332287348809)) (node (lf 135805995245751) (lf 118753161953307) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 1543675913) (lf 105564055797824) (lf 1543675913) (lf 1543675913)) (node (lf 1515577) (lf 9371765736944066543656) (lf 1515577) (lf 1515577)) (node (lf 193520556818520) (lf 963875879816708160) (lf 193520556818520) (lf 193520556818520)) (node (lf 3514795) (lf 8560117987306438590472) (lf 3514795) (lf 3514795))) (node (node (lf 125905692598437) (lf 1144046259834699888) (lf 125905692598437) (lf 125905692598437)) (node (lf 17114325167) (lf 7527091331768779194412) (lf 17114325167) (lf 17114325167)) (node (lf 1908841) (lf 1144031961552781398) (lf 1908841) (lf 1908841)) (node (lf 3342663) (lf 9003056021156922195982) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1543626759) (lf 878297595318222876) (lf 8781695132953935151192) (lf 1543626759)) (node (lf 90673421238057828838834188) (lf 1134992876326617116) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1663119) (lf 11677630510) (lf 1663119) (lf 1663119)) (node (lf 7584194665) (lf 1130522263792844822) (lf 7584194665) (lf 7584194665))) (node (node (lf 122893) (lf 963877534184423468) (lf 122893) (lf 122893)) (node (lf 64324987297813) (lf 1144001175227105310) (lf 64324987297813) (lf 64324987297813)) (node (lf 778315) (lf 7527136373262611120182) (lf 778315) (lf 778315)) (node (lf 2089211) (lf 1130534363923857512) (lf 2089211) (lf 2089211))) (node (node (lf 253979) (lf 13423108168) (lf 253979) (lf 253979)) (node (lf 105565532881064) (lf 7896125290236420390952) (lf 105565532881064) (lf 105565532881064)) (node (lf 1892547) (lf 9298077857433082495048) (lf 1892547) (lf 1892547)) (node (lf 3391773) (lf 8707836055084459556872) (lf 3391773) (lf 3391773))) (node (node (lf 100617059377319) (lf 7379454319987958022172) (lf 100617059377319) (lf 100617059377319)) (node (lf 1613893) (lf 8855355984270085161004) (lf 1613893) (lf 1613893)) (node (lf 1049465172316979368) (lf 137997836312584) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3408215) (lf 1153055654958497812) (lf 3408215) (lf 3408215)))) (node (node (node (lf 598025) (lf 1135014318951071772) (lf 598025) (lf 598025)) (node (lf 7449468967) (lf 6420241643651337650206) (lf 7449468967) (lf 7449468967)) (node (lf 16309182611) (lf 139649654702126) (lf 16309182611) (lf 16309182611)) (node (lf 16443662515) (lf 1130538757407031332) (lf 16443662515) (lf 16443662515))) (node (node (lf 5704491029) (lf 918829992434565166) (lf 5704491029) (lf 5704491029)) (node (lf 1098977826827436180) (lf 6715389554328785485864) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1810525) (lf 100062001266742) (lf 1810525) (lf 1810525)) (node (lf 1139548161054703836) (lf 7969624018563054534664) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 1302559) (lf 13087014996) (lf 1302559) (lf 1302559)) (node (lf 2056363) (lf 11275075624) (lf 2056363) (lf 2056363)) (node (lf 7852564549) (lf 13690896460) (lf 7852564549) (lf 7852564549)) (node (lf 3162407) (lf 7969669056758351577100) (lf 3162407) (lf 3162407))) (node (node (lf 31338833174565) (lf 9297933718055750565916) (lf 31338833174565) (lf 31338833174565)) (node (lf 12027736550504384708614) (lf 11543511084) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 110016824881924623630630956) (lf 1130534357481406472) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (node (lf 3195235) (lf 1153012775078117412) (lf 3195235) (lf 3195235))))) (node (node (node (node (lf 1597579) (lf 3195253) (lf 1062950674377523256) (lf 1597579)) (node (lf 128104447402149) (lf 7527136358968959959068) (lf 128104447402149) (lf 128104447402149)) (node (lf 14564270217) (lf 7527091332868290822190) (lf 14564270217) (lf 14564270217)) (node (lf 9298226494919463764140) (lf 1130504671069667342) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 3020136461) (lf 1144021518340046878) (lf 3020136461) (lf 3020136461)) (node (lf 7583686697) (lf 9371729702649489375262) (lf 7583686697) (lf 7583686697)) (node (lf 122610110881943) (lf 9298059832039456702516) (lf 122610110881943) (lf 122610110881943)) (node (lf 134706416615604) (lf 140754334187576) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 118208171532435) (lf 1135006070465912884) (lf 118208171532435) (lf 118208171532435)) (node (lf 100617327796375) (lf 9371729708147047514152) (lf 100617327796375) (lf 100617327796375)) (node (lf 6376054815) (lf 9298059838636526469184) (lf 6376054815) (lf 6376054815)) (node (lf 1157564759124345024) (lf 6125057697579801018376) (lf 1157564759124345024) (lf 1157564759124345024))) (node (node (lf 1351843) (lf 1597536) (lf 1351843) (lf 1351843)) (node (lf 8523341879) (lf 7084360466799689891884) (lf 8523341879) (lf 8523341879)) (node (lf 7449927751) (lf 786516) (lf 7449927751) (lf 7449927751)) (node (lf 3408193) (lf 7969660050658608447502) (lf 3408193) (lf 3408193)))) (node (node (node (lf 13221568645) (lf 3359103) (lf 140750642266180) (lf 13221568645)) (node (lf 11745468587) (lf 963856087936303132) (lf 11745468587) (lf 11745468587)) (node (lf 12249124504285601153092) (lf 900815589428756526) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 17114718443) (lf 1130522263658627092) (lf 17114718443) (lf 17114718443))) (node (node (lf 1171471) (lf 13087604776) (lf 1171471) (lf 1171471)) (node (lf 12282405043) (lf 864777996316704798) (lf 12282405043) (lf 12282405043)) (node (lf 5973385289) (lf 9298122882434240004148) (lf 5973385289) (lf 5973385289)) (node (lf 135805189939383) (lf 138004682096710) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 5972877321) (lf 1080969471201927232) (lf 5972877321) (lf 5972877321)) (node (lf 3825655849) (lf 864783493874843688) (lf 3825655849) (lf 3825655849)) (node (lf 843843) (lf 9371909865326282195008) (lf 843843) (lf 843843)) (node (lf 3490059) (lf 1153022668803866632) (lf 3490059) (lf 3490059))) (node (node (lf 99517413499013) (lf 17046683715) (lf 99517413499013) (lf 99517413499013)) (node (lf 1441187619047702584) (lf 9371765739143089799212) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 13282128667113555558440) (lf 138552827412566) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3260747) (lf 6789077440436839301140) (lf 3260747) (lf 3260747)))) (node (node (node (lf 4764917767) (lf 864780749122306076) (lf 1153051261475323992) (lf 4764917767)) (node (lf 130303739076749) (lf 138548935098396) (lf 130303739076749) (lf 130303739076749)) (node (lf 16040681615) (lf 8855401021365870575662) (lf 16040681615) (lf 16040681615)) (node (lf 141303419363561) (lf 1130537656955863062) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 1543675923) (lf 1080958476085461027) (lf 1543675923) (lf 1543675923)) (node (lf 101716973740197) (lf 9371909846634584522782) (lf 101716973740197) (lf 101716973740197)) (node (lf 1810643) (lf 8855301946572114755638) (lf 1810643) (lf 1810643)) (node (lf 68727329366109) (lf 1130534364192292972) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1302683) (lf 112155823800387) (lf 1302683) (lf 1302683)) (node (lf 1007677) (lf 9298077839840896450600) (lf 1007677) (lf 1007677)) (node (lf 1925283) (lf 1135017065582329928) (lf 1925283) (lf 1925283)) (node (lf 3522845) (lf 1153040260990173192) (lf 3522845) (lf 3522845))) (node (node (lf 127005875314855) (lf 756690505747988508) (lf 127005875314855) (lf 127005875314855)) (node (lf 97926681079912863791333380) (lf 963864884029325356) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 109412288176133265261412394) (lf 1130481580922486792) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3359067) (lf 8707691947592964833302) (lf 3359067) (lf 3359067)))) (node (node (node (lf 109960357789828) (lf 783715955963707422) (lf 109960357789828) (lf 109960357789828)) (node (lf 61026049810471) (lf 7895981169550786134046) (lf 61026049810471) (lf 61026049810471)) (node (lf 48933972254741) (lf 819754094670823476) (lf 48933972254741) (lf 48933972254741)) (node (lf 9224480056519836713138) (lf 137999849930790) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 99516339626131) (lf 95663954616366) (lf 99516339626131) (lf 99516339626131)) (node (lf 65424767508519) (lf 7895981175048344272936) (lf 65424767508519) (lf 65424767508519)) (node (lf 6510321693) (lf 8855401025763917086774) (lf 6510321693) (lf 6510321693)) (node (lf 14093884496544902529118) (lf 7231763262812585050120) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 10551960982613777399822) (lf 688195) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 4362575901) (lf 9298239969427482083368) (lf 4362575901) (lf 4362575901)) (node (lf 16443580645) (lf 117661435084876) (lf 16443580645) (lf 16443580645)) (node (lf 3457325) (lf 7969741114352389636108) (lf 3457325) (lf 3457325))) (node (node (lf 2751782921) (lf 7527055294175667142684) (lf 2751782921) (lf 2751782921)) (node (lf 40136939708425) (lf 9298239971626505338924) (lf 40136939708425) (lf 40136939708425)) (node (lf 139104127639757) (lf 639588121155059724) (lf 139104127639757) (lf 139104127639757)) (node (lf 3178857) (lf 1153040262869221412) (lf 3178857) (lf 3178857)))))))
set_option maxRecDepth 524288 in
private def p37080 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xf2c1819195239246e68dc87b4a3cb0ebc14191e3861e0de28f0c44f07d1477e0c0812ea3bb148c27a51c3a3861df28edc59f07e547660b78041016d12b6256877c8fef01548df43278cee0de2190c321064e0de23d6c82f0fee151a0f7c1a103dd1cbe39787aca3af0bb434f51c78f66453a8a9c581238d16962d29152a3ab0c6c0f751d3879200b41f051d1891a0bec09851c787a2471a8d0d1a10c2d473e33986ed0d3147361238378a39700b48cf51c78092471a8e4c1990b4e0752881c5ad2205471e20b83eaa38b1ed48dc81d2a3871e6c3db914ea38305bc020911ea37f0f2c2d1848f07e92026404877ca37b005408251bba1661eca8dcc7e50ef546de12a87a8a36b16bc38291612367156c32651b18ad216fa24fc49f093a13d28d7d1a90b7d46b62df91ab87e646a689787fea34f05bc08251a584ee074a8d1c6192343156c34c519f879215dc23e83e0895b1e6c3db83f287e30f2c1f844ab8956139c256519d8ce6162c2b2519b88fe0f8289bc58b226d1fd61e887f4a33301040b79156a32f0c0c8c348098f3620242dd51958b46124c1fa433380ca020a198c33106d20cca8c9c03922d946462bf85d6a24b065c892518f8d320b0c31051878332461a8c6c131001a01fa8c5c00d001204aa8c4c0090259461e2cd805d03a946161168423010942ee0ab86d10a320e94380906f02f91a7629184a486fb0edc85d413387020dec1be8bae825f04cc00a812e86830d0434e46a3833e010c0e1469d868e3242310c6a30a9a1a7230ec6210a9618723bfc839103a1dfa8c1c5990b7d46062c781caa2ff023c05a517d8ce61a6a8bdc58b0d3545e608e80e905ee0d4218bc31706260de28bbc3af065545d6071812ca2e715242a5864c84ab20b43d883f2835b065c0178255035945c60718108a2df023c069516d811e02e28b5c08f00491b2636b86d50e391b1636285550d9145a60d081f18b6607c28b3c3a9217d459623a85270949458e1838845908a1e2e415878aa2c316bc38286c2a2bf0f442c783eca2bb098c1348241016d456e36186c10652129a8acc31d094d455e04780b682c7058c0ae80b6903f20bc40f515583460904012515385fe07528a8c0170ac9453e2d383f387960fca8a6c3cb00c20fd2410c8191041452e15f8378a29306842d88564a28f08842d8806703d9451603191208f03209c3c051438b7a074c8a0c7a50ffd44fe11f828aa27b3a6c1688e46a277121c89cc8370fa320ac3e8513787a2106489ac03f07d544ce2d485d2906720cc399c7330fd214ca1efc3c907bd44c61e583eea25f20b43d8512d85fe2cb2895c19703591b9636786e4a253019403f46e38d9e1b8a893c6d90cea13d2892c2d10ade00cc0d751238ada101c2df5121847e0254069511f81c6041205ec52d07721c3205dc0bb001602f288ec6d70a4a1af4385511b82ae0e74089817ca2330e2c2fa86e8a22f1fbc3f887a2a22b0eb438651138e6a1d9237ac50d0de9042e36a86f30dea19cc2c28564820f041c006810a810f067c01e858d05d6089c0e44085810e0024042511180920f9a395c475094d1ca6003872b0e51111604984450171443e25184f4a21b14d4381910b907e1f9a884c7eb0ea320ac3a85107876e1c3a882c583043e1752881c1a10632088c0f751018caa16542e050ff8ade06b2384c3b30e1143f619490e0a1b7025414180d2800b001400090daa1f70b1c1bc50f9857e0cb287ac18121ea034a87bc049021143d600d812ca1e720b43ff417582ba05d2878c0e302611c3e36b870ea1db0f4487650ef8aae1524876c3ed08c60faa875c23f04c1208e31587ff102b20b440a472f8e5e208a713ce291c4e13d2874c76f1001439e2c7804b07d143963f287aca1c70604095801b01a51dbe417876ea1c319cc36350df81ca0de286ec0e30eeb011c17781088e631cc43ba409782c6025a86dc56d0b7e42941f050ad8142028c4f94761a15a1d8286cc1b5004943168628760a1af188c148473b8ec21cec3f38534a1ab1b5c0f885b10b661c3a869c5b303dd43460d081f0a19f03a409550cd81c604aa865c23f2193192c863c0d10521431642087e6a1870de433d86c6a183034485fc23f052142f68578534a1771b5c294864b0e1942e638887151a8920464138810a16f42dc6e2860d17f142de304861517e942d636a86f4a16720bc3d547d590821f52858c7570fd142be83a87e8a15b210441847db8fe21f6a3ecc7111a9d1cd639a87d88ee71eb43f28772a157143422950a98f0a20ac3ac47098dae1c22853c005000215b41ef85bf214b1eac4178800a1470e641d18c2ea1431e144158836a13f08fc146509d8b56174284dc23f0c2606dc13145db8a921b0a2ecc5d90a92176a84cc7371075425e04c85eb212142562d786c2a1030e248405093834606941bc5091847e0992847c6d50c2a1bda83bc6cf20ed423683c83bea1171e7c3abc8350ead42260d982608f0720d43c1508787a60f5427a508588de1262841c2df20f9420628585f10dd141fe15f907d847e0de283dc1550a1605aa83cd0750f3d41de28586e68feb162c1f547a5905a1dda39cc7390f491c9e39387f50a8d41d641a8832a0e71e74838c8410ec141be42387698fe21da241fc841107d1cde39b875c8a73027c0508bd88a6f055c28d839702f9133629c84cd0a6d) (ReplayFast.packedGroup 6 0xe9c1e3528d8a661e643f4528b889e0fb2944c2bf05e14a1e2d981eca50b091c2b25283900216e2940c27b0c5549fe2cc856d235949f6295818aa4f742942dc527983fa1f8a93bc3c5032549d625c8db88cb316a42be86590ba549ce1d98378a4e3019403e526f8b0e0fb2936c05d23e949ae0b78106a4d319cc9165267a25e453a932c67908f1498e0b984f4a4c315ac2df525f8aee0f8292ed22f23720fd292dc11907e9495e29583b10315495613a81d2a4970afc179523f84620212918c5ab0bad484e08a83f6987b0b040764c1d983a046c61e52038cbe17428ddc225236f019c0404ff58b56481a7f8cff51ff208047f845c3a3760fd22e0c599236d14ee2e1853b0b81479e3ff85b8a3b714b40c551c58866025a735ce6b1cda13d28ced1790ada00d440090b307c14656838817ca31b016413a859b03a545e62b685bca2bf453c8add1b92301446602d9118a28744348a75119a29e169c13a910d8f6e1df40e94ff5842a07f47fa50ff8b6207b287ac0e322f1438e8439230a1ab16cc8ad508180d24632420c04124a920d62cd9142905b15a4886482b8b3648fa414c59f2389209e025915e903b01a4871481980d243d2405c1a121a91ff61e8925a8ff701b492547f98ca6484a3f8c3d123391fbe03091e68fcb0f2c8ca47e380c2480a1a0c3bb06811f860cb90fe8fbf1b3c88c47d98e2a1f620b5c15502d505e60ab817882ff055c0bf46eb8d9e1baa0d5c197035506c60cb81b08353065c0d441af832e06ba0b6c15502d9059e0aa816682d305540b443db87920f6a1eec3c907b905f60ab817c82f7055c0bd43f587960fd20e9c19903a507460cc81d08e031b4438046ff8da21bfa3e6c6cf21011b9e36786e687ef0f2c1fb46e98d9e1ba2381c6d10e051e9e20392568f1f1e9c3c7476b8f4e1daa3afc7a70ebd1d163d387448e4b1fc439247cb8fe21fba3e3c7f10f8d1d4e3f887528e931f943a4472d8fca1cb23dac7e50f691f1640e87c48f7320743dc4743903a1d0a3c2c82b0f091e6641a87988e7f20d439f473d906a1cf23e1c8350f851eee42087ba81c32104070408d908202323c3c8410f0d1e5e40c8796871f20641c747c1903220a23cac8270f2911c641684708f2720b43c94007905a001a2efc80b0bbd151e3fe85468f7f1fec2a347bd8ff2151a26dc7e309b51eee3ef84da8f331f8426d44718f9611c23cbc7cd08e110b63df842c8f2b1ef421647938f7610b23a4c7c108590e3e3cc838e86cf1e5c1b347478f2a0d9a39fc79306cd03863a380e08e7b1d24070408d8e7a0232392c73f0119001e39280068e5b1cb400351a38dda16148d151c980b6476a8c0c06123911fde20187f6a28f067c8c045758342451a0d6c5750359453e030914e8deb1b5437a512584224492888c3d12221445636b9114a20b16b488250db80d6436a076c16101d919fe36c867e8493068c124470b8dae1c2a386c6d70e1907b60d081ec83d706840f541cb833e072a0e4c19f039107160cf81c4838f067c0e341e9834207a21f3c3d107cd0fb61e883ec8bd31b6c2f446f38daa1bca378c6d50de10b2e0d282ca88f30f5423c41c3833e070a0c5c15f03151bde36a86f6a0ef0e3483b43e987a20fa21f2c3d107c9434e03690d2a20f14a4883510380da440a88ec3b3223902f636b80bca1cf0f44873508f8a1a423a92dc44907d149061b7836b065946be012855703d90fbe2cc83cb235e0fba89ac3d122691a4e3378692a283101c92041d58b3606648a081d4a4b319442dc519b880e466a92bc035233549560b78103003602d28a1c2012285494e1108084a1e705dc0c947778b321ddc8799182a3c3161c8f0507f875e41fa3aec75d06ce1fc43cb524b81c6492a928c2cd0211493e01f807ca49b1234262479b80ce08848ea477d8f361df2886c215221947d610291f48f630ed40c9477783320f2c3bb87b103aa47441fa524b865204c2924c03b2251491e031807ea45b16bc9165143833209dc32a9142a48b00fc20c8332895b166425652438262003403e5241806a448c852919aa47f08142d29141a28216fa869c1a10652434a91ed1ab0b7948ee27684aea473068418d85b303d547560d091d4a46f121c91ac7e90f9f20d43e7519b879215b48cd522587964892919c5b306364382918d12709ea03ac23c43e187920f82917c19903a947d60cc859b23e947160cc91db05024712916c7050d8107c603681a1065207c28e7c585239d48ae2cc83f2a45305bc081522781920092912c49107e946960cc91a4a4470f141ab4093812613d2910c56d0b2a487e32a85bc8e671ccc3e7521d8b3246aa8eac5b323a9486e12e8378a20f192c883510d8cae16f2417c5192219203e417880ea43310bc27a52178aee12143495215807e020a40bc827102d484e1298573087a47b2908c3f900fd483e01d8082903718ac3be879b103548360c0812ca41700fc03f52098a52421a3c8c8410f220d9a903c6730d8148160f98084a4070bf48e45201807601fa8ffc47d1ab947be03091eea38701848e185a487d70f441f551fd807601f28fdc5ab0ba5471e27684e909491eae3d5882f00c2471a8fcc03900f947de01c807ea3eb0bf40ea51f389da12928f0c3d1008a47828f8c31d06a947be8df91b90b4b06642d251ed8bba17e28f5c16f016d47a633d86c2a3cf)) (q (ReplayFast.packedGroup 6 0x41b60278f6320da082c8005081809e3d8c1fc83ff256d41b60278f63210240d483681ff2021420602782131ec541b60f9804f1ec6085c8338583220607247f582e9083704dc7e8404f883641b4840804f03e6108c83382012022481603391f8a0db4814027d051210200e420d906d206a013c2cc85a720ce4044211822d236d013e20d906d206a013c8c29066809f420401c841b083e013c1fe904724a311241f3404f88364944033901100c63eec8c6841f0ef61ed402791ad07e94946840803900fe107c20d5081a4a207cc8369035044240448408feb00ba08b4833859b044e40047cb802f049e1f843b687a524aa3eec0e9827725714946953841aa103106c20f8f97010a41b481a81f3044e08b4110900120ce40442b7859b23ea1db43d2918d1f76106c20f908120a146b624684c8a323107c265506da322404495891ad20d947d6017824f225546b620d91ad200215e42bd91f4a35b46b48339191202207f419b841b04564b0c7f5833105fa2cd2836d1ad20ce464480881fd066e49447f5833105fa482c3bc876f20da40041158b34a0db46b48339191202207f420d92ab208e44dc8a9906d1fa20b5495952aba32240440fe8037258a06bc8958fd1059a093c9358f96a4a346b48339191202207f420d905100c24aac7dd92550ef21dbc95d90472586400496280371fa206bc01d80e324a14b1601a82d1035d4b0e211803d04560cca95dd1ad20ce464480881fd083644dc8a9924520da3f4411582d520024ace01981aea55746b4833841b20a2108c8c8901103fa4206030806500fe009c01e803920023e5c127912b0eda1e94897918105f64204908c48d07ed482e02e82fd245d46b68d69050a3eb411c89b906ca35b4644808859b03fa106c03091ad208e44dc20c906d0ad6482c8fa80630f4a3eec3ff85bb0c9e11ac22480d71f2d46b68c8901100c2166c0fe856d07fa46b28c8c41b083e46428e8c3fd00be49fa8c8d1d1043a40048c882d11fa246ee0339200a323464483382152376019c03f51d1a3a2019c9078fd124220b54168906d200200f4952c58d03914846033919120ce085404191bb807e00f482392a5200146468e8806708363b947718423044a46ec2d6920f200246447e8820920da0b5c59451d1883648448e89067084608942d69190a3a3106c9089137208e0b340338215254a474480052a58ada4aa48285211859a019c19b906d2422400417c82090af247f41129067254a4802954c03707fa06bc8749182a54b106c1fc841920a2411c8c18037253f4a94400521180ce474601e821d00f946ee115803d00ce4aba886c76f100216f23bec0370af64afc16887af0e6206ba20dd05d0efa41448dd92a92002106c013803f007600e48238fd11f2e0fec23f824f2565106e3be8065242241743be905125524434833900100ca106c2bd929e8837443483390012376019420d92bb23a2411c07180371fa24afc3d78731035e0b44955807c883744348339001059a106a960c0610b4e469295fc47f07c1106e8dd806500fa01fc112841b2022411c01b81af257b499c3b651d1a376019495e87790f6601f4112901100c2169c8c091d107e94af603290b3257a4a7e94f9046a57b00dc1f0847f02123f4295dc065253f106c03f510da00246ec2cc84010ade443494f90350b7e20043ff876f225e44947e880e324a206bc00083f2a21b009c01f803b0072411c7e88f9708fe093c886529f8ade0194938807f0442404403084010b3246ec03284150eee411c071929ea55341443be905d2552419c01e92712576087480852bb807a10048dd806500c24aec7e880e300fe1ddc20a856d208d4aee01e8599237601948a09047082a01fa954c03d0efa08ac93851bb83e646ec80092a3807a49c28ddc20d03ea082483390112337440c81a510d841a101c959477d8efa41423dbc16f031d1df67f592a31f76015c8cd8f970072417424892a90efa404403391bb0102419c0f9821d0b32100480083f50ade4aea3bec49100ae00e413a85a7221a419c95e87b70efa481492a52bd89220fd41fd92b7a08e16043fe510d8b4e1004100910d07e94aa67f584911f76015c1fc842120ce16641fa87b70efa4aa4808820124a94aa61fc8feb09223eec02b842120ce16641fa87b5100e1ecc8598067082a411c3d38fd123fa07cc89152a3a3363e5c01c806300fa3fac82e81f32552400495b83f92546404411290670ade414402f84910b320fd495dd1a923054a8e1fc805d25524004951822d20ce15bc41a92b988ba41aa95bd19b1f2e018c8fb52038b52480a954c2272545466e7f5905d01ae3eec8cd92a8a56b00f403f52a980c64aa2959c57b22561dcc1f0519ba0ba3fac06b8fbb00c64acc8cd524fa3520fd28cdc3f9249e10848fe9051208e419c7e8805f092200c42cc85c323354ace82e81f307f23fac9599011028240d4113822d2002419c017824f0fc21db49339050a567088495152b18b4e4142957c5ad0b0607bc0f681c920fe071a956c58f03914aae1169034a55301fc01d813b1fa14a9e20f8084a3eb482c8fa80651fd54a963b781aea547050481a52a1807a01f294fd1411fa14a7601b9251035d4a6e2cd820703a54a663c48306a52f169c030929584ee450a949c289252316c486850ff851243fa912c05f244943f62d990fca51f) (q (ReplayFast.packedGroup 6 0x4ec60729034a537014c94d50518ede41429d7c04907d949662b49258a1e301948784fa9a44a46e49054efb9df6085c0ff8fa89df73bec1008f04a75b045408c8ab4a7572c6c1508b42a34316148d053a98dda1c629d3c2d7035d4e9635387aca747111c30b413580d204d23b9c57b0ee5450e03091428ee700dc3b9482980c220a2895c0370af644aa9d0c60d016d454600c91508ee70f7c3b9912aa73f097c11751438b4e450a9cec0f502cd4a2e2c38045251546ae8d59260a73715b41ef53998bc21c1432d864ca17b42f43745397888e439a9c2c043272d485e2be93848e5f1cbc90b53978b12097c0e3539582221ca29c9c03901014e46290817ea71f15a410385bca71b142c1c686e8a71741cc1df53898f221f9a9b9c587007e10549b953878ede20042dd53858cca174a9c1c63d05194b3629092cca667011c999538188ba0a2a9bfc06110693f461068fd0a6fb01541fa537b8bc245229bcc3d10849165e2cb85bea6ef06fc13053758b0e10449b9c44707d1105e20b85d6a1cb10f420583de9027204c87283dea6e305740af818ea687146c9a1481b9036074a9b7c397077d4db603083fd10694dae08a817a814b02940b6536987aa129a846c4fd211a1ba23d0c393060a0efc3c587a0a6cf068c0d0828aa6cb13fc95d5363823e049401253618a321b440aa84ff0f314d7e26584aaa6670bbc999535d848a0a429adc6050bf615929acc6950d2e15929abc5170a3234fa9aac5550a921a7a9a9c4ff26794d4627f933d269f42c4299534d89fe4cf49a5d0b10a694d2686284cc8e8b1d143f953478b161fd41f59345815e05d2274c4ed09d212a29a1c17f26834314299533f907e41c41d2931502fe188c05f8460a477148c91d8460a1771a9408690baa67b0e2404f816ca6770eac1dc8720a673075c147533788de12d424546eb8a0e20e437553358a2242d2999c58d03954cc629184608527192c147c29306d60a3a3efc4fb10661f7a997c237265b4c7c117532b83ae0cc2994d12708f14c9e31d931ca64b327419c8ce8a647075c990d24105194c7e2c181caa63b0edc386531b8b6607aa98cc68d05b94c5e23a80eca5f701ac0f44837a5f620da98ac3a50a421c0a989c52522294c4621b8096a5a703bc969510d8b0a443430d530f81ca04228d9c55523654c3628386e8a61707640f18352a61319ec9285307817e435a982c529222907162c481c48f131cfc3c48304a607075c14653018e0a0cb297fc58d0b121bda375c5f50a0e1baa97ec5070fbd4bee3e8848aa5f3078c8bb52f78c42418a97ac6b50d764bce30385fd0ac94bc61cc8700a5df0e1c34686e68fb71f6c24c52ed8c4a1c0a975c1b3045d4ba63109028a0f341e437352e78b0e0faa972c6a5021a0cc2971c1dd065521164228700a1430e1c85086e6a5c316c40f552df907e1c0a3e9c75f0fa54b7613092db8b12072296cc1b325aa4b5e3768262a5ab06cc17952d38d020bd2968c06b00494b3e30590b4a59b0e94380906f02fd4b2e893869ea5930264963c5eb04c94b163578db8a57703d40b550a1a1420b7295cc36f04c54ade1b58262a53b1abc3805295a52a11023a7c74f02954a563e2875a8fb71f6c423483990721f14221474f8eae1d3a7ecc2610486185a795c10d0d4a0cba78cc1d705153c562c181c480bb1d0c3b3405180a20174030805f1e2901760288f2b00ba3c62028c05100a601547ec51f58af647d2949c03725561dcc8cf525f8b4e074a92ed14b0d3d494607282caa47b01ac949404fa5761174027521f8eda1ffc3f082ad0b79175633085d4a3d7121492f51a5891a0bec92e519b8b1e10443fe50ff80d643fa886c55b0d3d41ae02181c6a0cf0b440d4505d808e4ada828c57b2539411e1bc90358cee0b2a808c1ed20fe07ba800c06d063207ba7f5c0470b1a0bbc0e44fd18ade47d27ddc5e704913e5e2ad854b0d3d3d8e2b785950caa44348fa4ee581c60ba408442558b1e3b92027c04f1ec6095406d8f969dc7163c7714ee588223b8e02583ea883742941ef425584aa419c0278f6308360fe42059047008a494220dd051009e3d8c02a906b04aa419c2ca841b1dc60114823856d247a0954833865520d53b8e0278f631f76023c0278f631dc6411c2248ee523d641740a28fd09dcb10449284ee384aa419c2b6804f1ec601548358595083646ac90f42558836013c7b192bb01b63e5c0479051255e411c12a841d20ba3b8c0a28fd108c647aa771c04f1ec600b481a804300823b8c8008fd10af64afa12ac04f1ec6036c7cb92af208e00b4828903508360954021804120023f442bd8ee3257e4ae2771c043200240d43d487af24ce1cc47f5901084ab013c7b180db1f2e4aec828903520d6167c02a841b04aa4a548084255809e3d8c957904720a240d402a8ee51dc601ac8d290011fd609543b64feb8af6013c7b1802d035e44ac166824b10823f4409b92c523363faa957c58108261ff23fac0490fe91ff602287fca34b087c95745a18b424692961c16f22fd4aee0278f631f7703647dd52b98996417295bc2290b064ace17481c8a5570b4c95552b18afe1742955c579035d42061ff83f2886310c42f4506d857e0cba81ac04f1ec642041ff8045208d106e83692ab20ce013c7b181ff0426082c80890352002440c023841b1fd54aae02782171ec5) (ReplayFast.packedGroup 6 0x45a2948c0672521547e0689166aa3b1894a24906fa0de4c52971c12325c5546e3c3874caa1b0eeca865519a6c64fbaa86d50d2a2f0ad46e15515897e054aa89d18b24e1544611f90c6aa1f0ed483e53b38c0e4ecaa86d501047e542e0c990c7876a431aa84c0ad04c1421625a9084aa0f044c1835505a112540e1b782f0aa030a8463454ff897e367aa7ec06324f9539629183b30d7a5392a7dc3b329611ab6290911a8d531aa435691e78e4e479aa7cc06d247553de98d81e900da12aaa7ac07500ee2d2aa79cf2703f63d82a78c393067a0efaa30d07b20ee03bca3054ef80760bc2a76c52d07725212a75c467010953a61b782f6a9cf1af438754e58c721c3aa71c23f0c161bdc1758262a9c30574a028378a18f18f486354d98a1a5362a6fc0d51e7d53760d98268a9b7183413454d9885e114c2318ee2a9af1bdc9ac94d5848e51b2377c6ef210e4d62a69d087021553460dc82f0a99f06e417c4647876e191c14685b32859521e3529106a90b521ca42942ca99b1bb417c54b18c7252c2a65c71106f91bd630486f4a9930dfc9dd54c794aa4eec6c35423962e030c5364849a84621229f4c36906de4fa2a62d3f7298741bc0be4f2ba7ee3cac0be54c19dc652fe26f84ed08a552f60d2946aa97718ec05e5307a62a4c1c9c854b981324f12a37c64b28dd52de1b482f0a59341d43ab850b25a64f24374836f259152d636d824306f151262909448a967018c040548da91a319aa31c0b328c552c6294870ca9130334a4454af836617ac34093caa95b018c11754ab8a161ba2a54c3a102fd529e83a86e8a44f033c91354a582c20b0483e54a38a160e34a4f816aa8f7032ca3d54a18d7a0cba9a2c1012689508606183a128411e3e3c7883ca93f426483b549da2de00248b6549b8d320bcaa02c2592809526625a8d9ea92f1a6417a549581fe0404012549386de0a32a48c5e104c5523e1b782e304c152360618ae0a91711e427a5489818e0092a43c1f1101601ac8ed5485a47a202c036818aa9070ad41508c66a903370c5fb940d14a951fe1b78375250951f61b782f2a8f70314012547987a61182a3bc7fb05e91cbe39791eaa8eb0bcc17a8047038d51ce19e8bbaa8e317c45ea546f876e4302a36c4350bd151ae1608024a8d341f484982c30ac9519e5e38299186d4f0e1c5850b27865042a32c2a7167d518e2878174a8c31a0417b545f8ea20542a13c6bb284d51760ec80cb051d516e14694510521515e0ae82bf28ad51661dc8192a8af0edc36b86bb0d6a4a16849928506f1515615082a91725514e1548bf6a8a301ac0f7544f855e0aa458052f58c7214a41d992f50e1d513614e8b3ea8970b0c1bc5449818605fa2a6c54d0a921b1aa05d40b05ed511e1bc909304861592a22c1c104d1510e9c5911aa883421c8aa543f803604c2a1ec2af05422c5a33cc6790ac950ee03191daa87314b40c9543780ce07a2a1ac095049150ce15a82a917e950c6131942f85be0de2a16c52d07721c3aa15c16f05ed50a63238564a84f1ad42b25425848610c2a11c739077d508628f817ea83f1d5c9dd541d816609929e3c0c3278d506e0599090a8330ec41bc54178236147c0be530d8bde4c32a0ac1bb0471504e1228f18a823142c99e540f8c620a32a06c7cd0a16426499e540b86de099aa04c2e304cd501e03a8150a80b05bc17853d38c5e18d42b253b3838218de11f82628c6318c431b8564905f1b4441753a787fa4eca7d4c5a71f514e3e2cd938ea11b0e0484652a98af64aa293fc3fd24fd4d1e2c59346a5db0e8c976536b8a2e4f4a92cc59524b14afe2b58596a57715e49d3508180aa420292ac51f26d5105e2c08416a41b0e1495d50678066419a7b1c20d1ec51e5e034920c806b00d495f405980b24952070c15901c111c61e784708da70f3c3cb45df8da6177a39ec1590e791c960ad8724811b056c0464795879a1e523a4c3cd0e911e4e1e68792885b0f3421640a5871202929fbc52127ed4a761cf929ca7930e349e453998b5e4e6292fc06124bd4bbe28192eea39710248e551eb806a47aaa01c06522e94636100918c8fcb017c3f253ef8a564fba9dac58927694ec617393b0a75f162c9d754018a221bca8a3c04b228d4ffe36a815d0dee183c2ff84f508e61592254c3a520e220fc29093f702fa1a9408684a8a7fb0edc32393fb83b6427a9fcc4fb0a69029628480a4a7ef0e9438052d3871a142c3ab907502d64b4c83b53f58a0603dc1c6816aa7e7075c8bb529d8a3a4a729a3c3e50a1e4d1a9f8c50526794eee28493baa7df0ed4068818aa7db146429953eba7ce159436c82c320f94fa616092d0a7cf076c31b909ea7cb1c8c1be53e38a2e13fc2994e0b9c1a382c27a53e1824e495a9efc51f022a05f29eec4b909994f6e28d86d10a6a20bc3f3862320e2459c05f817ea7b310bc8478615215609a42c5804b21d94f5e29993d5a2161c029e9c4b321093c661d78f18a7a314b41dc870aa79f18e405e53cd86de06cc13152d1851a0a4404792d0a7974ae417953c98a1605b29e3c11302f14f160b693c38ebe20f437453c180d645a29dfc6150de94ef639d817ea77702840b653b985e203fc8aa53b7836608e28edc3b923b54ed6021825f0395475610d91d4a76716642b69183005a20043ff90b3225e0f84185c4b526f90c2618583610611)))) (q (q (ReplayFast.packedGroup 6 0x182c21154598a521c34385863f284d514634b86110de150de29083a5057e0cb4aa094238d4a0434a625377814205a2211c29d2acd073e21181cf07521ec2841c0a7012d3e9e1c693ba952f084c10b81ff200d073e21181cf075a5162435c38d20f5073ea868d4308460f0421183ab06d60da44358423074e073c97d81e9286e01b41d383ab21060f0c54b942314da044c7d34a97853a2a5cab48b16839f108c1d5836b06d221ac21183a7039e420e612829d16653f6e979946d0ac9073e21183ab07860e9c7ed84230786550c21183c307560da40e78a97067e01d40898fe529de3cfa7edd42314da2dec96681131fb620747d582ff1f613f6eaa38fda90d706cca934423884654346a145fd874a1484a6193148847108c84185fd069e54b40ae953510d6079c2d68b77047e0d3c9bb815d00ea5142435c34f069207bc00c823f28b6019c3218b7710d60704131865900ea3d841068f26aa6b0f142fe552d831e063421190830bfa0d3c1a487d30b62547aa28cdfd1ec241f410682df1e4d1f4e0af823f200251440f7945b03160064ab8886b09d61784a1845fda1060684211823f0bfa1f4c0d9908903b2063c4cf95288fa717f421183c7210606840c7815d0fa6079483f86d70e324ecc4cf952c8fa7108c2fe90830fa60f1c11f91bd0e322ddc31e916728b601ac2d68ae31a0e0cfc08980751e2e55bca52812aaa5b54d436c86db0ac954ae1598ae0a37b192c88385b328b5432e0b7826090d754ac8a445fd88460f1c84181a1047e37240af818d2a5a06cc8de826310d617f48658718aa5b108c1e390832a5a057c11f86d70c8e41fc808945100da476aa9bc06d27dd420ea9b955f069e55cc211823f0516033c0c7815d047e4ddc8418b76aae70f14aafc423078e557c84f55718012004c0e0826304c2184c05b555f8c9618f438c555d8566371a837c3a520dd420e03a93eb1bfa420aaaacf3104023d82aa0c2bf065554de2119461847e54daa1dc0652875108ea8684231a8551361c69460884751342115505853a31a2a26c34f2abd4fae79881f51e4d4f161c6850b27894ee612d8378a74337f406c8e30a2d74e841305139907e4a72211d50d084624ec49b9139120206cc9dc82bf03ba0bc40ca810122d54ee621181932a1a108c89c890103664ee4aa05139884644e40d9822f03264ee6a82950d126e24ec0ca955d22d706cc8b55139aa1a108c480d44d186d1d86a44927c884737241e384232abe06cc89c93b9057e077496a82f10d02063c0ae953f02de05c407f908904d20ddc8aa85eb239e2404447908712ee0cbc06185150a0604340bd87610dc54ee60d983c7277208e42d6818f02ba4fac96a82f12aaa52d40b782690cca185c23192b0a7d706cc9dc8239031e0dbc9e690890cca02cc0b791a105f14ee60d981a100ce54148688557031e45aea94908906de4ee289ccdc92abe46f40d984230342057c0c6886b140a45ac15f81df25aa52d4178868101de4fac11c95550aca19cc19791c11482049c1348503149617ac99b91390dc54fae1e391bd031a06840af886b03660afc96a81df03ba541403f9571054a294c38a93eb22aa0474197818b0ce6149c360557182be0afca5a818d10d6060419786730aca16148ae82a508d2294a8b5c1b322d6550611c85ad2a8243428b5c1b30342019c948950521a201fc2aa85490aa645ac295956508ce185c8ae516baa0a21ac8b5869925a945ae1b782c122d64222ab7cde9042a37caab6c4dd2ad71384230556980ea0cfc0898f16aacf0acc633554180d65502ab2c42f08c1556e2798460a9730a9414e8b748fa7019caad4423878e557c0d9822f04621f4c211818ea37b06cc1c691bd25aa0bc434080ef20ee426483d51bd8a160e341b793cd211217aca5c47d3aa0a06cc8de92d505e215fc0b780ff211209a434c81a3048219942aa85610fa546f6a8281a506de0b049e690890afa199405980a70c2e15742a987d3804a01e42e8445180ca04aa211d55f036608bca828231078e0634ab2845125aa0bc48de80ef0afe1a046e4807f08461a6433984ab0fa511460af81a506de0dcc16093cd2112199438c852d23b6018c0479157004a11448435565836608bca82823100ca108403f55638b561c3aab0d12122de0992aafcc69053a2ddaaaec06529f9556e8fe91f900fa06fc178955986de0982a82c1b3007600e4a8254f3a9e63cc2aabc5270d8955560e0857f05e5554e74f8edd043237f2aa8c37909e6025aaa7c5b300d607b2a6fd4df1f0d5536031954900f9552e2d586c2aa93002c0694d059a0a3092aa3c521074a3f940be82ff0ed2211c9fb411b8a3e0e9494e811b298534166828ab11a1655161d0951c8fa736cc52a8d9f0a164fd43e993368e9f0e343a7907aaa870cfc80454ef80ca53bc03e4ff7a0123cc41078ff6a9df06fca77554180da49f2a9fc1bf02020bc2a94c0ad2a51346e03b8d1aaa7b0194098553b8b5e46cc36152c9871a4b22a9cd0c71b894dde9bb807caa6f03441455535a6e241faa99c069224141be11f828b213e02fc311906f27214f2e0e093caa48701949215531801a04c2a97c1e505194dde8fc9376aa5b08fc8638718aa571b64a34552982de029ca3582f0aa4f0bc43db9088aa4b004c05b53eb84c60de436c92f28bfb4ecc2fe93eaaa4708e4118952180ce) (ReplayFast.packedGroup 6 0x1b9615f854f111e26acae194748867489cae242579b92095cadf42e58a4a1c3a12bd55f2872095c31e899f039e2fdcaaf83a905ca069416194cf2b650b964cf955f075205748e682f505e6040407f819f2b6e06ecae88245004a0764913828e84af557c31e9439031a267c0e78bf72abe0ea412b81a506de0b0c16082e705ca0a4414695d500d6433cad984330dca463c2c28f831ee204e47bc46e5a5a200e411c85cb0d3110ce1b78291051a01ac16081a5133e17ac2fa8d870a1e4d1421893e90865095ea1c899f039e2fdcaaf83a92b6e534412b80ff02de4ccc37294ad2ba6158c2a88698aba705748e68025048a0de4ae885851c22093c73954ad8bea1dfe2328d868867009412284332ba2162c22946e583b252b414741c785e2565c0e34257a872073c5fb95d505e2069c0cf95972abe0ea40ae91cd0d020e2cae895d304761b943bf8256abab026405181750a1e361aae9d55f28720ea40ae91cd2b2e0bc40cf95d1048a53440e78bf70bea361c287817508ca02e2ae8c15d28960a340ed8564ab9f162430c54cfab9e0dbc1608291244e0404a6755cf82ba53448e682f505e603fc0dd92270aca076c14751cd8db64732ae6c7190dae1c141bc95cb850a0cb28bbc28322ed572632186490ac9571e091811d0049570606893ef2b533eec036828aa8730654a1c949f054e557c1d483c7057e063cad482f505e6011cae08b76ab8b0a3c9ae81e30049570688f93f2ab531a04ad481d727e65704196812724d1570e0eb9436ab834fcc0c09338a87350e4adfd49f2b7b0ab46e1555781a24fbc9ae9362a873557c31e949f054e50e4aaf83a9078e1c549b8818f01a20ea49b38291051e4d741b7837728fa0bd40238b7728ba076c0dd899f004a4a1407180e70316555c33f55bb9b960e7c6835439a93e3724340943914a9512e36c944aab73010402182f8ab5356a45bc55b7839e56d65fb95b3854e2dda7ddc291051616c40f74095812a3eeaa1ec51102ba4cd4a1e85e1017956c6ad78101007205d2ad7d43b00fd4d162879344ab5b47f48fc8174ab571d5c99e55a9a872277a2edc6730bb61a62a50c3b9024e5282ad3c47509e9534608094d0a8e751cc5e355a58a465592ad1c7652b431d440a7559f85ea565c8938698ab3b1c540c9559b8d0203bc99b506bab2e41ac1784f2b8a420e94838883f1e555666a808bf6ab2f0bc42c682f4ab2b1a942575593830a438aac8c4670995519e21b8460a5c70ec49715419857e5062a2ad45528cd563e8389254ab1b1da41b3558b85e61624a3a55898eca1d440a55587897e0f6424384d9087d5616118823900ce4342ac1d449278e342a3e3c7c70885182628686090ded560600d8104aaff0eec0ca557d80d204aaabdc06300f955e6293818aaaef063cabac3ab078d55ce36886cf1b9955c61cd83a31a15557ea4f9501853231a2a70c3ad2961527e0e78bf6a8d316cc3615439a93e50429fec3ad0e2a0f1a480c3a107462b9a3e9c3ad0e2a52c20e7c1cf0daa1f4c480955f02ba1444a7094010dee184430586012a021c841db93fd287251a2a41d483186d55a69889362a9c3557c0ae890103661f4c0e795010c6e1bb4a7087b105c153860e789010366540431b860b047e098436a955f02ba1f4c6a18193076a424ca7082b5133150e6a1c9086aacf14b48434c37986e0a946a055638b52558aa80d5010fa6350aaafc7d30329422e84583beaa5b1414a965525a3f200e4a9250cb830a048c08e94409203432c3e981cf0daa24049b8907f06a95576282837f2a5b03dc0b5552980c6019c14550cb92021f4c0e786d52a5a4dc40ca819320fa424c28890cb05ce0b940ba94e10a56421aa70c6d50a225384300823f2a865294a3d952926b2079c145552d92021f4c3d854e1aa5a5384aa3c36f05ca098aa96c26905de05d2865c5110daa1bdca96836f2a8e432c17c554785c64b62a96c37904b60bcaa1ec6d527a202f429685af29a524063e9943d1201530e17792d984be05d23e9c1cf0fa60d3c0d994c3075208fc1e392d92112098c16186110c2a1bb417c919923b20a44145801f26f5530e0e787d3069e06cc90d92b79b860a94634521b8e2e182c95b83c68fa7073ca61921b078a1f4aa30c6d52862098c27282eb0ded1f4e1d4937105c2063c1d483492a3e51842d887d2a4372ddca96842285c31b542889401266a0bb4170921b02e953f693894fd00f954d616f93b8aa5b530c1a481cf0e2e182c37a93350de20bac134915d007200240f4871727d701d49f5552781ee4cdaa61c1cf0daa530c9b8907f2a4e2ddaa95c10d27dd549e0e794c307520f1c3898717047e1b54a9381a5058654aca96818d2a6a0a242d881ef003201b4ab8818b26f61374aa38262aa6b0ea41e386d5294a08fc8b3945b0aae54d2a96d4c30752073c1e387170e2654ac36a952705860694a52823f031e1444aa1952d0b6207bc00c954704c618449bd554785860704172937b0ded550e0df9508aa5708fc14580d12a5554d6a3d81bf04c2098c0589199299954b611f83a922ce516c2ab9226aa5754ac837955caa4f08fca86d37106f1531638983c6a987073ca6194c50e2e52e458b54c5a986073c58b83c70756063c99a860b2971530e0e794c307565312a77c5b10c99530e0e794c3298b0f1c38b8422a987073c0c783c3266a)) (q (ReplayFast.packedGroup 6 0xa1c04a474f8e9e3722126c39f049a1e423a7c74f13be27c43bf8a5305322814a40c1d7167d1dfe4f894f5290250443af883d25fa1dfaa40d4810e3153d6a9c957497c3075c920932b03023c624f8c9f1039e2ea4ae5875f107a55424efcbe12a02277c5f0cbe117754c663c3879104764fbc068810d051607341824be1839e2ea415d89f1070a572c19d87590f0a4c645f05163873e1abc8b1929c94a70ab452949df93be5204a7a55b58676341aa9cd5392b3152ee38a94baa9031c54a405539869a2fdc1e294f586fa277e0e789df141a53d49e185f508ca329a4efca5513be5202a82c0f505b9277ea08875502aa0e2c3678d072b760aecadf474f8e9e2de44ef850b039e2c9c906875f107a4bbc5b1474fab6a063ca82874f056608fca9c474faa0a063c159874eabb70c7c145474fabb6544452983452a561d3aaedc23f039e330e8638cc2abb3010caebc58303915756838883f1e560dbc98355d381f229023a7c07501ea1d3a16dc1a705b557362c18268a63303ec98c55cb8a164832ae2c3850a0a03ec0b555c3a7de434c59f55c187260efa84bc38d0a161d5c83a9096a60f0e9498355bf8f2256de11d90c6ab671d643af8785107a0b6437481a72abf17ac1315551a5de2f82a9bcfa721324c32a0bc39d282d54c61c6850b0eaa20c484bd3c9212e1ba2a85c23f076a5702a7fc0e9059553d60e78a0d1752503466152ad80964ab2a67c7590f0a0b62a5cd03501d24fbaa29c57f0d3550ee1d483c6a86f073c6649545198550a61328263254b010c9525193a972108c58b50c9841a082c79b493b8086010417842579a0e372c3578db2839f073c49d8257135524de1da90c88f6350ec11a46418c8250a232dd4392a6202e212bd5b70f62533c0ae82570daa557c49d8193076a424c28881cf2326182437b86050bf6196ca2e9453286e05d408080ff126e1584a6b543782ba05bca1b5453876a05741b782c1052257440089452a86f0de417b8245037202e28c9c93b04ae557cadb94cf02ba1b540c985110d2a1a5ca6b488f8b9e08e23d8c1cf2abe095c49d94cf032656dc3d8815d0daa0ed48499401266a144434a869701a214ac84395c9286e178c30d47b1a8021a5c34a93350dea223c0ae86d5076a424c288935b0c62076c2e387b1051e05d48c9916d037208caa6bc52b210e51fa2f1c5e308c1533e49d8194a8ff0ed48638b3f03b651faa4fd58b0ded51ce88f81c6a8cb0bd402382f2927724ecadf5457807608baa29c189210e51eaa27cdc3055a2fda835c16f20d550e60098009017150de2959564a8671c4c1be542b8dee1a5c34a95c9051a076ca6b43eb885e118c1f590aaa72314841d2817ca6030e949c8493baabe0ea412b871712760f1a97cc46729e9463e0e3803d05e142e6a7f8d64a0f3462c8944d85877e41cc3564d1b840a3cc25e3c10d02f526662fa8d848f1f14b4068864b2ac90c2612280a92389095e0e7825706120d241a590b8861341e418481cf135601dc3c782a908ce2f3a3c7c9ab08ce346a184d079039e266483c819304ae463c38e8723066e557c31d942d0d4a073c23293ef167e04340e69453178e337469283090f1e4bf259fc0d1167d463e12b907906aa064c0ca955f039e26ac0688465218e18f4147836f048e0884111821b1e0e19b406b861f1df21614a1550b9a89e51945e350799276095a6a0c623017e0a3a59fc63d051d24ee1a795b691b3156c2a986c6886717d49e14257a872095c46c8432926f0094a3d82452aa1237609192f891b30afcaaf81cf126e0aa4a27819311ba23649f994d11a8124de15f8bc7127624dc1538b3f27e653440c98d41a5c6060408e9413004910ce2198257039e26aea198bc7055a3502219c43306de095ca85955e934b16cc363443384ae073c219899997f20aa46a24433aabe18f412b843328720574aaf81cf1332064c4d585610a9e155c4d288dc9333095c0e7868113320aa46a1484990921c0a4d5c2f3033e0bd407f81012abe51ec9ae828f2a6e00924d2c9a5239a15941548936934b0aa449d47b1a95a04043d84999978e51cc5dd8be107260e042819079077d223e49d82a911b91ec607f947b26ba0a3c0f380248867095c3d8955e84af50e40ae955f039e0ea41e38257057e10cc4d089a513321c6436b8379048a3de444789ab292a0bd27bcc7052b9526ae4d289aa933310cca1c955f07520f1c12b818d15ca073c5fc83bb21723734a1b81d7054e2de2372c245262110ceaaf94390752057412b82bf078e073c7bc82f505e6040407f819f08661c6436b8379048a1b9401281e32602223a372c8dd055a2662219c2bf05e6067c17a80ff0202557c1d483c7031a073c9fe86e5293e10cc32f95b303ae4fcc0dd832d046e18c435b940288670afc179819f08653de612b82bf2abe0ea4a1c83c702ba3de4ae6955f287205741d482571ef2463c1e3865f0d32527caaf858d2b66075c118518f857e19ccae5944a9ef3095caaf83a928720f1c0e78f79231e1c644d5d4ad057e441ca2b9597020226aa7bcd55f075252b48c78f78a95b068c0d0828ca31f15842a786989ef350e49fe955f04ae0ea40c68681293e0e2c15f955f039e26ac08094d105e2010c0ba84f70dce20c41538b7b1e5629b24d5c2bf086603fcacb81c70d32075c339832c911f078c97c8069051d) (q (ReplayFast.packedGroup 6 0xe48ab4287850e1d3c1be8422ab33006c00a80d28cf3421c33c84f4ab13454400f80d2a63b149498e558381d255ce33d82ca93e3044c4f8474f9b861d3c1598b76aa2f01b4867550782ea3fac130544987465122a80c0f52ba553d61d795d497eb2fd48fe54c7820e3dcaa46c03b17e951c6ac4817c83871a8c0e1803d1de91d3e0f995170e9d4c661da9318a89f011c13054378776064aa11c12727dd503e092806ea56f0e04374523da87247da7d1c52702ba1d840b7876788ea03b41b984f48e9f1d3c3b38d42958703e499b4767839e331414395bb031a1d9ca0093350b0a182cacc943b066e1b540ae83a915c634145618d069b8f1d943c58c369587044c15d815721262fdc6e5899f07061b4435687630eca1cfc3c5823b060a0de40e68677281d1d9e14381cf0ece3314add818d075250ec19b8ae31a0a2b0c6838dcb02260aec35687650f160c140e6863d213d34161ce83a51a152b0eadd818d075250ec19b8ae31a0e372c08982bb02ae55cc35687630eca1e2c18281cd17ee0e0c39f823b27051d9eab98287031a56ec0e794f50ece0cdc6348cc515c6055cac187630eca1e2c68382bb02260c1415d8dc9070e09b439f4767ab7653d40e7818d18d23314ada876715c6560c3b287510f16341c15d8113060a0734333823700e2052c07c8d9e8ecf0f1c1b595bb031a54045fb81cf18d23314ada94f504ca098c04c816f1a0a173c1158ac30186560c3b387431aca01dc06e4ac3958601dc79f4d05a9ea19b457180c32b061d9c3a180dd00e208dc91e85b121a23e7403681371f45319e306941c986f0aec19d950697eb005408447698a921624ac2474f8e9e1da40c98287266a500436a81cf289e1804add92b70b0a05741d4823f2126531c1bc86770aca076cae4909e85bb0cec16e4769850e06346a1474f850e1d3c3b4819295c30ebc0eb83a50a424fcca11832c8ed30a1ca278dc9039e1da41d483c71b8633146e58387047e2b8c837907b043620c4130930d0166361a3b4d5bb17ea34143b482bb067638641528c528ed32fd4add8d0505760e1ca7a86cf1b8e319ca468ae12602055c3b187690e7e211c138931497eb073c5529437182526ae3b187650e7e1e2c13683048e9f073c0c68c8d135630dc11f8d4501a23c643a749ab831a26aa3a7c74f19ba0aec70c8d2c933326646c48bf90be637124ccc9990bde51c24ccc99917e957ce0da95f2a98f531c1bc560381d613d2b00c1b7046157fe035916eabfb162430b55f5803a005c06952f9876614a4afa863f0e1d244e3008611284d0a1e0ca818f050e4be4a378912a5f34be40c755fb86760c1aafcc4c509425772afbc5eb04d1134607a838502aa533c16c84d10e8d42a6854920ca99f0e1407a94cf241957d62948565284e19143875537871a54daaf9c0b104c1570633e84750595244e6e5891316ed0ce619c95c0abe31854a14908eabdf182ca1486f09b0b0e946c255bd858e0cb2ab4c1d7075e41baa98c1d7075e427a424c39910911e8615d83390f41244e4898194aa331b641648378a98f158401182caa60f006c00680b6a143006c05b49139226063a83dd071107e4c1a489c91314a93866346850301f24282489c1cf198a073c14395bd122638641c294c7050e56f4489815f075208fc36a83792bd20ae43aa95b5070a05541d486d11a0e0e7c98c4e1982be0ea411f86d506f2426c8478cc38cee1a7a489c23f039e244c70c8cc7194e0e347d3875f107a4c346614e19922605541d486d1070a38643aa95e92b6a341c1cf82bb263138661c293bb20f63622489c23f039e38646638917122654c441f95e92a3231fc130929d036a32e49f780d12ad1546605580b11226245caf48c7f253a546465c4e1988ca3862af6c6230dfd386611f87192b7656d468382bb01ea38646e455eb86760b62af4c23f01a23c62aded5bd031d579e22e866cabcb0e1c9865099ab8a426497755e38686422c90655e1833e068411855dd88ba49f2aded2f9032956ce1d58353078d4be65bb92f9039e331297cca55050e577497c95b518d256f41e283852b66182c85a86f109ee1a0407a920d0eb21e1416e82bb1a0d577e0da80b104d156f663483ab2b7a0f1aaeed2f918d256ecadec7172b670a946e152f9839e331497c8a54aad700e405b55058a9219328b1c11922c54e76162832ea5f33724285920d0ebe20f49778d9ea0f703d483d4e19870a142cad9907a850f2fdc0ca82871c321c5cade4e1994aa063c1439599039e56f437a80bb198a50ec04f8389273a1d643c292f91c320d8419b852b01a218f4ab586812a0955aeab586f2a5f30e2404f939d0eb21d4419b80f527de043497c814a9c33027c70c8389013e4e743ac87510eaa56eca1d833702aa4fbc863810d04761e4415d846719ca03d403b814aab7f42a40b354e78766539aaddc3a72b430d341e342db8d020b6aabac043045d55c638893ceaaa320fc97655398ce64d5436147478f0a1d1aa7ad571184a0e7c636475d8eba059aa49c1d71e320a3c7bcc36f1ef14c861d781d7069a524c3b4884727ee4c5435286232641524e1a683a50a424c040be80bf021a294e4ef8f18940b05ec086932b27e61c14a4949f1873a1e1c838830502f2073405f828a93bf0dbc9f94287850e063a3bfd5a10eb11d3e19d834319b90a1e3a78194812b) (ReplayFast.packedGroup 6 0x58dc08684ab094e16cc277960b03dd299626687e920ea2a5c15f90cf28b616cc2558a652047408c10982151ea9408e79a821720452a5e835837914e7383406d8df0838f526c265828d06de0ddc835948502ea510426f84a52c5a13343f49075293647c4265828d06de0ddca3a9485038e0bd4539934714ca2a5c796548582e2421ca4a4a738202462ca2084aa94cb563c5328a7325fa29aaa3ad49b2a820cb40869441290a5252a1ad1f1099650d461783e7200a52ac79bc4cd1e6e1f9a802c06b03da4bec2a482bf0d3251d279bc0bf200a3cdc9eb8519267e29c279bc2151e6d52aea55961cac7f171c868563b8e2e58ea9b6c57f0b060bca994c7d926da119c265846508b619a43358457069e1c741a5819503260604288932901a2033437b84ab05d645a4119536d878a58ea796cf2d1eb23d247a1936d1ea952ae14e82a729554ca638e85112652003407f963eac9f13f427c8d32908b1abc69d430d908a0c32b26c4bd1491366e25e84b91b3528c627f84fb09f228c2b0cc04b2c314f5e58f949714e94b3628c93d7259a592e1d1839f15195926068818eac8f003c0088af7a6b21bda532caf7160e2bfc08d8a64ac8b522cacf56438a324f5ab20ca971e6e080410a8f289e6f2a5c79781fd1e6d522e16083730586522ab1fd16d02e958f6a5e82f505e6067ca4a563b8326034457c4ff39fe63cb40fa8f229fe7082c0ff8ff2a653057438e963b0a224ca437b558f8a364d0c29983a5073a1f9cac78d02ac77057438e86c90a2213d2b1cc1f1094958a60cf9628ac6f146c39d817aac6b29fc56e85f5159158ce28d934102f558c649d80b6ac5f13f427f84fb147558b625c84c11ac530be005800901a52ce659c82af053a30ba59ccb0f05422ce2523c4fd09fe13e45234a279a522f2c0528a26ac570d5417c5629834208bab13c3a1186158962c383e4ab7b0cdc1df501d87661ad4ade5005a04e405c802901d20464db62b6936ca18b43140be56238a364d040be5621807a52ca939c6d7057e49cab0fc18101d958762608b4eac37162c34c5619808a0124a0556178aca52b4ac454e98b0615fc8ae826904c60104a744d5d897a13046ae561580d201acaa047d98fb21c540ca561389fa13ec5674af9a8ce2be2b08c4fd09f634aab07cbf108de2f9aadac15d28d7424ca358378ab631f2c29a4b8b847206e423084e1088a05d257ccb8b053a0a6457c4b8b97160a9c586500b84f609d4805549b833e0694a4d559d897a2b4aa4dc5630aa2526aa1ac15d0ab650d4a2555979a6212ec68e54d3897a34c2a55c4c11719525e1d09342a90b1f9c3f4907120ea51fc28d817aa8ff221c43e92fd113547c627e84fb09f235e287ac175004a137c07647d98fb2567246cc4ed08c11f663ec88d921ea47c438a94ab0a520ee4a37948525d651bc9d5545d9f5a036479a544185ea19cc3f851f18a520ee4a3794850e2a0d540d994ab0cd608ca87ac8d90fb21b5c0ae83b9212618e4a1687110a520afc35a90f506f20334a2091f10fe151063ec946f0e2a0d2c9d5d3ab18720a745a151f182ba03fc0b89440a39f1f2c26648d98fb218e4a168101037e02b4130836f05ee473c13447d98dae05741dc90930c7250b438a8529292e03449f794790fb2534c87a854d11b214a431c80d128f24fbca1683b90dae2cfcae182910ff651fc1b7867305e9475625c84bd1b3123669f791f128fe2cfca2e82c30ce647543fd82f68fb314a431c949701a24fbc3c787d9285a1c4400680090202236409884670942118427081752b6201141548be517b22f4425e807707b23d0a46cc2bf0d6a0c7446c50f58c7214a4a3c90f4a92f519c3ec53ab855e4eaa207c4c100ee103aa33c2a105522e5a3ecc6d702ba0ee48498639285a1c4429487d9057e1ad41bc95b501a24fbc1229479063a2364ae350f5a3b6519cae348d982021fc6acb94968fb318e4a1686d702ba0ee484987110e2a14a4ada878f01a24fbca3c87f1066e43d4a69854d11b250fc32d861f098a575438a87d9179634a405185f51f191fc629486392b6a0344a3c93ef0f1e1b5c0ae83b921261c543f890f529a650fc32d94ab098a48ccaeac4b91a7548ce7d68f3501aa3e0287ac0d10c7250b4294810108ce1184270866b02ea56c4ae1804304711fc629486392b6a0344a3c93ef0dae05741dc9093285a1c541aa8291048a2cfca2e91d50fe2555c012923321e91fc631c87152b6a1e3c0688355285a2cfc3cd85b328ba47541dc8291048e0dbc36b815d212614a408082f70d021fc4230804d084e02643ec8bcb0dd634a2adac7152b4330e414c8bcaa9a7519c9b1543f802650faa55c4672b5d1bae2fa838b0dd509f61d0815704f9520e0af95d50315464e0f28649051d1d3e1c6875720ea4f24a5580992bed09f683887870f2205e413e8304861f0de4187828a850f1d3c143837d2325371e0ae94d2850f5684143874f06fa14a4a4183ad078e1c2c1a786a51b8d56863a783b32b4256d2a69c51129a5371e6628ae318d2341c1d08dc7278d58361ce8dc6ac17436c1905609869a0d3c1655589abea56242b2554980c6552403f56078b1a1a82b02c58903955756ac18378826b566409a55d3ab3255f2a84c1b52a110a1e3a78287031a56d61be9482a87b0ee40ae86d7212650f2ac1c3232b05537ea6f8fb08847))))) (q (q (q (ReplayFast.packedGroup 6 0x53dc25286a51e5a036479b4815825e20547ae48d982ba23643f84815a0460bd415f81eb158a164c8028f43102a3d527aed5411ed23cb27abc523094d2366a02944a89cf139c46c4c41a18a14d2562cac51882030cac74c1d8cc630727a4c3a5105d307660e846709531f6478180732b3a031c8ea852308ca146c0c9871723e214d43f388d909513c0e2608d6e983b2c14233846514ca19ac3348073018e1f640c9937107861c5ca4d91f11eae08dc11c941503723bdc00d9439088a02e4230801f01224d74275852328da512c1bc812d0aca0afc2d98f691eb23d0c7aa8f5d1e923c0c78d827b07fa30727b4d00501b2563c5624f57a3e2063c7b48ef720d650e41b7829103d23d5a7b4c2bf20d63bda7abc18f20460a3ca2e8ef702de3d5c8058b1a9eaf3e2409c8f9e9def3bdc78180db1ed13d3e86984a49e9b01cc0c94b3989f613e45aa4b05a4ee01ce3318072902b15b41fe85bb1e9a3d3c78087ff0bba20549404835a3524202377d61907cd1bae2b282431fb503b617492d880e7119c2658467018e14ac23286eb02be03b438b83ab22ce0f1493e8a65031a144c23084f3086e19a43358b05276e3d5c1348265037e0dbc88f90cb0fe215540f5883500e63cb2076c467018e119437580ed14ca19ac9db95111eae2ce41f2d00521c503b637587d90e3a182c3648467018e14ac232947902be0cdc230842709c210d421b866b0dee538c7bf869705d61bbc1f2826306d649f4086819501da4d8c865962d0d8a13342da87e70fd21fcc0e687870e72412c863c4fb09f235da825d04b0a3258b48638d1d2222438e7a194351ea9431e368839905420efc1ad835d060a1e64610846f1845412e63b82a11aa13bde06b80d91ded1bae33486ea9f1756c44234b8da7aa14d25c5d2df0fcd2be628c92f09157434c92b931a8dd72e34295815f018e1f6423286630cd651e43759629046e08e40dc88ab0e2e0eac93e818d0a26447c57c90c72aae0dbc8ea9645099a109c3f490750eae47c45c58c0513ea4b4cb07936097174cf47c54af9a4fa01b4295947902be11842798435086e0924a3548ab8dd62e3406387d9032a1c7433582390cc614ac28886f705de2e2a375c465171a119c33586630a56057c0638af90e2e0eac8f8927d031a144c26588ab2b86431c1b7837728e6519482591d5099a1fa481187570dd5412e29589d9a3e61182375c68121c6109c581933d13b2279405186ea9157132c7ab88aa95f3198c5c681950fb21c74364852b02be031c2888af9218e0a3c9f783b526ce0dbc122806d290a41ac0ba4f57ac3a4754b2093e129ed2e361e28b8c8ddf1bbc37b4b8d832a1f64295818d0e3a144437b82eb0d2a1a5c0af86c9210e2e3432f86350c5e1bbc8a481a3046622941aa4b8d818e14ac232815f0fb2063438e86c90a221bdc34b869505da0bac0ba94390cd6119c3fe84cb003611842768435086e1114b23904b06aa08cca6b9169094a4754098919301b23d647ab8f431eaa3c8c7a4827b04a20ff45c651939f4a3c0c09b8f9ea097464c12488a48037006c00680b8818f198c0634f7f833e3dfa820c5110ded40ee1cc882e9f1358dc5384f37a59a4f5a455c4cd0fd21d5c83a88aa960b02dc0df92b912752bee1d28b1e94e701dc0a848ab915629cc57d8b051f4e274a539ca731f1522ae153829d172d22960af941888ef55bc10982171d29071e45582a1114903b608080ad0099031e23280c708ce03b41e28a6507861c5c8f881c70fb2132c9b8818f08b619a4335845708ee033c064823f27664244aa1944b0d3246640b9963d05ea0dcc8434477aac201ac11b903b1e6d031e0e380ed0e2e0f14a4d846702be14ac06380cd031a144c265866908ae410413481bf1f1258b423b5041a33202dcadc95472b3d40eeb20961ca00b40ec82083ff209503b607681929eff068c13140ed819a031c068852b02be119c0e387d90e3a182c36480bf032a061c0c0851121261bdc8438f7f292a551c04c80ad291203b423a962d099a1fb43a19004a8eb40ec7a1943587fa3d2281dc405081640ea802c0dd200a0a84888532989f613e4690511180ee347287ac4fb09f23112802c0771881261e27e84f9130d3e3ea4a94bd21e93e2e51c92fd14bd29ce14c8b1d08662c420e3d32908ce1f64232845b0cd219ac0e39629046e08e403581b922da4dc453987171eff1b540ca81930a22031ca42817494e708e40dc962908ae116c265871d1efe29cc8ea8f8988b60f0c0c781810e564da43b04a73847206e48b6823700d658a423bc51326e2132c0c780c714e613d48438025297a039c23b87f09eff1c748f8823704724dc40dd84cb017e0f0c0c690db289651b47bf91d52b3a58dc08684ab26d216ccb0b4f7f846e01ac11c81b922da4dc486d944b037658a405f84cd0fd241d4539837905c63dfc15f90cf2ba24da4ac7947e9eff02fcac481df0b66574c255958f1eba3e247bf4f5d89563d5c78d8f5d1e92124cb1a4f8981b6050c7b74f7f9e6a2a5e06d8f80838f115c335866908b6119499484670fb258ec53284cb0e3a0f0c0e3818f0176034406681811efe52ac54b4f7f83da15548024a9780a220d2532d0e707ca44442c582f8906b3cb406d8f8f1f163e347c48f7f0ad2102c41a41c7a3e24dc426580bf031a50d406780c9038e436c53291d52b3a) (ReplayFast.packedGroup 6 0x1461b9836d065600040f984eb09de08dc0e88e610b26171c2d484af00a2482c779405180a20db41b9832b0e360fdc1bb836d051a39fc75f85a585fe484a1fbc37706da0a3436b83f71c9e3a1c18084931852340c3128cfe87ef169417f877b0f6a0fdc9098e5c8e370ddc1b6828d06e60cac73d8e511d223a6418184930e35458675a83ff1bf939860cf837306da0cac00082370b06074436d86d92702159411b837306da0cac8b08e61286a50e46fd8ec307fe3acaa1cc92b05fe0c0c72854359bce39fc1ff8e7ca2c30dcc1b6832b03e60fe42e7916124163a34779939985fe24aa905c6d50dae1c628b0ce7b1ca23a443f78e9c9cc313ac27784af06e60db419586d7124a25444ae86af1d3a3a2c17e8e6083a7074c6f88eb907fe3aa20e9c1d31bd6100c75141d387f610246f741d18db21b5caa5400183e60874113800103a2074c8b0920aa48f3a4c2008e90a2c30fe4771837306da0cac8b083fd1ca639f474782fd1cfa0ddc36c836d0dae42541468eaf242709dc6145161a3de0dcc1b6832b1d2239fc72a8ea324da15b43d287ff0b761b6432a8ec722c23afa905c1d303a2000427584ef095e482c1fc84c8a4170fe47718e268e3709dc61143e98daa1b5c38d83e923872ff463782971a9138b6364866c83a7074c0004e279c4e0ff42008ea89c4f3ae42038ea2951b3b8c75143e98caa3bb20e8c00103a2074e1fc803d22510746115821d1d06089c74a8e5905fa0db41bb81f3007a00041fc8ebb06e60cac3f192470516388c13a84eb03162a343bd87b50b4e018490940018456000475d80010456470c10e92671d0500068e1912f0f4a089c0f9800103a2074c8a78e5483a7166c905914f1d21074610e8001238644bc72791ef1cfe017c1f94001843a47bc0f991c30f4a00040e8918d03a648bc13583e9225e07cc3d285a1245e0bec0e9826b231a13cc36c84eb09c61b5c2778e2d0d9616bc40e8e269c5b12341fa881d1c410fa617d822707d2207470f43e983e6470c3d285a5103a38b20e8c001043a470c89783f31cfd00069cc800103e6087411391c307d2200485987a528720184a1a946d03a209dc22e8ebe83a307cc0e882fb103951b61bb86d906da1b5c135828d03a216bc17d93810d963a8c2508eb90f4e467c71e90dd1d8150e610e91c3225e0ddc1b69439051a39fc02d845d1c39517625086c0a87339fc02d8e1d287220629ccc21d044e470c89787a5273250d473f805b1c3950d68c680611c414e66a1a81f3273209aca2e806103a20bfc761545d86e60db41968e7f030204bca1cc48d22614e661b9836d273150d674880611cf54e66196881ca3871ffc113821d045607cc1f48e951d063aec8e1822b043a07cc11387ff07d23a0c75d914304563b6c75d821d1d0607cc36c86d704ee3b5c8af82fb21294e0636d86d9033e0f442c785649d0b20b49308ee087d30ddc1b6943907d24e048f78e851d2239ec22e91191c3d47be2cc859b1cfd3a1636d86d7105a3a142d7864d0c9e45e475693991d693a16930882d0dae3a148f7804f1dde464c77951ef85fe4f5c2b6915f1d453a1673f93e91cf90fa601e86db0db2067c1e8858f0aca164c2d783e91cf620b49b98e8487d30fa4a1a882d28ba47bca35d3731d7951769b9804ea86b3a742cb856928690fa61f48e931d3a44dc95f8e9a87d320b49309419083244dc1f484471dc150e6a1c91011d7d50e62cc91011d3220b49308edf1dd21b5c8c98eeca86b4dcc74b5419a6e63b2a714d4191c4238749bf8e28a83344bc3d2918d1d0e472473f540b9d763aac1ff8df2a80b15b42b58eb08103019c01e821d01014ffe2f78f68a7d315b41fe9182a7b716a42d88232a4a30b8c92853d78b3616fa1fbc05f09260fda9eac36f2bb54f2e07b877f2a594ea6312882ea727030c9b35377871617c47b453678a3613f49de44b381ee21ac85884b2a6cb044c88d833b2b454d3e016857307c14cfe20f9392a54b0bac9524fa983ee3ea28a6d14d267e3d4a09ac18102693fde7fb820303ee3c9a99fd03f081241328a6d14d1ebe0ffc821514d87f6100c7a348138b4e45323fcc43d0062204c3fc52f1a25e0fda0d8c037036112ce25993e2a41f019c90752df8a323e2e7c592f0a217146c29a910b27ed2e3628c8b8ca5b30dac1e352d1a69e05a2399c4f90a2e1ccc99b52cd82260e74b1152bb8366502a8b1c2bb22c50b0e16195c927d14ae638b86f4886317fc21852818e26447241bd2ef0d1a20da93bc38502d522aeaa788aaa4af0e8cb2140ed82ba54d427180ec96d313e427e8b68a3e70d345f051af8a124dda860c3b52181464e33493a8a22300cc95d50c5870a4d92372c0c90dc942f632194d48eef01843bb504b874a4f6a805c51127fd3f6ea5692d09f13148499f4f6989fa42f260dc39f183530761bf8c1c9ebb0584a8c4f4d8afe4f2a5c5c519171614ca79bc4b917dd253627e84ff10ed12de25b8951096625324b9c381294d12de25b84bb12e53cb60d091ae983b422c0b64b058a32146c28b8ade958b030ca4b4a65872e4f7a40ac75727920264132836f25a512a606194a8818f301c7d389f880e75644039818f0fb2031c0398c1d08ca119c334866b160a3d3438b83c30cc6459c3278a6523e212a440a88d982de3bda40ad02309ce55b49db817511b20afcaa388150a46)) (q (ReplayFast.packedGroup 6 0x166436d86d50c9e195c6fa85890c2e038421c8deb214e48aa09ad18327d214ec2b380e11bd502360dc8051043e00040888df30b32086c6f481f30dae02343da8807105a49846fa8df9232637f2046c19f0db21b6c046800100a2044410f8df3037209546f581bb1bc615b41f481350aca008c915805b0f2e377a09ac1db03be16c46fb91c9026a377a1f4c1f3091a0fba0ddc1b900a2087c00081111be6017c915408d80a2087c00081111be609546f581b90b32086c6f481f30a9216242c681bd037637e47428801216647ac6f083e90119000e2f680030f590fa602f91711bc506e6028821f000204446f983f9242504460888051043e086c74a80db01b2050c09e8e0f1c46390472c81810f6d044602881f30db61b642cc840502220f442c791492a321b6c36a91b10a76193c88093a31dbd0446202859900a2086c0f9811107d23a3c74d8429037206cc22491790c9e529a224c02d100242cc9cd843901b60364703916d1c3d0fa602a81f324fe0fa2215c4a100a510a62c686d90daa1a821f4c1111d62050c09e8e3b21ba394a15ec6d90dae16cc19486ca822307cc202859900aa46aa029c6d90dae16cc3604051800207cc8d280531bce0af473e840b23de044440090b300a1044636a86d722f2193c38c8e8c80a3014c8d280011bce0af473e840b00a250d40888e88871f011c7724111a3d638dc174810702de044215ec0530002379c15e8e8101b603647028e1d08924664a7142bd8b1e10443fe811181b63812046c00103e64e0493f8dea80a74694000805300a207cc2cd808d0ffe1e948c68ddf057a44bc0888dfb232e378c6f78061242246e2183c3fd23d50af68c08dee8223044417d831d230e378a088c6d90dae42546f792c11bed038636d86d50c9e195c9d18df4811b014c000808d1bd6163c8d2859b03e61b6c36a80e1236214ec6fa864f274503860298001011a37ac02891a50b3607cc1fc80e10b7615aca1a8df881c3195c9cb8df4811b000402991a503e64fa46f74053a34a0234070840500a612b2070c08d0f4a1ffc8d2805103e604440709435280a4f5c2068eb884db15b420591d281c309b49cc80e084db166c136939707f216fa136cee307f2496c75e4111811a1e943ff91a50b3601440f994350222012c07093751d7a056632b85ba822302343d287ff0ef242cc8d286db0daa132c1fc8ea301b6496c016939b1c123af421c858904be187a046d1a500a208a4046840d0816101475c8111037206cc1a78ea3253609ac9ba918d02b2117471041599c5a0fa2088cea3228e012c1bb919a81c315ac760408d80a250d40f98053234a43bc8c6859b245e0bec94d826b28f203840468e2b1d8220748728e5e81c343bc3ff92671d45023602981f300a246948779479100e036c40090b3101e2014a02929b04da46342cd922f0736066419b86cd079200b49cd91d323d6120c23d919f02b20a941508299011a1eb415e866f0d061a1c2fb80e108561ca4088873d25310386392844306ce1f241c7875f02d102360f98051234a43bca3c802d100242cc8cf8053280a474c23d848323d64e6c1e480db103e4a6c13685a1231a166c9178199066e150421485df0e4a17ac2f6878d0d220aec1839197029e1d3404680e10e510c1e0d391a5253607cc028826d066e166c029922f07360aec2688299186e0c1c086811906ee13cc1b684e30daa067c60189bd14be2bbc6df81b51f460992392c7530e4a4e540a745df88521f1c2ef5479a80a07cc9eb54358db21b5499253998b1e1b6436a82eb0d414c961759606a4b7195c9c750efa702012c87751df878a1b228dcc2fb23bd46968dc805104523a0c0f98ebb252e44648d28ed6a373014411480010b49466e8cd937504c901460008051046d469622e8e22a2b705147204dd98db21b5c36086c3091a0bec39645a587f250d2028d48500020db41b980510b8e16ac2e4832d0b4a482c1e38ce9067a3472492d3251a391696771920b03a745847634051833e160c2d2948500a2000436d86d9270215940e9892507f21744495c66b1d8d249636c86d7124a1b0425094aa924b39fc1b68373065a3b0c17f89250292107475c41d383a60ffc4958dd906e60db4196939922b6173c4ac515ba4163a326ecc1f31d1625642e79479252e3baa495c1d307fe07cc36c86d70d821b0c24684a105f65354396d15b1025074e0f986d90dae39f42d3872d1d661b04361848d09420bec0e9918123724df2396ce7d06da0dcc35282ff065a24aa2d2d25b290a01440008df30b0616949c0872c8b4b379c1bb836d06e616ac2d4832d1bf60a342d28df68e5b37bc6f386d90dae1cb46fd8dd928ba074a6ecc5a700c207cc36c86d70d824694361472d9bde379c0f982ff22be0fe42e8815b8cd637f20acc15902b637640cc872caa33101402a921ca9c7051471b54d78db21b5434c54d582923a02a55c1491d7152a60a18e3ca90b5214747938124b63a542e394a7a4163a7aa42c001046e00046f48e9107fe39ec0f994850b52529aa42ce7b03e65214a53d2971d3152160f994790cbe3a7aa3cc6db0dae19341359142a4b700042db8236a1cb166c02987ff0f4a44bc92d9180805300a42b490e4a8db04f472c5439880a102c75154359dc6502a909c3fd1dc637aa730c5690ca216ea38dc13d1be50fde76484051be1) (q (ReplayFast.packedGroup 6 0x17560dc9179100215b400086d90d9a1b5436b83731bae37d43fc81c71bba37e4021858d1fd61fc40e445c58b46193c41a91788b4b00042d286690cc63b7c72e81d31bee00a40a18e13238239122d2c0011dda398c74681d321fe4e822cdce8f0b363ad22d0c41f0101166e0278eab1d52056c2d183cb0372000436b86690cc63ab475785690bba20b410a88010ffe44bc3f28e5303a637ac9be88bb274a2e120e3c5dd0cde1eb40cd819d118a22dc46086fd038d15061ee8e4e8a770cb4101912c89a30184415415ba416056a256c03d1d5215b42d181b9010e3b3c2dc88010ffe42cc89783070fca38fc7728e5683a700f420f833282b7056c2d1804f03723b747768eb50ada074c77386570b721ffc897845d2456016c71844839bfa081c74641d380024e1470d80d708ba38c20adc1d30caa013c0ad854903a6482c76981b90002120ca1a8d6916fa107caa944838b46013c0dc8001280a35a45be85b9083e2004aa990b3083610a2224c0f91c8d10a67788eb5060e392a20dc04725650f7601e841f236d074e027842882b7013c36d86d9033e056c0e9856522a20f7420d8429a4163b7220dd4350002013c20d801107d10f760cf86d90db615948a8804f07ba19544d8441b88ee195445c43dd800200440e482cd03723aac76c866f0e5e390417483e91be60f7476a938501b6383a1f4c41f01050f7600080710ca611dc45c41d38b12074c329804f0caa3b520e9c04f0b1a16242b385a3037200040e98ed51d5a3b842dc88010ffe42cc89783070fca47247218e5b1c4a038c0348797254212349be8df483a71774027858d0ace168c1e581b924161b544d68dcf1b4a3b74778868323cd071e36f86e1271214ba0adc5a30d4a013c1e581b909d613bc7648ea9094a15b40ad85890b1a3b2c76786510bba19bc2dc8801135a1eb20adc56d0372000436d84f30db213ac27186d50dae13bc0cf856502b63b2c9c286171c1610e4018865524f60f7a0adc6510bba212c4db898f0d4e479a027c41b083a056c2c181b900021b6c36c84eb06da1b5c1b984ef033e013c35284a529ae074c7548ecf038e38fc82e8e9304262e145b888bf0d5e159459a85ad0659071e24291eb0f5244bc3f28e57038e2d9a0e9c41b083a013c0ad84eb09de1a942528001091e1fdc3d990b307ba074c8e581451d1e417471d41d38002056c02784eb0836107427786a5094a160ca6b848f07ba1fdc3d990b303723ac474d81d320ba11fc72343dd84262dc20e9c02d269e0f741f4843903a5071e0ff82131d02440c749404f883610740ad8583037200040cf94d70852071c224804f270a036c70b44498db60ddc36c84eb06da1b5c27785ab21aa15942e986670cc23b2c770828d089110a636c84eb0dae13bc75985ab21aa11ec73e41c788361074277858329ae056c0dc80010db60ddc36c84eb06da1b5c0cf84290b561b0c36090d50aca174c9b486610cd60c7414683c7038e1124744847b83fe37620e3ce8103fe071a224c47d116a0a7447d44298bd6106c20e858329ae056c0008ed11dde11f423d85a90892194c214447b8ba619ac77944498b8a16b45b281ff1d150fa627784eb094a3b847568ecb07d2013a214c1b900023abc7668edf1dd600b42b987f70f6642cc8cf80351dd23fac722441b82b6106c0008583037606e41bb836d0dae10a4882828d00ea2d4c5a68625161d10a60008583037606e436d83770db20db40cf866b00ea22bc2b285ad051a0f5c746441b8002160c0dd815b083619ac776441b837200041bb836d220a0a3474381ff161e0a945a643d784ee2c3a0adc00102b61084b1084eb0002160c0dd955a82b7160c00084eb09de37ac0ad83d71bf217642e9841d0b5637c42528dfb07d311f42478d9887af160ca6b41d38db61b543338616837716a42ea41b9837606e41fc8ee303a6095636a86d70cd61c620ddc1bb0372169210fd4391bde0ff46f541bb83720fe40dd92131bdd06ee1fc840b080a2a320dcc3f900020212070cfeb22b50236a028ead23263ad2028c2ff16690006070808d00a2087c0008def1d7610342058eb904aa3a8a09ac6631d8d04468e08e3c81c30234028821f1d76038436d86d501b63824088864f0cae3af42c4844d0c2d0446046805101c2036c704821f1d76086c7488111000207cc36c86d5026a06e49db853b100242cc136813d1caa1a848e08ec1090a38f20dcc08d01c2014406d8e0900860364710821b1d2245fc0b794a8826b0234070805101b6382402180d91c42044410f8ebb0ada00b40f981b722da10e420d853a822304440468ea282230384046805104363a4412a94aa81c302340008dee811b014410f800103e604446f98599037202346f881350ffe44bc0708deb270216cc6fd848f226103860288001022202346f881b9043e0f5c21280e10b1a47fc6fc40e180020444028821f1be616640f9808d1be245046f0804707ae10942b680e1037204d43ff912f244a378c036880121660f2c36d86d90dae067c6fe81bb1bea0fa44aa8d6b12a645242b28df703be16cc2ee8ce70d5237ea1f4cdf11be616640f981350ffe44bc9128de32282378407183d7084a15b43318df723921fe46ef8ddd011e256401241bb8cd21b6c36a95cf0c2e097c21c8ddd00624e6a070c1f300020444028821f1be606e409a87ff225e) (ReplayFast.packedGroup 6 0x394a046c067007a000403e402d8daa36fc6cc868d08fa120465e82e91c75000e0dc8001000600b4046815b038e3aa474982151d263b442b5859924c220043ff90b30f4a44bc18384291c7e37c40e98e8121a6474472b41d380c249b40ea88131cae0bec24690f0838f056c04681b9038e107c0e982b71bfa166493087ff225e10a475a42b783a6071c20f802d009e554a0e9c1c7083e02340ad802d0006013c0dc80010ad61b5436b87190d92193c23483bb08ee16642de88030f021b5436b8b7716ba2e145c184fd0a321f7c92b82b6838f056c00181b90daa1b5c6b28d6f1ada166427e85190a5e1f9c3f4883f20ea1c0437f835907461ba432885dd104649620adc003009e3b6c764802d00021b641b686d706e6056c2a486c10d86128472c832b038e0f746f941c7827a3a520adc003009e3b6c0168e951d92023400086db0db2056c02381c70b6610ac8a88e5907d21c6a0e3ce950372000474181c7254e37ca0e3c2031bb216bc76b88291c4604f472c84a101c61e5a0adce951d561a0400086db0db20dcc0cf82f51c82072416a8485002200f459185651be616cc1018e82811b013c36c86d5011a0e3c76c408d8dae056c2b685690119056e0168001038e1ffc3d2912f07c20c6474d8eb102b610a46fc81d31cbe1f8c1ee8e888853166484041c7838e0f8618c8ece838f166401686d90daa071c1c7c58d0d310c662c694d6838f06e474d838f02b708641028df90b423a22016c003009e06e4000802d286a056c76c8eef0b3250141ef8e89038e1ffc18c838f8b7a193c9058ef08633081c9538df8838f0f7c74480610b321b6436b912f07ea123436085af26fe3ba20adc00302b6477c779415b805a013c0dc8001071e0f7c0ad8e83038e390420d8549254e37640ff8df2838f0c64755415b87be193c0dc80010b32056c73e81c71c6e12148ce8217254e379a0e3c00105d2488c0e343df8db21b5c2d9831b0d85056e32791df039a50d4a0285990372000436b81c707be204c24686c505f60f848c08207085211ec18390b31002056c20f84c688f74a9c6f54429a54e37821c7c02d009e06e436c86d72416071c1c7859908f61b04361848d09420c6c2148e7d1c6e393c8f5805f0b8511ee90585b31d1a00b40dc804f2416071c1c78429a86a482c03081b924560f7e1ef87b287c31de41efd0b308510e3e7558e41063347ac3d4912f063216cc8a78e8286331b6436b86c10d86123418d88131d05071e02781b90002106c174854906a60c6c95381c71be611ec74141c79bfa3a341038dd882b7120c2de402d800606e400086d909d61b5c2778ea91da250d4767802d1c7e106c2a486c122b21b0a016c6d909de1b5c27590d51d021eac8f54029807a0ba45fa4003809e056c32781c7000600a476484ad084900a600181c702b6193c2d1804f037250d420f83e1005237cc6fc856d0b7220043ff90b3225e0c1c3f28de1071e378a014c15b038e000c1f085a3009e06e4000831908360ba42b38589005a166c40087ff216644bc3f2838f020e396c014816f1c0100b6000841b0b12159c174802d03723b541c78e590fca1ecc85983df087a041c0b78e0e8633056c0e3800307c250d42d1804f0372132476c8e4123d61ea48978318899301542d181b90ada48742cd43e1837250d40278eab280a168c32785b90ffe44bc20f8deb063349349be4003838e056c32785a3009e06e40008319286a000c75594050b721ffc89787e51ca6074c1ed8dea800750d42d181b9000213240e984d10ada000c1c783e11bf2166c3ff912f0a81166e32781b9042e16f22a0c5a307b50f862b6864f0b4612142dc87ff225e37841edd1ad26f9000e268856d0c9e132400081d3286a168c1e581b90006106c2a08df91bc249ec8f540038ada06e400085490b1240040018df91dc23a248e990a5271d000e2b6866f0b722004859881f04da0f841ed868f000637d2268c04f099200040e9943503723b646f984d10a8301d45a344d1890a0e3c72044c989d61a9427784af09910c660e3815b0c9e1a9402781b9000213ac2778ec9094a12b46f883191cae124c10b8b4886333aa40ad864f009e3b240e384ad1be206e4000821709d61a9427784a50b461b5c8bc8b5316921ffc35787a523022cb418c8e80838f056c32785a3009e06e4000859b038e3b24749856d09a216e474087ff225e1f9472b8541169e08640408df08a8300040fed2a30849071e027854102b6071c3318edc838f1504027800102b6166c0fe830103a637cc0dc8ed71dba19a476a85730b4a1bec2ee8e951bb61b3436a86d708ce22b40e385a307961a9c2a387b52101071e5a88b4b09fa14bc3f487cf115a17742b985a307964df43d990b30f5a071c8e986710286122a180ce950d4a13ac1b6837309de3964257832f09260c0459845a58dae17120fec04f1d2a000423b81fd07ba3a0a2a0c59b02b6013c2d2856d0c9e168c0dc85d509a216e43ff912f0fca150423b45d59d3e15b40dc866308ee3a649bf841f010239ea2d2c64f0b4606e400091790ffe44bc3f285a51ca2074c8408de88b4b06e400086d70b4a17162338b528b4b06e42d1864f22f21ffc89787e50ada13442a085a5210237f22d2c5a30c9e06e48bc880121661ffc89787e50ada13442d286fb0a820f2c33485c50ba9150600081d30a81)))) (q (q (ReplayFast.packedGroup 6 0x22cc4ca9421121922ce4cf838b121122be4a288ad856a26c2383c7070d521c8a450c4bd01ee3dba443c50d0c31213e3c08519105e14d41ac83a50fd2213ca0f888686170c2c253484b82863f0241aca6520e64dba416c4f70f020574843482b83a621ba414c85703a62432411c6810e5d207e29887c50fd9206e25c934114c9203e25c81152c451c96233872512b1201688b83be90071f64a5847e58e2253ea39ec15f0e791f8e43a81d313791f2625e8531216254b23e3c5cf00fd1ede27e84fb12d51eb607c93648f5714c485890c48f4b057428790868f1b04649e5478189fe13ec43247538ea6228415688b88ea7006400f80d31df60acc2b94747a96e0f1a39fcfa501ae3dda39ec6d72acd1cbe30586f08e4f1b5c904472589960fa238dc343077d1bf608481748df71c5c96746e18e8e0b6236fc60b0c6d1b361fc84ca8d970d2494746c98e420a1a354c6d502ba1444843469182e23f4a347c2bf06920bd2343c86510ee214c29e92fc8ce30e04a78461f857e0d241d3832a8bef42c426645df817e05ea2eac3992c8517161fc85c19d8e0f4400c801100fe45822ded07525dd16e607b92d08b4b043409b818b017e0372115c22b039116860e9887a8b3f25bc97e88ea8b3700047398ed51dbe3d8c708458f92b6074c43145739122030c482456d8ada25942fa88e28adb17bc2f888d28ad321840e989488a830ea489f44298bba10a223ec251225510a62cf8428880f0ecca4943e980220fe400c807f07a2101c204847d07d114f68e7883a87d30f4420383e9081114ee91a8488895b208434840fb924621ec07d927688fb19ac8a64409a00a100c20684092079101e203853b0cd612b423e453b87a24532264c52509e912b61e884ad09770fec2008f4488fb0f44871440787f2155c1e8847d080e51d49588f54880f11f42ab83f909760fec20392b11e9511f623e83d128ea0fa47aa447d89760fec7a884bb08fa1322268c3d50d39132626089768977153c2ab83f907a23d0c7a084010ba23d12256cf410907101c7a544818a360e74620447b8096214a214c06104ee206a1f4c3f90aae153c2e841d383a6260215bc2b71f4d0f8600c801100fd0f763f484cc860f066c0ce873e83a70c1c0e984bb099a0e3e3f4875727e90e2e1d0939283a742640e94319857e0d249694315857657ea185c6bd02550c1e183896708c62562183c95908ce54dc4d842b781424a52102d3bb12c107f63ac87d1091107561cc83be83a7073c48b41c78972264a0ddc31523c506e62f085e50521056e2a485530c3504d6ac091d8822303e407a89da81c32c8c07b89d4811b15bc2de40519eaa0834791404fa5164ebc0ba404b871617c427e86e8805b1784a8286168003000402580298b1e43b2002d2251ca1000e10082151cf500060018029000a3aec00085831bde10840dd802d1d7d00160148005000606e40008ea31d760f242b98583009e4174a1a8e3d1d8247ac3d480511d8e19ac2e940518b2616a42d585ad1d7e3b0c73f85dd0cde0664393404f800600041b683731d22013c2d585ad1d8639fc196820300a1013e001804f1d22160c00280010db61b6436a819f0aca084c461892b117217bc23188b2809f3a442c181b900021b6c36c819f009e159410988ae809f3a441b683730b5616b4761853b1cfd00a601480031d7e04d49058ec6805b00f4311800109e613aca598460805300143118569000606e475187f91c1200a491088010ffe42cc0168def009e06e400092a51d8247ac71e82e924d5013e0dc8e91027a395418c8ec123d60442016c0031d4600142b481b9000200b499f8eb9009e1e9c7f58e3c809f3a8c76091eb23fa38f2016c06300ce38a2014c003000a06e42b48ea30ff238240008201042e39fc9028dee800b000c0dc80011d463af42c4802d1d76013c6f7803d03920b340468ebf0caa001410a8e91010e0ba476080291c79001600093851c1200c40168ebb011a3afc0dc9221100242cc9cd8439000a19a4763408d8daa1b5c32e87191d8d013e000938501b63822016c001270a3824333802d01b637ba016c00108421762014c56d23d61cbc859853d2505001636d86d52bf9000e18c802d0b3200a4001804f0372501400285bf0ffe44bc9128e53011a071c1858dea811b12c40dc800103fa2d1a002c02d0052000c9d385990372001423e8df9038e448c72f87ff225e4892002c02d005206e42cc800524fd00b601480030962013c0dc800109d613bc755802d1db211f45a38425038e129c72c849116c100b60278eab0052000c25881b900021b6436a858d1fd63904350847f05d62d1c212803d005900a6001804f000200a40468df301c2013c0468eab0052000c2588425037247fc76c408d8052023410b8dea811b013c01486d90daa11dc99280030962013c0148425037247fc10b8df880530c64014402d9d2a49c40a08e588053000c027802d005202340e38e58811b050474a4029805239040e3813b1cb100b6001803d037200042cc9405005a3ac4046922524e2397a046c1b90f6642cc01a8e470052085474d4029800200a2016c003096213bc275808d02b6043424884a7005a000c10081411cf5056e046803d0002056c9388e4f040a39420adc03d000606e4000815b038e393c03080291c6617043d341c7807a0004938415ba4e2) (q (ReplayFast.packedGroup 6 0x13fc25b87e90eae4cf43f381c701f60fa447585b901f60f4c45984d181a2118225bc99f038e03ec29a84cd0a2a12f434883e98e2644520e3c0110fc5007e1a4906c802313441f4899f0d52008c00c8011003e02e40c6845b0a46131409681c70d9a1cfa1f4c4d10d5214544cf84630a5214ac29184c3096e0fa4266895d110625443f383a5022a4652268c725031a239c4cf898709a21fa483a8707055a26d2383c04b13611bfe1d293de8d9b225408a89928d0f0f1411c45c5ab561fa22e0cff1041208340fa90068b1f03ec2c745b98a3214d43f387e9107e1d5c9a988e325da23222c7c713260915ce41986e88adb140c23780f9106d15a610581f5041a3cba23dd371210e0ddc000826088b301d4a7943d59f3209447be43d1873e20ba124c5f72189081605081d3897a16e20c8c5190f5503ee39280fa820b3d1c2c78f5281f70644124820501f612c44cf810511ce13343f4907503a60f543ab801107a60f4400f84590b8a14342b9445987a60f4443085c1071213fc22c816c87ab15a41ea82ab11d10416124856d0209074e41581d308f5171626687e90eae171405282ab12c91716155886e8b83218446780a5126515ce05a845283230414102855d0a9e186c36b80fb03221e9429284c48323041410285730e7a09240c8458f87fa3d822b9c55d0a9e221c30d42498ae609240c74573820a03ec2b983ad2bf24f422b9c10504921c4c3f143d590de074c4da4249820a081407d85570a9e008c00c8011003e192c0c682490ba63cb4265841f0ea5092607d84cb020a1b5c0ae83ad003e1574102864b04920de42b080232c12063429480fb0a9e006400883d5083e10742e08705098a12bc8679273063e072c11a447da4ce1db423e4205840a15cc0c680fb020a081436b85290f4a267c354830b0c960f542e08705098a12bc086858f121a226c06196368b831b5c3d2899f06161aa425884c5223a163c49692cd1135163e484838b112915ce08282050adb1c1c0c9810501f64f441dc95f8840b08140ca4459813242aa102c0fb020a0814325884f03a6004400f8459121a0f8438980b711f2028422e846b083e3db406c8ef888b30a9410243e18e264efa102c1050c9614a443781d3136a03ec10283b92bba13140ca84a10e261c2a102c905133e21bc27f84b1112215cca4b410581f61b341f0899f08b203ec258810508d61e942c784cd0a1a1f9c843815f0f0104161f0855d0aae116432680fb0c46118c2b68463133e12c42ae854f099a1f9c3f4883f20ea081430b810502ba063484388b702e64242082c5a1020a1464381886f10ca21dc2cfc35926190816258899f099a1fa43ab87e7107e1aa40c7859f0a321c0c37f8359073e1a942e0820510cd1706258899f099a1fa43ab952d10de21748f982b310a1167e4b7887b131603dc8d7456d87c2267c22c85570aba193407d84b10c4613343f387e9107e41d42b686a9032915b64cf830b0aba153c30b81951176057484381732122167c2b685190e060d6437443e1933e11642ae80fb0c46153c36a837700020f8438f85c5032a22bc1858617117d0f864cf83d10b82095434383f907c2087a343c99f0b8209541e286d50d0e11ac457858e8d0f1b54000841f08c611dc11c87b7020a21422e0c6d5096215742a785c10b8a163c2318617020a22d434345c18f6e118c2e088ae8f6f1b542ae854f0c2e22e210fc21f28151e061e9895d1f12220a185c82d0daa1eda07dc0fb0616065207dc30b07d203ec3c0846310c51e0607d83e903a61e04231895a8f03267c27f80fb07d21b5428687810e261cf422c845d0c96118c84388f51106030c71747818a1a1b544cf83e90c461164231908712ba057c41783a511051a464cf8519131504160e987810b4225ac28c882f0a6a0d64a0f87e881f7260418587e301f60c2c01180110e260414325869110de213e15288568d23267c25e80f71f9d134629a851b112903ee185899f0f02188c2ae85570032004400f864d08b2117444486d509a21a4444f887b016e146c29a87e70fd21d5c07d93531166150411f937121124042268c5570aba19341d4830b133e188c008801f2bba447c23580b709a225bc43d80a1114113464cf87810aae153c01180190022146429a87e7107e1bfc35284d1109e04c2444c5570aba19341d4830b133e1e04311854f0046006400885a10a3214d43f3883f0dfe1a9426886912bba04c4235884fa3e601f42e993788d23213c4cf45a18b42271a185c99f07d2188c2ae85570a9e0574185864d08b21aa445786170f6e230484381730d22063444484bd099a424445b488993163d24444469182ba0c2c22c88c1210e267c354862307d2157445787b70a9e185c1e8871f117625141c088c30ada417c348904908fe262c28c8f689187267c18584590d520fa42ae85570c9a22bc0ae88c1210e05cc2a78617212123064cf830b08b21aa431183e90aba22bc3db854f0c2e0ddc00088b90e3e22fe77388bb04c615b245dc9492076271a45cc7b7031a22d445b85350a32146c44f48b78fce1fa441f907528fe4c542cf89c6916b00041bb826291670f4c4758f8910f922be35484630f4a25544ad895d06ee000428c937711a202cc130430b915e06344cf86d7004600641ea84590c961e94354882d112a146c29a87e720e222cc18584d09167) (ReplayFast.packedGroup 6 0x3a340d4822d07b746148b0422da48a37f495780db1c3506a67638061044a020c76e8059000239e41168dfd22c200ac2c091530ffa392c70d824f03524bc43b641a9800239e436c86d5222206a477882cd0d350c0e1eb822516e2020c76e8ec700b208b46fe840306050f5e0418edd1d8e123417e8ef3091e0c0e2638ed285fb1b6436b85ab0d8108960418edd00b208947468223169d08960088ec701063b7436d86d905fa3bb42d48225000239e42c0857d1d6a11f477342ff851a0f5a17ed2971d8d07ee27584ef22060f7c25740839d8e000473c856f01063b4c20081fb1de6123c17f83ee83f701641ef8e8d1d8e07ec77680831da610040008e790ade4dfa0fdcec701063b4c36c84eb0dae13bc0fd8e8d21aa3b1c0418ed3080213ac2778ef3094a163a0fdc401000239e42b781fb00c20bf47798597235246fa17ec0011cf207ec20085af1bb1020e7638599000239e42b785b700b21b6436b82ff01060f7c74682fd1bfa0c0c1fe8eb526e63b9c32b83db212a0bec404918087b7000473c8ee704a20ddc1318e8d06da3bb4146866d04ee2e52181c05901060f7c74682ff000239e42b78ec71bb216bc9bf8eec85fb016404183df1d1a0bfc7638599000239e401584051bb215242d78eed07b6000473c86db0daa1ecc3da876f100e1f84046824b0c9e194430c8ee681073b1c0418dfd080a000473c82ff0ade54648c1420f8b0a1a62041cef305fe016404192531d8e3a3403282ff000239e410782fd1d6a47dc70d92bd23e90bf603280011cf215bc89b8ef1257e1ddc40080e30ede0bf4725420f9d8e0ff41078eb481073bcc76380011cf20ddc275836d06e613bc73184af0926020c74683350fde0c0c1fe8eb526e6098c77382511771020e76380590442019c5a4808307fa00fc75a42ff8002083473c42fd800239e401986d90daa06bc88882cd22f63bc2112c9570ac9083e01f912880b30bf476e822500b237f474f80011cf23b1c2b7820f005610148c18ce906764a7a17ec22505fa074477942fd80223a7c354822500b2000436d86d906e616ec1798c9d1902246417f8e8d0b5a1594763858122c108967638011044a068402c8e9f000239e436d83770db20dcc17e8edd0b5a15942bf85810afa4db477891611dce098c169825117410bf62cc80011cf215bc02c8dfd080a3a7c107918302921ffc769912f07b5089617d8e9f000239e402c8dfd041e00ac1b686d706e63a34196832b1d8e46043bc876f255605247788ed30ac212840d78ff50ade3b7202cce9f000239e41bb84eb06da0dcc277820900b2018c03380651c620a2c7468ec71cc60cac13a82fd0aae3bcc25784931845016674f80590aba1aa42d080011cf208241b985bb05e61c6c1128b288e371b641b686d706e60cb419585ab28b916ee36c86d50b751aa60008e790db21b5416682d328a63bc22d0c55d000239e474f82090db21b542d085bb8afe1a622d0c1d11de63a7c000837305e62ca41128e8d05fe32022b0c0011cf21b5416682d30c423bc22aecedd1d8e166474f80011cf215bc104855d0ede20042dd93e90cae3ad49b98ee68abb000473c91252402392a02cc0591d1a1b6427586d709de157486a84a48abb3b4c763855d0ac20af4779858f891e358a2b0ced31d3e0504731455d8022068436d86d908020fec76e8eb50b5a16042b240599da6000473c8e9f041201647318ec724f23ea43bc876f0ab9016674f8ed300b21dec3da87790ede000473c82091d8e453c2aec0011cf210041fd8edd1d6a4abc9b98e1b035a3b9a2abc0010db21b5c585954b2a4501660008e7904123b1c2d3918124be016417d826b103a38c22a7c36d06e61a94196912c841707cc0008e79041607d46fe920f1d1911ee1a1883488b703dc0b4444b80220994131808f21b10b961d682e482232ca41a18b4281c3044407043d387a62d8c25c8b6087a712f425a8b6c861700442c4937a83df00348c440118022251439288ac83130dec38d40fb89263bca00cc52d07d100460c48019002207bc0ae850f0e4d004600c8189002203ec1859167031e143c059845b08f50c2e0c4872506150c361d293df09724d22185c9b1112a2704aa289088033062400c87250022267c4d888951382259c1d2951d09f6412c4844019831203ec2ae85570a9e0f4c2b081ef0a520064ac48460831303ec0c4852d07d206343f1418993820c2c008818d089603ec0c4951f06190626008818d133e14640af80fb0daa143443a908709fe062429a91670fce5544484444b8e4a26c2185c99f0a321c94185896509f614d43f4875708960634437444b8e4a46bc07b897a8617267c28c844b0616189447c93f90fd21d5c0c68857235e03dc47d430b8896267c295830b105e0e8c484444b802203eca8f430d933e25342d08691105107be4cf8725002226c443a889509fe07bc4e0904b074a4ea448441ef8b1e1f8a011c2bb0619006607d8011096e08fc8b383a902ba1c942ab80230032158436b8529220e0de484386a92c160b2c22593cd03dd112e2ae854f0896185a00fc3a7003d1c1e1a490f88d9b1464976469187464ea22dcc3ad298912de1d4909e838f146429a40118e4a071c0088853055a21ba0e3c99f002213fc25b87e90eae1f9c838933d038e16e4296818e8b7323ac291852b11ae1bfc43e41c7933e))) (q (ReplayFast.packedGroup 6 0x4497a422b80223f6a112c01126f5087e00892f2841b004480541af802218c20d6c01126c506ae008935a835300449ac415980224552085c0112291020e008810a80b300442b240258022009201ac719050d00ce01e822a805f13f428c85728047010496140038996000a002c503106d000e0118005000606a42db825303e611dc03392148047000c017802309de13cc00084eb09c639ac019803500b21a942528d6280b30044001802f004613bc279800109d6138c7358033035200d40d086db0db239dc2d98565006f159c1f740338002123424784911cee0af472640238022094c0d48003000a00d40d080010db61b6427586d706e613bc2b780230b161fd42b282f10b2616cc2df84a510021dbc01b8b21194232640d781df006631ec3578e48806f00440d4856f04a6000c01a86d90db6068400280230b1615943fa85b3005e00dc02c848f07dd016674882d11c7900de10f8e9c804700440d4856f04a6000c0178005006a06840e680010db61b6427586d706e613bc17980370b0e15942c985b30b7e12943ff8d63169e35bc64e912f0a3a077c1b6922519d2123c1cf8022806f00041b9825305e600d401b8e971dc20b4c64e403780020dcc12982f3035215bc001802f000a00d402c836d05aa16648c1804910021ffc3b7912f035a489401b8e071ca2038c914403785a6052472f80371bf10166000837304a60bcc01a8251116a2e82017c005006a06a4129800109e613ac27184ef1cde3a4c2b782111d72460c400876f224a38fc3fa8ecf07ae4aac0d5802f1c16478402c4005806a06a412980051d5200047378e93042215bc36c86d51d724aa48c182cd07ae20043b7912b0d42161402cc2511d95001601a80030352094c041856f000a3a3c75182110b32460c40087ff0ede44bc8929225029238ec7298deb007600de036807e800b00dc748820d0b3215bc9d39183228237a440087ff1c7205648978004806f15bc36c84eb0dae13bc1089293044a01649d38ec107be00dc2b786d90daa1dbc89581af059a1a842c282511d79016636a8def1bf201649544225842215bc36c84eb0dae13bc11283db07bf20042cb90d51d850f6e3be8e3d02b2050472a422580ce08443be92930daa4aa416692010c42391a0acc0e300764142041c00109e613ac27184ef1cd239ac2cc80011cce08549d391411bca46ec71a40358352389c01a82530352000c92383df0d0200042b580831cde08441eb85b71d7216641fb9419044a1dbc4008158844b3ae42db83f7000239bc11281aa8107491c1ef868100020dcc179856b081a100473683db1bde08449b98ebd01063afc2ca8e6110021dbc12881aa8107000473686630106094432b8baa87bf491c1fd841707be100423e842b28d6389a23ec40100221b6c36c8e271d823afc2c5914888570f7c20080010b2a389c7608e6d0fea084471e8e6121d244921efc3fb082e3b3c7138011000239bc108856f03421b6c36c858b0fea45242b28e3f28323b342c991250ca24e1a001c1a907be000c1fd84179be210046f743fb881a101475c400384a606a400185b700020f7c11a8b4e87bf094c00081a90b6e48fa1edc3d708020db21ebce9305a63b3a1b6cec105a63a42199c33306da2e8c2f78baa86db17d42f88ca8866732b45d785f319990c0636d86d50afa185a17ec33d1b090b5600082fd1cce39d416a8e3485fb44f416982d71c7109562be82fc835309540d442ff9ae228bc65090991ac1095612a803485fb199430c421f800239dc1688e488353094c00083731d2a06a410f823100ce0bf417f82f123ee39040008e7104120ddc27186d50dae383c1308175049e419c5d78bb113d61dc40a3813901ee142c4108ec91cb210ac5d48edb0a3214cc3f4907520ee15e434942ff8352000410f91bb04610bf60d48001043e08c40338e711d2a0b449008e40843f02140d4c0011ce23a541048373047206a41798ed905a62c8410f80011ce2020c57a8251049e0bf20d4c0011ce237cc11c8e9504123aec0d482ff0286036c7208e0f06663b6c8e083008667434ca3642ff800239c474a820906ee0db4741854f1db637642d782ff1dad06a60d4821e860700eca46807e85fb383c8f08ed484a7477c01a422d807605d2112c0011cde0944a0c8e268417000410682011cc907ee000820d042e37920d4c6d90daa586a07dc20d03ea3a0a01fc00101f600fc73940fb84a2093c708408380020ddc13091e1116901661668620807f094c7014035800239e476380831dba06a41058e4b007e3ad42bd82251da60fec01a87a9225e01647468061102646fc24682fd1de5016602c8ec701063b740d482251da6082c72580011cf200fc75a857b07f600d43d4912f045a37f423f910303f61e6c73180fb1ab108b60008e7903f21fdc74683df1de508960418edd00b206a40008e7903ea3a340fd84c6807f06a40f980831dba000473c803f082e16b40fa8e8c807f004476380831dba06a40f9858124623bcc1058e4b000239e436d86d909d613bc76984a5091e08944a785650b5a3a340fc8dfd007e0ccc09d8e62844b3b4c0418edd0b023b1c20191351bf906a611280831dba3b1c02c84eb09de0f5c11685ab07be074417e8e8d063a169c25381a9082e0f6a116c3d7044a020c76e8ec700b213ac2778ef30b460c0c0fd84a5095e) (q (ReplayFast.packedGroup 6 0x982069c26b0342003c0d1819f01a6150445a800304c2455c1fc8439089e03ec0d0819f0892450c73287731cf9112673687731d4507d636a80d3089101f601f87b70342068c0cf807d075212dc06985410dae22d4130855f0aa2068431e80d10c2e02cc23b407d85021edc2af8551001e068c00b819f10be3dfc13080b30c2e01f445481f508ce01fa0fac1a1033e199c119407d8ab20684007801703e601d403e877b03ea15a490b8f308ef706840cf8f271e3e19943d242818f6e0a0401f83370686526c48c4449833e1b7c224428185020594abf42818abe15440d1819f007e21c47bf82610166185c3cd855f0aa200fc4388f7f0346067c13080b30c2e1ea42f583af076a1dec140838113711dee44b8885110219c428389730f3d1c261db8378850306849b782810f3e25b44e190750a0e4ada140c7fd26dd095628c934a81a70ea43c0403f8daa1e0438487b70abe15640d080170042067c00e87e10ef60f041e183a9074e486c01f877d01a619348ec88210256095410582811fda04e47ea42558752095443f47e183260ed43f0884f106624f23f0c7b70c163dfa384c7e110a20eb438448518fc2064a427c2b5054a23ca069c017003a061c069484d80e6073a384c709031d20de1c293ba8503068480490371f623f94140883590fe044c47848338542240a415c399072a243a224c00f003a20ac224877d016d20b632e828e9057068c0cf803f04c2112201fc1a3033e098401f477b82be1b543bd4829a8be1faa07dc1f3034212dc1d48f7f0f02196407d4821834a067c17848098eae20063f485b68fff0aa46024215869608523fec79d20e220fc3fb471b8e360d8470c47f98a36446a2bcc3930af11f860af87e08af30dfc2bc47f7a602350498a47ef89fa14ca3f1c5050e491f1e25e85608f6f1edc3e347e18dae0ee484947c7807e25023dbc2a911c91ea61db879b8342068c9c147778a2205d2224c777127a0ab4465403f807e0ea4483829911c909c641f879104e21c0a12ac8ed074e0ea447883ab002e0084095811306760f047f2420b84f609dc7d5403f88921e04472800f003a082c05a803f0bd64f0c438420b8f02082c36a879b11ca082c2a885630f021b5434d855f0342067c73a8e891de2093c0fa8251078a3854770816f04aa0b54af088a688931e0410585510ac61b5434d800f004224743cd898302121122105c7810daa082c1a7949a841722f415388e481f706840cf820b01f639c23cdc9b90f3624623d2c2011e491e6e346897c8f1b1f1caf0478183460694a86477d8c2a3dfa3bdc3ab21251de600781a3033e00748b58f7e8eef0aa415a88e08ee31abc18a476f896a1e323b0c3430ea70aec70c473f87321c6e38d92ee8e7b01dca8a4725870a578a38dc83d0e720622384c15d0daa424a375c721216917a60ae85e88db71af488345e9874e424a2cdc5fb0b361c3426e90b48b370dac85a84e10bd1159e15e870886170ebc11f829102ba0de416282c70616029c056802489d706d411743738c761c3a10ac1d721f1083e05180a113f100469b8801080470a44112828a8023085410783a9078e0044011825f2999008e1d48011042a008c83f907d047e098c9e695470dee010c847851109d5004610a83a9004641f4849823f06e6098c0e08043002113ae8ab80131f750dce107821504be0be42c283a9047e512c34c4215804641fc1d4907d047e422413081bf042a124c0648fba85e7425c3f44215847e09841d4802321221624a25909307f6459c03584b6841f08fc01183a9041e523ca86421389763d02107c3a900460104a5291a684130824107821504263c92107c2091ff2085c790420984124322011c3730daa1b6400082f30046083c45a4477909a41bc43c402386e6000417883770daa1b5c1d483c708ee008c14886630e3111de1b9800105e20bcc36c86d509d600ec34c936d0b0a11dc11c871a89d70ea41b9800105e2000c1fc82f30db213ac36a86d70e4a005407f80e3031e1a640c585670b164db42c2803f0e7a0a242cd873f282a4fcc20f85db0db64594375473f80fa11dc581473d84621704581472586e6000417986d90daa1c9434c4727852252b4169472587520dcc00082f306ee13cc2a8936d0b0a00fc3929529004a032404b4725800211dc11c8b028e3700fc58146eba3aa073a36dce0d1d521fe476640138026002405b46a9a71605f2350c61528391a4e36785030f31194628480f708b60f643ad87590f8a1f4422084d9091110c612384308c83445c0c446318a02561a30cc64b22cd17c625c85328ad715ac38545bf8a2e15822ddc6b90d6601622dbc4b927c5169e28d84a88b4710bc30a908f0166118c9a390aa8b431854a0d45978a3213e441992ee8b2b0e640c4430b847e0a2c848830b04c1163e11f80a701924c422c0c37b0a16578a2bcd08b2a5915ce322863f00b115ae2d790b50bc2020a2b2d36706b23da22b0c4f90a650b0e022928b07da162c37b401180220b0a2aec0112c79155e00894468a9f004437544c780222bda249c0112979123e0088f8e88ff0044ada447d80225252215c0111225105e00895c6881b004497c4401802250aa1fdc0112b910fde008864087df00449e943df80221d821edc01128b10f5e008922686db0044a4442d3802251ea168c01125090af6008942684a7) (ReplayFast.packedGroup 6 0x235224ac5290f6d067e294819e88831c7c143403f807e267220cc51105861ddc02493af07da161c820403f807e0f241e584411d4200fc220848d079610642618eb6883300fc22084f90a3a0f2c20c853307920f3c1e587e70fd21f543e78497026e122220cceb7083237b2220c4f90a3a1b441e783cd2519102e40f8440807f00fc1e483cf0796102c434851709f216fc3f387e90faa1f3c24b8489090e046407780f90d02216c42c868f0329102e26d840b11260634281887707920f3c24a84890f9e1fa42df81cf122912564ce85170ac2140c36783cf07960f343f387f30faa1eec39c849706c60d7409c83bf1285102e1e483cf0796268c4e288990a2e13e42b087e70fd21f543e7849509121a9407c93d1123e063420544db89b6145c24684f90a220f241e783cd0ac213143f387e90f9e122424380ef0d0205d4820928b1d4e3a943dd44db8a2226a4446852d287a067c388893902fb0ad44cb403f879e0f340ab88750a3e045443386930fba1cd43b587d702fa0d9426d84f90a0226a449c89a312c61c4c01f828690f70f241e680a10a12110243cd1f724021dda15bc3c9079a0ada43bc3c9079e4bbc346913a90eb147c433911314c921c615488d483fb142c1e483cf01ee07f49fa47d78a420e949ef84b510e11a4e28f8157079e0f3425a86930fad21c63b2873510cd1f5e3eb886690df0ad44d7486d88e615ca433c3cf0796045424b486580ea0d140a9486382de513c0844861836e172c11c485f84b209e23ecc2d30315102e3ec8722840740c47b08203201d101611f82c504c64244021802487ff101482283ff209d10162058405207d0d061a0811090bb1ff4858883690af182c38893348a0f141c0e34855875e4c8a41dc4bd25de001441d84d50f961f1a429c33b067a3242428ccc51b3e1a346e44135808204d2427c667213920d61d7834d264520ce1d393f32656075c1b786a52bda0a32415c5190a362b5a410c5350a32146c5784809a7ea12f42fb48058c1a42423fec4fb038d1ede1d6850d001d178e0e78c9a83ef07dc7ff40d38bc2178a007c00f01a5067e007819e8347003c0d141a5801e06922b3c00f0acd15ce00785728b77003c2dd430b801e0c2a225c00f089511260078448898f003c263448f801e123a33cc00f0cf111f6007847c8ab3003c2ac442b801e10aa20bc00f082d1036007840c8803003c20043fb801e0fea1fbc00f07ed0fbe00783ee87bf003c1ef4273801e09ca1ebc00f07ad0db6007836c85a7003c16942bd801e0af2129c00f04a5087e007821e841b003c10641af801e06ba0d6c00f035906ae00781aa8353003c0d44083801e020a02cc00f00b100960078024864f0c9c379400f801e1eda3f0c7d9279d003e125800e8f5304243bb41f99fee40247fe81f91e7d1e8628d93768f1b20fc83885210f1a05f23cdc10d2b291e3697293f68f030ed4140477d836e18da192c1d9019e0a3a18fd41d0bd63da206fc237007a08c202bc325063e0de2003c0df00ae001a3bdc6690dda46822b7c2c5262d00ae015856f243d1de6006800902611dce40490c48ed33f1409b8f348e0f0ebc1b782c700451bd61d98f788ddf00049dc447b86f611ea22dc50508b512ee0af950e8807100c25d469b86d24f5232dc33b22c5166e388859a8bd300ec9384373876e0dca2bdc3a70e0d06c62bd81b08ad715fc8be40338b0600ca2b1c6032849157e0008e788ab31b546e3430f875e0c3a1bac37521951546a1f865a8a9f0edc8de4477ac4a1bba224c3ef0a9d0dc61b8948a87d30dec3d043db8afa1da2170c15d05c10b562be8f4c84f30004a174277819a503a139c3b307b5069629285bb0e1506860bb81a10325068e292819e83432ce45b492b909f22d9427f89db0b460ab457e419f875a034a07dc2c70cfd034e389856b07d101f684786150166518c7f58268807f1c4437a4021847e319a00bc8050a65003e3db807d001e00fc00b401d84163ef413a9012802f3dfc2f59371034a068c0cf826101f602cc2248017121623b448788f7070e141c374883b0f96071c47e4017802e17a49b881a5034200740c691d92bea034c010899a81a709cc13c8e1c804315442b1869b0abe185c14e80d31162008448840d383420a740698921118e00861a682d4802f157c2a8861726e206940d080170042063409595f508ee09dc497892712520e8c06942778abe154430b81a10736156413b8885113a034c44545598abe154430b81a1138625a44d080d389f6034a13bc11304ee13f424042778342269c06185fd04ee3e8223bc90b11ee23c441a88fd10fe141c240444981f6241c0d1819f04c202cc0d0801d031a4764afa882107820f143c08e8d04ea38c20d2c1a3034a1b5c1d6837881f703ec4858779054a26ca07dc1a3033e098404c8f7f0bd64f1442a8779054a21b2007c7b71efe01f43db894101f60e44224819f0bd6068400780170c161834150890b11ee0e0428386e9055e20f44518739077e0cdc3c6822e81f703ec224c2a1109e240a140c6d506f103ee2f5860b0c1a03ec15088f681f74dc40d181a501f60de20fac0a1278903ee36b800310560a8448583810a0e0abc37488a3107a173c39c95bd2bc1034e4178669041501f614087b70346067c03e816503ea034c4a380fb0ebe20f4aaf938c81f7068c0cf93c90132)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2f4a2fcc0f11b7e00842fc818d0756057c38c8675047e50ec06893ef22ce15041e7864906f24004718822101b237f233ac67517dd17e60788dbf004206342329511149e2fbc2198d7e81e336fc01080f1031a1f4c238880918a220241528d9688e3280c1528a4c81e336fc01080f108e231941528dbc88e313f46dc869118c103c60c68dc110ea318412584fd0a3214d43f490750eae1f9c41f864f0d9e0e8c41787010c4e293c0aa8fa727924fd44359077271a026c07885710cde17e4406879308e21eea43ac51910ea280c9a68b9090eb13f428c85350fd21d5c43a934d27ea2f7a43ac29913dd21ce1c393fe90e3146429a87e90eae21cc348887090e732ec8628a4c90e3280c8628c1090df0a744ee46758cea1464528940d1b7921a626685190f71216613d80dc804300840c94825867a510a3eed07120f61ab41d78cda8e1f20fc9fb86a520e24e44086833103c63cac16280a88ceb4ddc526870f26a100860108db28acb0acc5b6431f855a2faa010c021031e19d43ee8dbf15b60c7c2b28db90c730acc5b845658a3613f41d48639104a0f1429a87e720e23404203c1d7080d0c7e28d84fd1b7a4ddc29a8bf30fce41c488d8d03063e0acc5b9431f847e146c1a68f19002202fc6608565070e17bc18f8d82880f101c05f8a048fbb19d43ee8859103d219e62f82b31629216e14e8b6e90b30e2c6304825ab76340240fca95054a2b6240bd47d2a061a040b795f70dc51f7663182a51b751f5e08996228f7312f46ce467580421f4c6e04021804236ca316c63d096d008631680210cea08fc1d487d715b641ec3f387b88faf08fc56e907b0fce366c26646758cea13f43a387d70f7313f40e34747952a1a4456c40218c5a063c3a3823f0752008456d907b0f71008601083a9047e2b746c0907b0fce1ff23a3c7470fba2b6a3dcc7e70f711fd6a2486ad18451f763dc87d78fce41c4a248c608f73141c2328d7e8f330874178474795ba318ca2490710fce1ff42328d808e6b06cc844816f0e8d18b63168db28e1f12f46cb467595ba318caa28dba8c5b182456d862d1b7e13f4680863982261202316d3210c572fbc1538b708c13318414c8bee8b7f087c202459b8a221bea2c5d60d22351586286908f085e185427a8675297e162c876800d08f1150e9398349057a0704a3e43cd8c464302074c0e90799113e389943c881f1c44a1e43cf81d2150434d83cd80da04c21e5d0d720750f2633b81af05210d7619b94ae856f0afc1a58ae082fb22d40f2821e807f05f401f8165032907f61d986bd090d05f60be83cd06ba0adc1e6835d133a00fc1e483cb03fa257c26687ed0f72103c231894a856f00fc4ce84ff056d0f36227817d0a86113c389817d007e267427f8155079e0f2c1e68ec52519150e1dd899d007e145c26687e90f861f3c2a1887b0e69150e4ce8543007d113e0be8561007e26744c480f7089e1f3c1ee435d933a0d744ce803f099a1fa43e78543130905f60be899c8ac3267428c803f09fe0f3c1e686d102aa05f494645458c7e06922a1c0f7089d14fe1a480108a77519420b45018c5a166a26dc6bd06e500fe01f899c892f1c8c14344878a5218e221fc09901de1dda205c3430e350d9629381ad03150d7e1b185d2809301249a3835f0eed02a605480af00490d8e2bf857d20810d7625e8984807f00fc0bec4bd12fd00fe01f887302fa26741b284fd0da21e64387894309fa0f3c28c85330fe61ce41e686d1251a0d7401783632c862e2c2a2853f0ce21ac441288170ca614fc2a182a10c550d960be899d10e60d94205818d11261b4421f92b90f32168c27c88d5055a25e221fc6d10a021e62205c87306ca05f44ce818d11321b443eb879886cb26ec0be899d0a3221cc1b280ef081610fc26d85a310e1113e1e483cf09f21222024c0490fea4b9c820443f81de146436883c9079e0f2c1e6844f09f614bc3f387e90f761f0c21f85eb20824ebc750444f89b6257a205c36501de05f44ce851909b624d21b2c87302fa267428c877701320d94227893f081624c4a3182ad1199113e1b28873133a05f42b094630eee146436883c9079e0f3429d8533251a1fa43e7844f20821a04243849712f1113e1e483cb089e3a822b0c17d133a1584439436590e605f44ce83650ac3146436883c9079e0f2c1e6860908323a8494643658a320d9229dc4f90a02518c43844db87920f3c27c853b0ac10d7e945904082fb21cc01f84db06be268c4c689a90a22068c49c817d0a22068c49c852510ae1c4499388db052e23fa1afc87309b616fc4dd89bf0a22068c4a1897f0fba224c1cb851b09f20f241e7962306be15843f487cf027212223eec5110346250ca1e871110dd1f5e27c89848b7f00fc4c8419f8a22067a26dc9bf0fae16fc26d89430e1f063444944db8fae224c387891b09b625fa387c3b9056a200c4d746398e161c3c31c87228faf073c48a84db12e91e661e783cd02ae146c946476b88ea047c07f8c3c8e6b257c4b889350a4a1eda2dfc51b0b7d1a4e9e884a12099140630489750a02258a304c4f909f6257a2dfc157079a0f3c36784fd0f321fa43f744db8a0621da1b2c3c9079e1824340897f09f248dc299435f879e0f3429983650fce0d7c1ae87ba86cb0f3c1e6801706c60d94946440b87920f3427d840a807f00fc4bf44978556) (ReplayFast.packedGroup 6 0xddc12783a906fe0f2c446437f816609743de43778042067c01f42e3913200fc01087131b662c141e1800f0eee057436a82e320820ddc1bf80430b1a072c059825910fa0de43f3907115b6169c630889f1e32100616283d686ff1c4c6d9840106fe219c44293210797221c42387cb099a49d41568f3686ff10043898db3160a0f141e180b304c618dc1e5887d06de0dfc15287e71e5636f2200c81f0c6e22321e5c7131b662c141e283c30166098c31b887d06de0dfc6328f2b0fcd0dde010803f1132003c3898db305c60f141e187770a2205743df84cd0fce41c441f837706de0244a8194d104b202e44338885111a1c3c4434377960a1b548a58adb08020dda171c71305c61efc26687e71136219c44281d72642222c3ee42e38e262c1437683c507861ddc0ae80b30c22180412e887d0fce41c4171881f06fe169c3dd8c6500b20e940ef878c85c70a0445082c5113d093e1bf80b310cd003e010851102de0f2c00794010d4200fc1e583a90042003ca0084c502de057436a95bb27620de411f93330f7e3ffc7c9824f17dd003e007803f078a0f2c01082e31105227631184e685c70ea400886e4801f0b8c0108899007e05bc1e583a9001e0f143769091266622740ae86d505ce0de48e682450a22131c23e81db045e08c403185a9051d221e4438bee9143423c11f889f2a623c643dd8797245a4caa44fcdb30f7b2c1443e87e720e22b6c83d87bc85c7008401f83c5001e0f2c1d4889905c61b9444ec89b03ae227411b822f06c6011c0e5489da80600ec987832a91371efc6d984cd17de1f9c41f8adb110f2214156888727ed1b960ae823f10c6039414042e3807e1efc2628021078a003c1e583a902de22640ae86d5039e03fc08080110dca0b8c1bc82450aba076426687e70fba0ab45f747dd907e41c456c87f71b791b9601f83a928fa1b941eb855d2a523bda350c883047e541a007c03f07960ea40108511001d0f2e01f889900420f2c1b583ad074e0f0c143837f0d42219a1bfcb0506fe0ddc83887e70fba14d21e5c86702de22641e5803b185e13143df8ef691134424432437f959213ec1bf487d901a14d427d8d828797008401f8511001e168c0b788990796042400a887c87971efc0e7948f160a1f741bf85310fce41c42d38c6507960d24795487d804200fc288800f0f7e13140b788991136042407295991dee47f443e95bb111121f61e2881f1112227443e8db6913b13343f390711e56169c63248898d8a22247c880d71f65226e0ae847d291e0904140400f8a52003a44cc18d007d1efe8ea8db281d303a4145403f807e1efc69d48758f8e35ca3eec4f909f635ca01fc03f0fba064a406c7fd1afd1f76a8888748f7b446c6814747847e50a2393c40f03251c96056802487ef13e451f437f8e8e2b7a01fc03f10190bf607c814e807f00fc69b82b51b6100fe01f823f0f7a008436a889907ee0ad46de83990e4e29341bf84ff0e4a0bf465d88a5211233fc04c833d18391c9e6de80210b4235f427d87fd20761f9c311883f2a62221c57c43f7832a226469f803f047e008436a815d0a22168469187fd0fce1f7455e83b50e424cd4193861101a2008a1dbc3b7047e057414086d52a864f34a52944b0c220fdc3934899832651bc01f489789fe13ec519489580ea0d140a848938c22180402c4891869606cc15f88a52a064b8ca9f824101fe0092446cad911170ab453f4877875e4c0a406c877101918e631c88869113318415288879b7a4b1467f47bd8f7a2cf41598d3890eb21d469d48859b7a0ab45f9488391062bfc1568b6e91070acc1538bec90cf219c62f82ad1721219e152829917d903c60788a4c90b7219c152885a8e37427c190c3210cf626922b8c5710e35141e7d390b10a0d21de15482ad1a71203643b8bc4807f203401f8c34901b0a84406416d870a05b238dc71b23d9145628a8b0511031c5499347498dae10bc883852924ca13d22a3c7490a8d21fe27e8535215e4bf243ecc5d2a8a36c243dc2191a35204652687c114a11fd63fa80a3014227ba3facbd3013e28ca39dc51b0e76169a3e0ca4b0d22280a3dfc2a917dd1ef615a82af16dd1eee36c90fa8e530574059946306f2494413342fd856a0abc6de8ad916de0bf4ab48cfe8d631ac43e086468e372044328403f856a317a003c03f000d194601f87bc8a8f00fc2a34647807e1efa2fcc03f0e5112fe03a80dc87971fd46818c65073a4f1a1bbc4a92236308a18bc317218503c615989dc81c7028425f865080bb4c0402e80dc804300840788db51a6e073c65c83430e363652010c5f900421eec1e582a901c621d2098c23f076a057c36b852d06e618ec3238379213e19ec19086c681c703449f784652a2218f41578b3f15fe07640eb81310aa2038cab6817486eb0ec493e8375082e13cc1bb908290eb0a8463043cb8f760aa43dd8675004221d406883b509fa21ec15a8bed1b7a08fc1e5487ba8de21de15a8bec90eb0ad41508c5e901b0a9469c431587360c523ddc0f11a750b0611f83b502be4ecca259543035e0a4439380ff294a0b04277961e8ceb00840788d3d0cea0ad46dd4375882e0dd43c9c437210519d669e82a905422fc4a888c628bf30654078c0f11b6a00840c68a4b039e32e484c8d9481e300846df80f10bf20634a3794bb0f1e293c6dc940d2a6e)) (q (ReplayFast.packedGroup 6 0x64c0c384d309f213ec9948ca307320dec1a1818910921e74311880d021a049c0c1818119d60aec1f48791039a08ec13f8295188920369f782a118891ef6092811f02b21ef23eec52708c255b421b81750f8302b40d6472596560d1c39247bd823e06b408480a702ea138404b4747847e5422387c0ad0acb00ec3bb451582120094053877683d7224c820418783d6061ca698c910aca353a0c3c1eb29a6064c29385ed0d061c3c0c393e12a721ef43a385148f7b00243de418786ae17b49aa81930d06149c0c38181019a07b43de836d08ea12bca9c82c506551ef62f6935503da0d5c28880ad0eee47f402387bd259e07e45a082a516191ef637682688e1f17b4293847127c254e4387874788ea047c257470f8bda11c49f0953906a24d5434187dd0a2b04243e087770c46029c5c5839106c911c628886d50a4e05743de847508ae13d20f5c5190326123438781eb08e24f8428a880d0e8d1456093852708ea2042238c4710a29203628c818703020db440686a51f15203640683990a3254243c6836f048617ac30b881f065e0cdc8468843096212aa421c017056a0dec666481f86a20f6a406c5190f1a17ac40686a515f2210c42390750f964adc3fe87c71af12036233935e8cff11cc33f41eb83261c3c293880d103e0d041ab85ed1f2e4d540c9885b27c207ac43387210c9a40dc10582af056a2c62433d3e1206a05743058867024a060c1408159015a1ddc023826890cf49f41b5942890b7064c1b680cd015a1ddc8fe804710b61c847c380db1e7d216e3058268901b064c293880d103f11d408f88119eae12bc25886a50ba920360c9870f10191ef62f68f9726aa14441b687bd0f261c84041480d8bda4d5428c903b0a6a188c3f3883f15f21a943de93e106a21f043eec009015a06d486894570eed1f060848777014e06b491d47bd8bda149c0c0836d0f261c8499a86110d3e1ee623984ae8f27182c3c6c0ad036a09a2387c5190d061c3c3a3c3410e4a56c43d1472587320abc1df837b07022caa387c23f2a121c3c1da82d30b1e0d92341c23f076a05742f68683050240d4387c11f27dd1c1e2738f568d6311cc34e433986f60ce2350c0a70e491a0e0ae823f075e1eec341872128024cd4344c6110d3d1a0e30586df2082163434f46418c16424231cc4bd1b5918ae2918f5721761292304cd2b1a424bbc64445f783122aa22f6d4012082182c39045658b2e34c228ad1f10a2a0a8460745158732146425e87c70baa2e2c3f487f30b3a41d439c82a1182e30341c086e70dd219c434486830bda23bc3584471a3e20e6432081c687ef13e427d8ac682fb05f40dd43d382b20de21e5c33b0ea50c5e1b68125049f06b40ac8792826b05a4010803f026a1bec27280f10e5e182c36a83ab078e093c11f86df28c20de42c68cc2849f003c078803f026a008412783cb2b760f4c36593bf112e0c5c14e8c6518222174623431796e6146418b43d390de280a1e5c135049e008401f80f10f7e13141d583c70e5e182c00793bf112e293c6bf83cb06fe5184175824104d22dc4ab5801303d23fca1e5c3cb0a6214646e0431787a61eac5924135801e063c0788021007e1b540af8135047e50ec18b80d1061d0c5e01f80f1062e00849df800f0d8a0fdc1bf84c50f7e18e48324135801e0c5c078803f026a216c1bfc34f2aed0c5e01f83ab02be03c401086d527a202f42d7837f047e0c5ca1d437f86fe03c401f95bb10b50dfe01080f10f7e131401f800f08e24f4405e85af0756057c9df86d50d8e19cc33d86f106f209746dc82a5188e02847c9431f8a32074a0b4c00f031d03c601f80210e2e05a46d880f1063d05a6007803f00421c4c0788a4f17de13fc99e87570fd221a49a6413582d2293a078c03f078a04d400883c300421c5c389800f031e4dc46d9823f0daa0de428a87bb0aca57c41bf80f08acb2f8491695308a2b0fdca5c908e87ef293c1bfcdc1101a0f2c6bf416989fe0dfa09acdb3001e00fc01087130e2e0f1423884ff07864dc409a816906ff21c46e04169a11e185436a81cf2a8e1efc1bc93d90132096417c80ef06fe13fc2fb816886ff294452683f70f8104d6010803f0e2e1c4c007813506fd10063dc84cc87971fa43ab8837197904d60078021007e0f2c38b83c5026a0be40d9885a826b003c09a42f9aa064b5c17c43cb8e2e1c4c1e5837f9b66225c408837f1b82318442e82a519750f2e38b83c50036216a1bfcd7d1b061a44623401b8366422413486ed28f9003e010800f007e144437d801b0c550dde0dd87bb035e0a3200dc021001e00fc288871728021bec95c889902ba1b54add837728760d3c1e5801b06fe0b8a1e5c03f001e008438b837728760d3c1d495bb0a22500437d889902ba1b543bb93b106f20dfe11d824f1b66145456d8cbd17de34046e0815722360e0c15d839d0da256321bbc021007e003c28886fb0c110b8e1e0834f208d005600a80090211093e3e9803e801f008401f851105c642d4a008585049e003c3bb815d0daa220c42d80ad04ba50ec1d4832706f20b84011840106a50b8e12782e30aca36c2171c03f078a093c01082e32082220c42d80110e8d0b8e01f83c300421c4c127800f0eee22640ae86d51106216c30880ad04ba0dfc1bc82c507ae1c1a127c021007e144417190b52b760a1c00787771132) (q (ReplayFast.packedGroup 6 0x162413048c783f25764b2048c5a24e514a461c109114e4e72460c7bb06a922fe45d869c917b47c445c8852917713bcae083789173146441783d106b2343455793ff156d22de27e84fb189d22ce54e8235151522c623995c1105752d402c45bda3e220ac42981c70d221fa455385bd15d522be090815900ad20ae41585350fce41c42d38ad70d222b422e5c5cb2c010b7615d80f505b9222607c84bd111214c23e4c4ff0f9122b600a90cc871f0e3c3e348ab8a4a4c9a454c7bd07ad229e094812104fd228e01c915c914302c442148878e0a221a44fc39907262ae244dc6450ae60d54a22489981ee35ea446c88d1491225e50485a713a1223652192ed1401222e28684c6910f158c2dd44db8a4a136a442c4ff09f22882441cd35192a5714514487d99a636b4ae28a6090f71af42554871a98209a2344c4df08e61bcc34490b48ba3160c2e84781847e1e02434c04322ad219e15092ef1829216e6ab8a2d106e327a429cad7155a08d4579484386da09fa3dec1612b4d040608081948f7312f4568427f84fe02ac01247098dae08fc384470f8cd65902300d4b50b75061e03490cc8223146c9de410183261ee408888570202210ca69410182021ee428881110dae057430091db27c2061c3de881106a21c3c919849f0ecf128422a942c8c031ee408885110a4a057406681810c0205bc35084570ecd180608087b9022206041dc83170c025774a1646018d661ae42dd88932082163413443178c023e5c820410183261ee408883b90ed6168c20c8317015a06fc080870f00990c5e18b83de902320444298ce08f73064c434811110b60ee443387b928de539424394ed06a21acc35c844908ce19acb00961d010a5902437c4bd18ad21a642d93cf0221219e42d81110fc2064a42dc1930f72534c0888843a8de20ee15a82a118dd207e3e090629023214c3ec402ba25e00aa3dcc7b903251f661a18c808f731ee408883b928de121c35e87d9239e1e8a3f8cd91195608d46bb47d9854230a43388c7486d343fc1b4472986aa1ca23dcc7b91922353c11a8d308f8332446a7868d1a611ee608883b928de200c3cecc39054a35223bad52b029d1a662aa82ca8c071e3404245db8a9216ac1f684248a970dbca044369857e0cd21aac6130c06016213fc27f00490b9e35f86b722a10a56aeb92ad084909de43d820283071854847877504cd04460c19463022202cc13b81930a4e1dac9a2829503160dac8e2847d27c21e7417381b306aa132c04294f700dd0d56231818285cf064c293818b06d6098213bc11103064d140c9876b06d9060e0c981110ed6149c0c182e702de029c056879d004a0db41ef93e106d20dac13b85ed0d2a0d543e081b3270a1f621aac4cb26be129c84a84e684ef4f84293854b06aa06cc17b82770bb64d7a2a5c7f128821ee213bd3e10a4e0bdc17885db06aa48ec257807908e609dc34c84670a9653ba100d04d201a416410091188fbb0afc35f85568f830bc41aa807900de078444982628b6b1afc2da42e78306064c088876b0fba0b9c1b681bf10221f04265481182ea137c29384a685cf149c3b582e702ea1ddc0c5836b1022132cab68467005a0992408c17509be129a173c17509c61ddc0ae82c10f3a1d1c83f81bf05ce09a23eec183032604443b5852702021e743ee84cb06da0f7c9f0836b262211f420f827704c206cc45592e124751f760c981110ed604041b681930a4e060c9f084ab094e139c239909488ef4d1c23b427982ba09e4130424f8cd209920c1c19302221dac0c081870306132c127817509c20fa40df87c1883e104402642e7a34258aa0c1c11103261dac0c08187024a060c173871d0f8218e440847c18326061c088876b024a060c0c082e70e3a1f04a6988108f8304440c9876b0302061c3ee812503060b9c8f883990f8120467c980d71f691f760888193049f06041274471873211c23e0c7dd0c4620ba238c3a318350fa609281ad02b2025a127c101049d0b9e0ae8777020217b40ac82e70501061e05387c08223061c0c9811108e220441f493ef0d0520460c9852702ba1b5428885ed102213d4257953908ae4f82408c5ed26aa132c23988930fb3204499a4471830e064c08893ef08e20fa4341c2a118ed11c60c3819302224fbc28885ed26aa1a0c9f083b1019a114c23880ad06ae07b40ba832b008e5562341c5ed2a7212aa088c12703020d4412780ad0fb2132c08883e90e3a19e420f94de8223060412784cb015a049c1a88125023e1a0c2f6870f0eee4d543ba90d11022537c0fc8111083a08ca408c4670e411f6631c881107d21c743ec4811815a1c3c77b424f824a047c127445388a60db237ec4df08ea1bf2406d0f7007610923ecc3510cf240aa3cec3b50fb119e619e834319090fa664a8d351aa608d607c883a830f064c0ae81870a1e02cca3185a308ca1c7c1f483ff046916ce231800287ff118c265410587fe041211ac23508a711d47ab42358a4e134c217836d21ee00ec023845308c6184c30180030956453433c85ab0d7e16cc1a8892508b208d4b0e902a89a710bc231800309ea11cc23a90f708a6184c30180592aca16bc25543e9885e149c08f8181021243dc231803b08a6000c309849f09ea55948a684730c460fec851882f09fa13e46af4295824a06040d6827f82b247120c3c5190da2) (ReplayFast.packedGroup 6 0x134e38c88eb036622c425795730c0103ee293824f07860f7c23a8f57095e4f0420e8236809b23dc08080fb020211ac2659371002a0f0c47b881d009a114c430884d1eae22c445d85c7120e4482234c4cb08260634acc887b0e3211a400d87a888d345bc468806b0d7e1742209c81d09560c0e9e082370b56174205bc0b70a320c0c9fb964b0e010c0e8e78846816f13343f39071016e22dc54d92cd185904860948918816f169cb09925715e1013600481b50d0e58fc117401591ee0404026801527c20484476818f0826518c05b803b08d2229c48e8718816f23b405b860d29ba0c0a090c04d08c60482209c6152bbe423c9f083c311da063ca31801b062e09a49aa88c3036e1552090c04d012f040447684cb1aba3bda00ac04d0202048400a8469083e01e403d88ed012e09fc0c6946308ea03fc8668912802b0484026810111ee23b426580b70c1a577ca6e807f012e0054a3140b7899623b49b880030a4610bc05b88ef28c6143c2d184d309ea1c649988473113502de8949249036a577caf986152a061c6431080b6824301342318120849f00240da862a82430134232804d11ee148cab28583236a16c4487806d26bd013608088f7009a4f841e1818f082619ec20f807900f624643588669049e09a41b78159043a048419546b18d621ddc00d91710dfa3d5a358c5230e32235c48e812102b119ee265846b0cd2198c3c691290e0d104e9f0818f26e20f0c07d84130cd219ac43088b50f1a08dc0ef81dd115e2464127857386de090c19785558d6e0162209d3e1031e4dc42918413241610743438237276e06d40db81df03ba22bc48c86fd123a12bc38c86b7062e0162209d3e1031e4dc41e184130b92173422887190daa1554121914b062d1556326805926621adc8e344518a46539c35e86b10ae5104e47d868681f711ac38b866b10c22134310823703be112423980fa809b104c8c8810111ee013433584130cc60f0c233852309ce239483c84a688270134331866b11ee08dcac881e18a46118427391c703e2129a026d37102020f0c47b846b009a482c20f841d0d0e08dc9db81b5036e078438c841311de0c5ca77923b28d254e433d86ef2081104e03690d10aaa4d542d882cb2ada433c37786f683c3148c405806d03c222c425791b50b7610d4998404d88d6148c9b88101078623dc493804d084201e403d84130daa22748e0888d115a114486784750502129412c9522915b047c0ac891a913b025c00d88ac8827148c9b883c30e321b5c4058231036606dc209825906f2246c86744138a46025c46b86fd048616ec252404d88d6249c291937102020f0c47b804d2382104c36a889d031e106421285c90b9a223418b88b100b2129433981f1273e4102275c63909d6567244ec3c3024a18ac12c81b3123518ae343822f0b924342275c62b113a17f2209c52326e20f0c38c86d70826247c036822f036609641bc9583117d104e38c86d707860634a768921046e08bc48885cd036622c2026c46b124e043408083c311ee3bdc275801b115a025c08381b50d0e104c02648ad831a22b43bb44eb8a461c648f888d7124a0904275959c924f12ac7ab91b509cd13ae2758364924b1cec2408c28912f06dc343416d899a1f9c3f490710eae05b2446c1b305f105b6446816d112d23b605888ec92471fa442dc9230eae216a491c757279228aa490c719012613aea7684ea923f433c405837904b208ba48ec5250d7a12bc00f86fc91db02ac05988ec8b97172c19582c70891246ea4188bb0949025e1e188ed031e090404b8527211213cca4191c692334f840c789178d4205bc48ac1210add244e25584a70a4a1c64a9c908e9223155411b822f0b5606cc9b88259095653fc1bc490fa1a2174207dc6b701f5174611b85d1045d160e11b822f0b06480a486ca0914b21a4443e41639b4a058c1528c5a9217332c43e86911829238e11993db21a1228e68992cd15dd223660a8ac51551221e11388a304d119fe113915c8257462c009812a82c714646d2888d054a311442e8c0e816f09a4130861306de221c33f857305c9024e28980b702c6024a429c8b30e76495c4294869a12221a4131427780ea5552103c8e3105e2c7a095d0a10255080e10182771e7e081c80441f7a01a07dc8154909a846542a3d2c2a50f49241e0358063046d24160da823092073d7402c48ffa542098246ac9e116ca20245bf458787a645742c388d487a701141f188ea85970eac93e811f05960f4a47ed3e1031d23ee2318827084913c627888ba91a7234c39d8afb022123e60c0818e91ef0f1408048f5897a356a479c9d7168a2d4c2838b5091e30dbc120963083730ea411f9091119206e430b48ef831e0f0cabc416182c2437a476c18f07860d92475cfd904d123a60d9947d2111239e8b484aa91cb149c0c5812511ca08dc11881b500fd239629396388ad301d42b448e38e7629d4105c3a3041507a697d92e103d24c6ca7c48b3899a1f9c83888b30a36446c6048c21046a30aa459c8b31525082e105882e8f4b2c4c58e92ef161107ee0fd8df28ad315a43d28f1e91b7236c78380db1ed923867af80d91f69236e06c80d71df107fe7af81ff2019235e464826511ab034c30b48d394ea299c3488a6e91a345bc03484aa919f0984464841a919b56646178108919754a48fc48c984ca)))) (q (q (ReplayFast.packedGroup 6 0x6dc36b93710cf605cc358929108aa13d48f8809309362382358c1730dae08cc03cc46b08aa01e43de86a08cf7003408083ad078e236c2ba85230c8a1c2c31f8559031a11ac20f83f923e2024c100c2011f6908165188dd11b1a29641028da48ccb12ac252918b0df918ae9aa86f08b8f08fc84d95f303b6240c1eb45bf83c616fca8644c98db61c62185c54103c60c2a24ec23f10d10f7642d83dc84ff1504985827e864701a4867400d86460404006823f099224249f7849d024a047caf9884289930f140089371031e13242338719075208fc36a82810a221b943bb80ad0b8e117e29183a9047e22ec27a85d1019e117c1eb862b096d174629191670a821924a8b91e9095d13262c783c500220ea411f800306f2174438c863d22ce12dc06785bf09961322315cf5d0c0116fe16381e50b7d174600885d08c03433ca3484ae8ba30ea411f800306f21b942658777015a13242e3c2c507ae1a84289c1e30a81132629188bf1176560c253449d801a04041e2801126e20c8c29183a9047e0634a8880d12846430438c88bb0c461b54a41869d096228c41edc4cd0fd21d5c43e851917160f441ac8cf90f92286a191c00d220e1ae435981010c32033c05f86db047e24dc38986d70a460ea41e29371031e00441bc87291176433cab98f5723e212c426687e920ea115c3de8173212217ac45186e906b20e1c9a18aa8806747c40194313862620aa047c6d7099100360478467001a0b96159829d18dd0b5614e90f4840b146410241d38126074c96682b315d1074e614873b1569024eace873b10dd00ee27f81d2801b023c231800d058600ec08083c5001a03340c685b5012647e48fe92a104c2540c1ed4093801a023c080818d0126119c231809794622e145be86911635024e006808f007616d426687e920ea119c08083c5241606349b8845708ba118c291871305ca235428983230d7213d424d8425012e174a01dc08f08c60034161809302020f0c1e2800d031a53f401e803900760984a8186008127023c231800d01260b0e0d0803281274dc4047846308ce148c08083c3001a063493e93e10b8e0b0c905849d14620b541b28093086e1c4c998862305f32e141e88b3485ab12c48e083c52416010c2e8871905f20f6a161c101078649f4092811f27c2148c0c69371078a18ac1b28159086e4cc48da869d09be22ec161842505aa44ca161c2c3064518ae1e28041008a010c212862b0e320be4300462b87860f14ab185d305aa18062da83da8b8f04041e1818d011e118c1e2800d07d2171c25883db037e09a4130877b28f91746250871305ca144c22a849e8b8f00342da8ef687d349f408f8365086e0fa22dac4bd16cd15f62be95cc8b5716ac25543dfa4e2544c15f953e834313ec0d08a6a87a706042aa4323904e0f4c937915c812f0b543d2408f8202003404b8085017e000c291845707be1c5c38985d908d6168c9ec850d011e02c43de836d004a01ac1e2964106450f7e04b8101001a02141e285b50e32213433483df2ac2093c035870e87bf1c641e2818d03024d7caa7870f07bd16d608083c5012e1174291800d010a1c54a7382e50bb211ac0f486b30d7259041aa8b690066160e291818109961cac253836d016221c2191c32311a51556617881d2a6601a48a5956122de4b721f7d54f26bd025e0068085001a04041e280970e2e213433183ef0e1e132c0f043ef96d200cc0c683dfac3a0f6e4f1824916510c8e27f81a11391025e04b846a849f2da4019421d961e1cec534403396361cec538401595e21cec63b400d802a00340318101078623dc9b88323185e56640c791452ac245bc29188c92112098410e80330dde0f6c3dd8515049e087c1f785b487b7207445d855486470054006818107b60f7c23383228adf13343a280dc8647018c03f81b5007209a4303832287bf0f6c00a8181001a018c47b846707bd134e1cf8c2888d31334209c7e9081b1d5c43e43df80fe06d401c82690cca548c9af43db802a0604080800d00c60f0c47b83db081a01fc1ef840d836a00e4130826906de5284195871903be18442b943db801a040447b801503020f6c03d83c307bf0f7c23a841f1ead0f6e031807f036a00e413483db081a54849af440d920a42749af40b789621a9405b4323a6be1adc35f84488607133429a84c10a3235ba026c30326bd003600a810111ee0134232800c81f711cc361400da6e20f0c07d800d031e168c127c24f06461c62006c40d001a03ea206c0fb26e20f0c265840d185e063c1278468881b049c43d87190c2a0c5eaef845281f7118c2658412809b01342339371009a005408083c311ee03ec0068c2f2b32063c127920b06461c6420684d30b9215cc3dd914b062e5622269c907276e1452206c363112d0c8e61786bd123a57fc198424fab3230bc034953322de55843dd88c904c2422437785150646103438c400da6e2049c0c685270786033400683df08ea15bc257810724161adc9db82d50fb900360938527078600340da8687045e17242e6857308961eec449822529ce1c6207dd371009a005408083c311ee207412780fb031e134c0d9822f00d618aa269d20b0a46566446684d322de01ac483822f0b92173412c88b106f21556ab984ae89a71bf43bb84af0e324f0435c82370b9a134a07dc10111ee013400a881d01f5) (q (ReplayFast.packedGroup 6 0x53c5c241a582020634b17800d02c603ec0c080bf003a0eac1e3937100264c4cad9935f04521afc04b821f060619b43f487ed0afa1d5c3a18099097e05b20b1c0fb03020074006810107560f1c0c68013262656ec0b181a50bd6182c233962f26be1a9418187e920ea074c5c68359073e0e8c3748c2a83a7375453081f51b25058e00e8467020200340c6837f2b7603ec0c0801d00264c4c9af86a502c658bc0e981e1971a0e7c1d18c2883a73c0c26582ff00ee3d7a0b1d5390e5d053e14e8c7681f704040a7800d003a06340e9952501f5053e080800d031a0dfc1d585270316043400e83c700264c4c233816300e2221c11082270c1658bc0a78519041614d43f48a090e9e31d20a7c337029e078441484cc83c3364c050964c82c7007400680fb88ce03ea0a7c337029e13343f487eb10b61d44539414fac5e0c0c260892281f7132c6ae88e0812f1adc35f8312807b03ec255401d801a004c00e80bf0302025c038846b0842107c1fc8453007a01ec17285b50ade3ffc8308f6320b1025e00e8181001a04041d583c7031a004c989846b029e058c04b81bf05be0ba498b836c82c706340b186cb012f041c04b82b300ea3c4c14e8c5501ee281a0b1d2fb012e1164159829d083a315425e8ff2829f04040c6801d030211ac066800d0756149c9b88013262656ec1bf814f02c6209c21284b1099a1fa43ab8205054a28c4486890b189a217443e4163946208cc47393c121a212c42578549099a1a243f387e911d620fc3ab809902c6116c486414f8b9210742e688b11ead0076080818d07560034009931326624f8421b836508d60fe400e8421083e01eca7b8201238e28c42da86390d4a082c5c682b3073e309a00ec01326620034080818d075610dc1b2852703164f841e3931311b6010c0a781e9012e0acc00e8c6e829f28c4006846b021a0cdc080801326260dfc16581e1096213343f387e90fd620fc3ab8751029e058c07c890a859728c4119841d11c2471c31c86a50416134c5c642598b56174a0d0c1a111a5090e1938892802711740094229874e1b6435b83d326bd0896890916f04c106960319561031a221a0c8ca5f19a206446ea4105903a041426584731ead05b659490c513c5041684a881d26bd010645a9431078d00ce5c289e3063e2d9a016c4bd1aed004e0068101006655dc01688fd06a6004c32c94e90cc244ca009c033005a004ca92808508ce107c00681012aee0d4c020803d038249c4173953b09550106016800d020200ccabb83530026021423383f9083e15d4291862304c209a41b7836b031e062c2f482f70b0a0b9c51882010b6a18e410583d10566309a009c02d001a0404019957726e205b4009891903d20d4c0d294e10c5e18d4233865d040e098c8ae836f0082011417b81a9020a116447941a582da00b40068101006655dc9b88353034a081e1e0885e834b00b40068101006655dc1a981e908d6188c0d28a3108b20be20d2c523075a1c2c31f81a5031e51440c58587094210920b6c00d11b500b6016866102020034add8033040e004c016930701320dfcabb852326e2119c32e91f711c60964873818f116a56ec1d5891b05c612c4397810507b900b60068101006655dc235802d0b5208a42e682e70c9a04ae1219490805b081c235803300260404006837f2b76148c9b8812b04be0974471841f02da46cc01690950d1212920b6c6d7075a246c0c7412b8066081c0098099020200341bf95bb2aee4dc445a822511c6010c0db82e723664254165812b095628c4258816c85cf0eb42a24225807219fa103c033044a1974132826906d606d41034225801a04040199577044a16a4114857d04c20dac12181a50c990896080800d2b7600ccabb852308d608940c783c103160fa409281b511c50896113807b04c20dac103c3e9031d07261d387ba8067072401981010b3600340c68467010a47c4265809311c1074ea7588da839300cc33081c9006618d4291937103a600040db844908aa11cc93141d38392040400695bb006618d49b89585069e197405695bb0c6a166c29188b504c6119c22a836b02e618841f384f50b2222c20e4c101001a56ec019818d11b6119c32e90790f1a537437e807989963d5a019c101001a06340e99173006644cc2d495bb0c9a090c2f08263266a19ea019c1d3236645cc080800d26e2188c03c841b00661b54a00933504be089412e81c9074e49720e4c18d03920d4c1e082e083930f1c2e083910342081a019c079083602b40e98101001a00b401991730d960e9c0e48263123204841b7824329de0b9c19a403380f204040c680328837074c8d99173001a040420d94010a22541c1b583c705c21a7a20dc1d322e604040068523005a23ac132836b04860f1c326841b0b5e05d426f84a508d6107c46d407983a646cc8b98101001a191403c9401266a097c1128231069e1a7a03cc101001a06340e995bb0c8a00b403c867b8366188c8f888bd01261cec4594079916a148c13182430c9a05cc03c93da8c8b236c8d995bb22e64a4432294010cf606cc34f467b8eee50048eb82308c8b45cc01688eb04ca089c96c41d3820200340c6911d0a460eb438586450c7e156433d8033a3e2074c019467b820200341d6863f034a19ec358c5cd08d519ee080800d031a447429183ad0e16191431f8559034a) (ReplayFast.packedGroup 6 0x1ecc04e80a3014203542fc89ed01e60532104c3c5041105f6150817c85970e1416e42c387760d0213fc3a7229509e625a856c84470e7c1114277872e227a09ac0030269093e03191f8848708fc78c4215875e0852115c52313b108a61cb86a8844b12e4399422382321dc210ec51f1035085e30586f684030e0428c801727da0d1c100420b86860dec00b420783521bca102c4fb09f235d2100c20114e1080e08984f9090108061c087e90fe641d439c92b70dce17dc1ae83be83ff298460284331b2507e625e8da883eb12f46d541e990fe4bf42fa84d7107107866d286911b59074e19e8bbc83972f049f88d20837719c468641b99a921a446a841a58d2e1bc20d0c09908b5062e00195a10006519a0bec2a505322f220b1c47d0eed053e8e1883b054a30e2095c1cb008e010c3bb410580721592080c523259503ee68c8d1f046a321a076c133002d013611892b5046d00de11f85be805722ec0474013ac723d5a006c0fb06fd000e01b810100264dc400683a928760134015823f020a063c001835302fa0404009862d0055000ea1d83a9047e4ecc02080ed2a8606bc875822b294a119c0014121916a50c2082c7bb28960d4a026c101001a004ca1d83a9005600dc0c7862d27ce08fc10d81d921d618dc3508f5d043d00de0099511005704040068013287608fc0158037009a063c05bd4630166233a026c013121200de0158101001a004ca1d83a9047e57cc01b80d1031e518c05990eb000205841eb4037869e08fcaf9909b0752459c2a0827f0b62086c7ae812b00b100ae0808013075201340678037005608fc46588fe805700dc026810100264dc4006848d08d60fe4015823f07520de406880cf019250ec0c78105016e09e41a9402b916a0c046fe8edd1d8e157c10b80550b3200ac1f84105a87608fc0dd845d096d02de0c780ad0d4211fc1628352806f040400983a9047e0134068800d031e1d1c1eb8f5d26e256eca1d834f117607cc067837d0a46123423583f908ba12dc0ed821b0446180431b91cd06f23b747638105006e185a026c1010026150400691670b6201344849371075208fc0c781050372232c05b41058daa4cd42888242816f50ec8b389090c460df419b83a9047e236c9d080ad02e60de418782b908be0b848f888210fce0be405b82b31a2227c457640b7a0f622e2026c10100261504006837d26e250ec1d4823f1e320d3c11088bb009a17449d08378809b04040098541001a50ec110834f047e3c648b3837d26e20ea40c688bb0c46148c9d08455123613d425884f707b5004e0098463009a02140098463002602dc006818f0166132c6ae801c816f00340808013009a118c1d580b703020fbc26581051aba07fa082c4cb075602dcb0e801d089a160a05bc5270316236c08f81251141024e7b380db1df90136009846300261194049801302020034add881d016e55240c7804d28c60d3c46640b78026003408084cb2b76024c40e81f3019a239c05b858326be184c223884f1aba4184806904d208641641fe9296816f132cadd881d020a0b9c30983168127004c21793310026119405b801308c6040400680932b7646cc84a818f0166132c46d9079095502de00984630202003404985232b764efc0c6837f148e55943118d5d07b5024e29183ad0e1a0b9c30981b72bbe09a405580b306ca063a03ccd931baa3e9c530401d9ebe036c7c940138202003409086cb00f2007400980932a2655349538706812701e4080800d02421b2c0f4801d031e024c2cd8467099611dc8f8914d03c20872049c0790202003409086cb03d200740099313016e02fc23581a105aa024c0ff841d04ed02de00e8101001a004c98981210d9601e40f4937111b611ac05b814f058502de20e8707016e23820a7c203040e1162090c16300f200740c78121185e55ec233800d0026040498980bf034230bc2919371029e0e9c1e381d305aa20843f68743097e026437e8f57095e107418d8276829f4bec1a981a4824301e400e818f002655b409092a72b5a01943834121802601e400e8101001a236c0a783a7123204841e3923b063601ba0a7c8db029e0b0a0e9c06906220894377956082c7000c03c8085003a063c9b88101001a058c0e983a70aaa0fbc235859b049e0b5426581e1812607fa0e9cc2f010a063c97d835308d6166c12781a583f2575cb20416380f2021400e818f0202003400988db08d6166c127814f074e246409083c700de48e491d414f86a607a44634079803a063c006810100f203ee1a792d90e6901e603c846702020034add801d031e4dc4009931301f6148c22b814f0daa144434484f4829f47c4049814e81f700740c78101001a004c98995bb00f24dc499884ed09c213cc21a80fb2802058c20f95390d39058e99a86112802236c12e825f02c6107411c869f07820c9a0b1c5230e0e1a740f885590b9208ca07dc0fb23e2053e4598ac50b7903ee2588707016f0434275407982020034add801d031e004c989846b0b3601e4ae9935f0d4a47c4049885280f300740c7810108d6166c00695bb00264c4c03c9079016d01e62cd95bb262601e405bc707016e48ea03cd313021a01e426588e080f312c4275401d803a119c07d8181003a04040a786fb09be01e20a7c00d020206340b180fb0302004c989962f034a1b2c9af86a503c2))) (q (ReplayFast.packedGroup 6 0x149c1da87750b4a29cc2338d1c818f534c27d85190a6a0a9c3f587510fd21e0c408835119220e0c6988ce1168603e415d815305b21cf403881a7111e3472019c0c7000602ec12a80070a4e007427d81e30e2e55dc1708033041e18e415384cd0fd21fb43ab8743014a08841a789e6806755dc27d85190a6a1fb43a180a3054e08841a78032844355dc1da95b3020e3dcc2d28f7b11f2236c1108227105a0f52170c30109f627d416a8be4818f000c27d822b0a32083c23383030fd21d5c83a80c7064e4bf4531422b89f614d43f48757018e21fc0528a5e818f08ac06342d79f4e300a12ac007284600720ffc34d1065078e6a88255144d065e0ff8dd481070d3ca1d40078326020c00e80070a4a000c4408197055a000c0418a84832f1ee454184cd01461fa40f4875715d6062c17040838326001c00e8083055a007400180070a3613ec29a87e720e2446c36d8bbc8107149444084fb0a3614d436d83c0800f001c1c88448800f001c156800301062a12003c00701062ba207ec523069a03f422b845d09ea128c41a40fd83ae3c6407e92408107064c3f390710a36446c0038003031e078404183c1055a2efa041c01d000607843f490750a361f9c83880831ba2065c15682b3160d065e28886d502ba0ea41a6804503ae03f405f845d02f60a3408689de81fb075c291828f14a61154887408380060fa2022c1d726560cb408685df0d35001e27d84330326063c00e80070fd241d43e787c3008a1c5ca0086810a2242d430285eb2876057400184fb150a028c2218427054e0404569834f0c62119c534404580060f72013c519150a1f7c57740078326063c3f390710a36446c3f487c302ba000c27d801d000e144438b90b50de650ec2f5860503c2009c5df80a3054e110c59b8427069e0402013c7170a2242d42fd860528761bcc36a83a90a361f9c838815d0d960ddc1b793550106009c19a810d02f602fc41640278c7256ec0f182832b5a564447040078fce41c428d911b0fd241d40c7800308b2001c23b95bb07b211f46034007803a0ea43f390710a36446c3f49075107e000c1d2939126021fdc9fb907b021a1a94122845f063e030405f810f02ca4c8436581e30c4256b446d88410d4602e4013804501b23d1c7b28f271e26065c24282d7000e1d2c07e445f89be13742574459803a1f9c838851b2236000c22c8477078a117a240d1fd231d11f61538b8688ef345c43f8bbe88bf1fa483a83a90a361f9c83883d9180e0a9c5c381d70c7a0a3499c836f017e2f1c1954459803a1f9c838851b22361fa483a8003074a0c7c1e294f488674fe428d8432889313ec219c5350a322bc20adc511266a056c103441b800200da1f8c4671ab90c7e27d831f07df4bf468943e987b237521f3ccd125fa2eb21eecaef25fa2a121edc4bd19650f6697e8c04862f146c18b43d3a41a02945d743c18fce41c488d8d0c863f0c0418f43918a364fe21aed20d014a2ec21a0c52511010b5605080f70076116c26b84d50eb61d643e287d108860b542454327a7920294603431f8fae2ef218dca5d031a2bb216ac5eb05a90c5e25e87ac8347274c4f6888913d5062e28881a2803b00740c58c4c862713f46c8431189fe28e217cc53d00950b5634086f08317007414c800317b1007600e82d503160be405181e9055a31c20f4c4fb03d10be60c58003172d062e0c5801d05aa0a6400182f918050c0625e8be485f30be40c684fb0e762a1217cc9f52a6e2ff216ac2d503160be417fc7d318ed0be616a8003003a13ec28c85350fd241d417bcc7525fa2e5a174c45b17cd0b5600182d508ce0a6416ec4c117a10b5616e818b0fa6007416a42dd800613ec39d829915090b560c684cd0fd21d5c00182d50532031a16ac299045509ee3ab8fa713e908ae4fa85071805027657592fd1505022657a92fd1655018697e8b7e803b02746ae818b01121c5c04e82d500c206342cd933509961974830827b1f6a5524a4e801c80c30274265818b00c2027404482d5000602ec38b84fb1f26083c92b83a317161a94311822b11f24d7a16ac4cd0fd21f3c3e187e70316022438b809d00c20b540c694010d024cd42f584cb0832410c16e82df188618c462d42d58316022438b809d00060b5405d84cb1f250b9e26088f485bb2a3c1ec8a9283c30b7c3f3409d88ce022604484fb013a146429a87e705be000c16e82e715310226001808903c10b7e41f90710a463e249c882df27ed0b9e27d82e5055a29da172c5190a6a1f9c83885231f12442c9c882df89da1e6a16ec4fb013a000c348873b05322a0a0f0c4fb013a146429a87e90eae000c0c5818d05be078416a82ad05b90b7e001818b031a13ec04e85190a6a1fa43ab8691215a0a644f9845b17c502760308639000601841728061013a000c27d8ac505bd0b9663982ad1735027626687e90eae000c030818b031a083c0cc809c85c32a0c05289ce85bf2a2414d8aec85bb27a422d8b8e85ab028405189e883c3281c9a88b9483330a641528c0081e7078462b409d98b6116c5054061831601843e9846a80c301840c581a30a22063a030c18b0346144494094ed0fa6000c05d808900060fe40d185110a4a1c4c1d6870b222a1174aee84a100c1022625e8c5717ca0a6c6d24061821a123426687eb0ea21a4c8068f931f6a066403088130112) (q (ReplayFast.packedGroup 6 0x298427d835d01c31d5c3f485b7080101e60d184fb026a12e428b85310fd21d5c03c80e104aa29845c291af06fe0d3c077888c85bb0acc6884255856637420d1c18f075613ec09a84b90a2e14c43f68743000e01e438b860b0df61cbcabb84c509ba021c07082eb05da09a48ae8fcf01321de42d28fe881c312e4234407989f604d425c85170a621fa43ab8078804f03840c682dd004e001c00784fb05b22ba40b6c2ad1509009e16e8007004e003c3fe87e7107e13ec16c82550daa003c16c815d0a320e9c0b6823f06160a04162879703fe068a0b6c2d902da2a6a18dc16f11190b76003800f0ffa1f9c01384fb05b2166c38b818d001e20fc5428255054e56ec53841b58d5e1f6a013c18d004d01ce1568a86804f13ec003800f05b212e4013818d000e003c03984fb0a3212e429987e7107e4a7416c8719156a56ec0d1cae9056629c20b6c69115d101ce003800f09f6146425c85330fce20fc94e82d900e62ad429f823f07521fa483a815d09f62bbc55483870dd217ac84888b5014e0c2c1bc80cf080901ce27d800f09720b6428c85330fce20fc12a8a9b24ae1a940b68349057e1b2c039801f0af60f7ca01879882db0b6416e40e182da0c6c27d8519097214cc3f3883f253a03840da8a1b0176068c113c22713e9068e25c87172b76068c05182a71f264a9c77c807708ce275a0d1c4fb0e2e56ec28c86cb034506d625c84fb0a3214cc9a687e917ca1f3c3ab84b909f611bc07b845b26c210ec244416d863603840b681b485d3078c4fb41b581c2297c28c887f13e9064614c89f482db13ec28c84b90a661fa43ab80a10a0e4d3417440e182da063c1d5815f000e038411f828101e703441e793ee81c30c6c07084fb01e6064452c401b803600320c8c691141103ce28c84b909f614bc3f487570142116c079416d8636146425c84fb0a5e1f9c41f929d01c2063c0b68191063e06d450e431f8a3213ec29787e7107e4a743f48d0d0bde0c7a0c8c4fb0322141c687869118550646686869113f905b618d80e1032205b218fd0750a3213ec3748359079a1c0a0c8c53f0e320644add831f14b60acc4f2431f8a3228444398a5882db0c6c0708519097213ec297816d14120b561528a5882db1fa43ab87e7107e14649dd850706b21c0c6e7862518e9038618d84b9000e05b404387170a3212e427d852f0fce20fc94e84b909f6286c16a8cf8810f1c5cabb872f0c161b2cadd84c52bde041c1208fcf01c201d47af956b010e09a20b6c31b02da146425c84fb0a5e1f9c41f929d143606d63f3883f253a141c689416d831e057c0b6823f039206d4303821f035e079425b41b5847e057c45a849d22ce0c3c3319576832312e427d8507032105b628c831b097213ec29787e90eae063c1d5831f036a1b2cadd8a09053a05b20dac3ab078a146425c852f0fda1d0c3f490750fce20fc52f8a090746495c38186a5064e06d404c885900e201dc42687e908ce216a0dac1b50bd61ba437183870d0223a450841b584ca09a41b78241036a105c1974327853a278a18fc519097213ec29787e90fce20fc3ab93bb235e141c1ac80ef0e0206443528349057e1b2c039832f05e201940d992a08637001c09a8519149e4d345f74303a2721f9a17ecb9525fa31c2170caed03aa31ca16fc84519c10b765778ad304f22aa216cc3a5101d095694e8ab484732bc463b8dc103ab0e84407401d85522eda003c007003a000c0c5c2a917b105461cb8824803b00740038d2881a758449668cd680f74834644403980ea0cfc0a8401d803a034c0c5803900f6075201cc18b000e063428c80030071062e0038acd0472000c06980070a36063c6c68bd91b264ddc0c58d908473000c069800704722b2c1568a7a8473001c016822d83c21332115ca7b27e22b1a0f4c9cb241a2a8a069c01d0682034c0eac0071b2506f62e284cc81a714640de818d01a506f600e8341000e364c8638519000e14d43f382df1599065e51c920d1955034e001800700732f649a68a3880670cec17e4007800e0074019807b000e00e400e407b8a4e4fbc883864b01a24cc408f81250942128c2358435086e00942dd807b1e9e0a4a03dc3e300f6173421240398a4e0dcc35c86b30c76136c455834127de1f84068819506a21184ab6866b086a10dc59f8059035a434c0de8239007208b2019c033055200cc0698003032d074e15a8d0c832f0ad45fe40d380660aa40018c0504aa00cc15487fd0fe61ce43f587510fce1e1c1cc8003003a001c069835b077a4fbc2338b3f021a0b740e68a73060a2ed2069c1d303a900ce019819703d2001c0c680030a4e00743909401266a161430d80d101a507a601981e9032a001c0bb822b03f20ab418d41f9814613ec9a680a509ae1d6c3ab87c50fd2110c26685f303f108ae28c934d044f0ab452c41e98066000c0f48c048443116c5f441e98006007400384fb0ffa1fa43ab87c317fa27d405093bb03d2110c1ac8427105e188c06341e98ffa1fa43ab84fb27760d64329882e83c70ab452d4197800e065c0c681e3014607a46a741e380062f2a0cbc003045614640cb40c78a4e1342019c033000e06346a88033000e007412a818d09f6000c5e582a7018e534c6708b4307a2188c0f1833701a20ed4148935d06de53441b241e3831a13ec28c85350fda1d0c05187eb0ea2) (ReplayFast.packedGroup 6 0xd249254061832600340fc806080e7001c0b4406182b613ec00380210972145c29887e920ea06fc0068061013a01cc28b887f1509018627d84b90a2e14c43f490750fce41c4a10880f06b208041be83c500c20ab49ff8c0280c31fa483a87e720e20f040d98bfd054e0182100c2fd055a4ffc5cc41bf801a06fc0fcc19f031d005e3408016837f063c0ae800d075a1b5c00381bf047e1c24325871b220d06fe3e981bf153607061528ae8837f13ec09a84b90a2e14c43f390712842203c1ac8c7527fe31ba0ddc7130d9506ce1d68407287506c61e9920d06664e320adc7d3001901b615f83b3069601b2065d0750eae5132053c1b30dae229412083b3057e057ca5a81c1037e0af420b942d06d2476a036d2d503521aec0ef90f8806f0ecc401401787661b5c15f815d06f20904a5a83492a7e150c2ae801f00da43e200ac4c51f9d003600680170ffe003400383bb007e4f743f98739055e145c00a8017006e1a0c06594370582029c11f815d076a512c16082b51702374c3a381b30daa098ca52861105a6008a065c23f27ba1fcc39c87e90f0613ec10e815d0cf20ad406583b502b60a0415c8cd30a220dec19c8d0d0dbe0b6c10b415b82b632143388cd482b70ce4a888d0c819709dc0c48aac806f003400383bb007e4f7415787e920ea13ec10e8015002e056c27d81b12bd20ad45c08037019617ac95b8b86836329d4a9882b50c7a2bb20adc00d002e1a0a076c2bf069606cc178959b25a9032e3058036802f00341dd84fb000e005c01f92df05521abc00a80ed177a001c0068017002a03b415784fb25be1a9415482a101962e5a076c7fd055e13ec81d8623077600fc96f86af043a03b4150815b0daa30a455a8b35076a1d1c85f94a505a5056e3f987390a32344c6148ab50582029a076c2af077600fc27d821d054203b436a815d20fe2a6c4488b1a81db0abc15083bb007e12e438e80ed034620ea076c71d03260b0458d84c51da62242065c2151605029e1c093ff0375005e00683bb09f6001c3fe803f25be40ec3f986af0c461ce42ca8017014d0226a988b2a802f00343fe87f30e7216541548017175a1ff43f987390b2a001c1dd803f09f64b7c3578c810c161ff43f987390b2a1fa43ab94c9000e0eec01f84fb043a0a845088aa9006e305200bc00d0ffa1fcc39c85950fd241d427d903b0c46001c1dd803f25be1abc35284b905520e6428c801701da2e741508337068e2e2442a8088802f00343fe87f30e72165427d903b0c46001c1dd803f25be1abc00b838119060a8460b95310e49005e00687fd0fe61ce42ca84fb000e0eec01f84b90732146400b82a1066e0eec01f92df0d5e1a9425c821d07323344640820105862f8460a40a789f6332c640869105560ac460a8bad2a622ca2013c2ad179900360068d51000e003401f84b9004e032c0d8815b014d06e61568bb282b71b5439084c5032606540ad93350ab6154c2f286c1114a0b7c83241b18196009c003800d007e4d5c39081b1032a50048869334836312e40524117857e0d2ca68841727e5029e003800d007e12e401380a68197001c006803f004e064cad087fd0fce20fc94e8ce117960a9ca408b42814f4d5c052cbcb0fbe353a027c23f006e1eec303821f035e54ba01dc161021100de11f83b102ba424445a80a7006e0de414580cb0809009e00a824b000e003401f84b90ffa1f9c3f4883f20ea00ec3908027059a029428885ed266a013c34a94c311261314235904303263ffc2c983f903621db4897904d07e6045c02d8fe903023ed2052c721007e4a7427d84b9014a068c66f82df19c6167cb2141a382ba41fc2628ed2814b06e461c403b8ffa1fb43a18015000e003401f84b909f6064c01382c1014a00ec36a85ed11221a0461c8b431a620e8c03a8225105e10fc42c403b89f600fc25c81930582029438e803a814b0b7c23896428077064c01f84b9098a3b4c4488b4300ea53ac7af4027801a005401385ed0d02001c01f87fd0fd21f3c27d8c91158634c2013c00d1922001c01f8d4f04f234c200ac195001b009c0068015007501e61568a88807730141568dd0802b00ec003800f001a005425c8717031a01e4add812f098a3fa408c8115157101e65c282a71809005627d84b90a2e14c43f4907507d10036003803b001e13ec00a8079014a068c0fc818d001e12e4107834f044200320fcc1a3000e003c25c8719001a063410741a3800e003c29f81f90e32068c1a482218636006a0fcc53f001a068e0c681a2814b01e4003803b001e005427d8517097214cc3f5875100720b74003800f0a7e063415982e080f3001c01d800f002a13ec28b84b91ba2334c4398dd50daa01e200ac4fb0b36029400a81f9031a12e427d820f069e004411c420f94ea4b3459b41f98a2e12e429987e920ea0d2429f82bf031a068c0d992d505e21a04077816f044a422440b8dae83472c7c0ea8a74802b029428b84b90a661fac3a88039002a345201cc1190071005629f818d002902962cd8517097214cc3f490751baa334c1c386e90bd622d403cc0791a2a4b340c68af080f3145c25c85330fce41c40c68af10472495405f830a8077001c03c820f014a03840fc8bf30a2e00ec5f440e194ba0ab44fc40a5841e068c0528a5113f2145c43f82a714c6279c38b837e814b038405282208347))))) (q (q (q (ReplayFast.packedGroup 6 0x65e0058007147213fc0cb8d7e836b18cc2b340cb8fa6006a053c2bf014e032a043c0870329068e5678a651a55064653281d5186103b66948a651599021eb17800b000e008400687e9010e28e417d81e2810f58bc003800b032e008200dc00b0036364a03dc4b90a320e7c35780ed099e590a00dc00b010e006c039cd29056a363200dc073031a001c005801b1afe12e428c807b099e13fc0768a1680f7002c00687e7107e4a74679401b832201cc03d8087031a002c188800b1b1a1b5400687e70fd220fc3ab86cd032e229400d8d7717b24fc451c401b8692002c29f88f100360acc5884191800e002c039818d0a3228cc6b984bd026a4d445e940738016001c0398191001612e428c81a3099e13e40da80ed155d06d608d8cea83470b640068303155d064628c8ac919da446c83887e710e901ce039819109720fdc9a486fe8323002c11240738442021c0058073034628c40c882d9001a1f9c3f4883f0eae1b340f48a910a7e08aa0d1cacb146e13fc16c407ba3e2002c0438007004212e400687e70fd220fc83a929d00f606d438f81a31a1a33d411c8cd68347002c00687f30e721f9c41f84b91b1a1b340d18d2b189e175415885950d4a2d7c10a8cac8347002c00687e7107e12e43f490751b1a1b34003804b04722f0461881a3001618220dac07b031a06d203dc0070016021c0da8021001a1f9c41f929d0fd241d43ab84b903ee083c03d8cd7047233c2107ca3b1a5655746bc407ba0ea1d5c0af8d8d0d9a012c11c8a1f00f630c45e082bf20fe000406541f7800e002c0438021001a1f9c41f929d0fd241d43ab81f7142e33d467893c90f9a4e343668099176e17ac8488c1e83ef002c0438007004200343f487570fce20fc1078a3b1b1e48340fb86cd195a14fc627420f801600343f490750fce20fc10786cd009600343f4819706920afc5ec801125a627fa107c757146e483418c8ca8836b002c00381b509fa584c1868d80836b002c04381b5041e12e416c800d15962b3c3f49075043a2aec11cc399256e194c5c5421d85b2002c00687e7107e1b345488acf0fd241d40258a7b047e4a7455783af02ba1464003853f15460e1c7b485eb116a0c2c1bc82c505661e5c0ff8a6a841f001c00781b5ac5e002c11285190016001c519820f1b01021e863808681db4a7408c81b4810f002c6c980870016087411c8241097200342ea87e90d4a1abc3e78cf31aee0abc5ae821501da313414b8bd8848308840434239843a002c0038d7f001a1fcc39c85951955089616c8acc8443001c007421d8016001c00782d9159a063469440879462002c51c80070016021c6bf800d0fd21d5c10bd55d1aed083e1c78d72810f28c404341f7a67a2f6a043c00b037e065c0fb8d29001a1f9c41f800b0e2e021c51e929d0d96285a043c717001a1fa43e787e7107e12e428b800b010e35ec44c9351266e208c5ee4087a53a12e428b800b000e33cc043935117b107de0cb8d29147200343f487e7107e364c94e81e39b220c64679407b80f6287a0cbc00d0fd21d5c0cb41bf800e002c6bf4191947a0b644e54189822a0e94b11413381ea1dfa07dd51b006501863468ac2809f0ec40af804e801b145c2f8400b81f6002c1dd800d000e018409995710312053c9f7910701a20a4c19487fb0aa21dda0c4c00d00c251bc09995711076002a099c00b077600340df81330e460df40a74133837e002c1dd800d00c20ee424384fb000e00fc25c85170a661fcc39c87e920ea1f8409994f107ce06241ca82f7167e4fbc19483ef032106fe005800d00c213eca37883b28de0eec003803f0972145c29987e920ea1f841508c7510ce315a0d8c34b2a8106466018671177903eeabf800a80db0afca5a806c814b001c010400b8016003403084fb000e03ec01f95d50a2e13343f387e90faa1f0c0ca80a5081e06449f79107021a1a9424c936b09b22f0c05184430be634ba0c8c007001a018400580fb032a00fcaea80a5081e053a052c517014903ee030818d09f60034030800b015a12e428b85310fce1f541dc8007017603ec389801927a213143528f932bba028c050810d26d627b207dc4fb001a018400580ad0972145c29887e90fa6001c07d819101a20df49f79107078a24dc149836f21fa51da0c8c00d0fa6002c056851709f612e429887e920ea06449a692fd03c5064683a875705ee0b5c0c840fba0ea1d5c27d81b105d221fc13d40ad800e03c400787f5017647542628f92801703ec0df800d00c2083c0fb4009801600240568162841f215c0ca41f9854a323a07dc1bf00c2003400380fb03ef51bc3ce40fb89f604d425c85170a621f9c3c383b9032a04c43f084870d4a03ec61c81f7026903ee3f081350972094c3e084c50c42119c07d80771eb6180cad741f799c2324408c8314837f003403081bf03e3006438993d10b5e113c09a84b90772001c26281f908d657741fc904d03ee51bc0f841f7a01a453c3d990b303ee1b1c2a687790ce60fb488f9063208647ac7e741f7a01a0bec139842b063a457c378858d03ed07e6389872f010e43820dfc00d00c251bc030818d09f604d425c85170a621fa43ab81bf14123e9c63a41bf801a06fc0fc420180e20d3c97541f98fa60b520dfc00d0fa613ec09a84b90a2e14c43f487571f4e0a946e7415b814e0d24944409d814e) (ReplayFast.packedGroup 6 0xa942328a24835706ac00e41c5838a074c03e964f03ab1a446a441d39aa2071603e81c5031a072e28c81cb0f8e29120e5c7e7107e1b3452c41c5831a29820d0c18d054a29720cfc4b9033d022e045801a8137146427f85330fd21d5c9a88fa70135067632386510da61e54946409b8a3213fc29987e920ea2e2c3688155071a00bc37383070ae1022e0d984650136022c8ea819d034204d40cc41a1813647549f187e90eae4d4c04d91d527c61fa43ab86d50a56057c1528da9180206842b0419d804213fc9f187e90eae41d43f58751038a0a940ce419fa7c61fa43ab816527ea072c0cf8d35069e4b220cecd4d1802374c1c693c910d61b9c374809901de1a042f5868f2576344401c8b80811710bc295843909fe05540af86d10a320e8c0ce81d30dba1b5428691d509ea2e2c92b853308da189c31287e9251a1d5c3e781d50d4e369407b845b266e12240458577095a10b20eac13517d9074e1d1851909fe008425c8b8b0a6618943f487571b9e4fd46d2419d8a3247549a8409b8a56057c217819d0daa143427a846d03c6000c21c84ff02aa1b4428c83a303a6075425e8b8b24ae14cc94686270c5218943f488df0eae1f3c07b845b0916122404d866f0aee151a0cec19d03c7000c0cc419d800613fc28c819d03a60e3c0eac69117c5074e28c934c833b000c27f869117fe13fc9a986910eae1fa40ce41cb871a13fc9f187e920ea1b9c340875710d603bc3f58751096634d45b5868f007233ea0e2c51709724d420dfccbb096632c20ddc7e1029d06d627c8c5883670a8415a807d18dd06ae23281a38b46053a0c1cbad19a25044508407d88ca0072004c0090a221b540af8615211e4efc059946300fa1bac34a8697267603fc2a582ed05de22442968557030653b4ab187b102b1067e5f49411149106760ce85190f8e118c6ad419d898213320cdc157022626ac0bc827504de1e220cbc2bb07361b820c8c1c51e2a19b20c5c851207104ce099818b028e0524788418b9f9a050c7ac4133a04e3f240a28f3a812f0cd42bf8096826352643df40fb8446046425a80fa8257144497f812a81db1bb4ac540d3833606743c84041847e0ea436a859b0e2e1bec30586410e5e50ec272849d00824c1ca14830f05c502f615d839f2631029698c8754810f551ca14407387ca1024109406d82ba1c22016c33b0266483200ec01b00e60074016801900161c9c0c98d29014a0ad415782a116b60edc625402d832a006600e80190036002c003871300da113c01684c5025e003c0438fe880db01cc00e801b0e26002c518818f27a21a9403681bf0a2e12e400681190fce1fac3ea8751210a00e41bf8b5480db002c003801d0036063c00c8ced142e145c25c935103e22eda00ec0730036002c06980bd003a34ac15a87e11b1d0076005801b0032001c01080d3003a13f400687f30e7219c4694401d8972145c67a8cd70fde1f9c3f990710e7201b41508c1f19ae0644098801c81a702f40c6800b1b22002c51c800b003201cc003802101a658bc00687e920ea41dc340938d0bd61d5c43580ef2792026407692bb0a7103b625c962f001a1fac3a8803916b9034eb17800d0fd241d43ab84b90a2e33d450b9351279221ac9c69077176e026407785eb0d02424495d8c1f053a2cba05ec00701a60082036c4b900da021c0d185370ce22aba039c0ed000e065c00784b90032006c005818b017a103c039419183a6335a0c5c00f089e1c4c0978087098a3fa2076c00b0fe1034e00c800b09722b346798313259902f60058019000e204405e8cab1a5211ec56640bd99da2b246528d230226146c1bd8228810f046408a8aae80db034c55d401980da002c00c808700e5029615482b517ad00de27e92b6803301b401b80190036002c69480bd27ca029205ecd29014a34a4027818a814b0a84626406d806e063400c4037814a01b400c815d00361b5c0058007006e144407680bd15762b2c1558190817b00b40cf80bd218e045428d8533101e1f9c1cb87d51a42521c84240bd817a41c43f3800d2652081415190f4833f078c69140ed8e2214041038549036900de052806d0032057400d86d70016001c01b80ed15922aec5679613159600343f49075009606461518a7b20fe2a42076c037014a006c00580071afe4f9405e90710fce47c400640a580da006c0dd800b159a00dc005801b003202949ee87e720e24f7c1d09255017e1fa483a86d701d900de0368037003502f6532962727bd01b60368192810f1f9400d406d80da00640cf801a80db006400d800b000e021c0d5806d017a001c005801b0032021c03681ab001a1f9c83881a303222a8c13c8ac6832300343f390710036002c9f2819080db01b40d5c021062600343f490750fce41c436b8acd03aa495405f80ec834b0d340d940ed9b223634626804b06162f62043c00b000e032c0368087017b13f4b09961108f632b2043c00d0fce41c4076406d9b02348c652840b1ae5006600d800b000e021c0c78197003202f40368a37056a287a036c1e90b6e1fa43ab82170fd21d5c00c81cb003202f469382bf02be0ecc36b84bb00da30c414f8b3a817b1c4428080bd27a218cc35a82bd035606920f4c01902be348c3f081e39afa0ecc15882ab16ae01b45e940198dae2294389801906924f442f386bb057a06a40d2858928f9)) (q (ReplayFast.packedGroup 6 0x42c9b8852303a501ce1f280730812100c241416996922cb403d8b52816f08fc05b415b81da131a08bcfbb06de0914835848e800f001c00e40b580ce4a847dd91fd2a05001e232800680634d1423f4007859a042c06882cd021602d40ad80072826045a003c01d0062001c24691d5098a0b34085815b27de0614769815f0a1e10bc27a80eb2a7a23820b1c5c90b9a01620adc2cd021602d40188083032902d60e282cd02164fbc166810b00620df405a8031000e123426291d500364d1493888e0824308fcad440b5816a0652074c15f2b2502d6166810b01a20074166810b076a00c41e3815f016a08fc09086132896008a05ac031059a042c365800727de1234921943f0ef202d446d40318062007206ac0d50ca6195482a40d5a0b6195c82b405b82c6124c8354031859a042c018878f0e4100c6166810b27de0604166810b27de016c166810b000e1234018834f057e47cc0eb8f19051e0914934853a8063001c24682cd0216016c1a7818d00220ed43bc943f223e02d4018878f05ea468c17894d90e3102b60ed85c9046d016e1e282cd02164fbc00382cd0216004424691d5098a0ed40c6805b057e2374a39848112763bda02dc77928e600c61b780e8800f001c018816902b600c609a80ad000e0b3408581c1004203c428686f3216a020c34b869501a200842ff80590b2603c426287bf1f6a10e4223844d20863e4c01880d51ebe021421083f920b241349cd805b0b850706166810b01a20754003818d059a042c0f18083076a55e4092810d026a0ffc0c184cd038207a43f583370ea2501a0f4c1c1205607a482c84630bb107a610c82111ebe4a847ff41c1899a1fa43ab8a470382278a0f1c1d5059a042c3c7871883ab0b34085852702be07140e9c50d0daa10bcad284f50c92190c23981cb9116183c02c41c5859a0344085403d807a129a0e0c1c101ee2d9a0e0c9e302d60e245814007859a042c01f8007032a0ed43b5934505a60c241b241b590963c6a0c4c04b15a9042e0858017001206220d9c6d70a524862025cad1009629f20c4c4b903120e849a493de833f2acc03d8aec8313007423281c082d300e4010400b8872002a085c00902d2042c00b81890a364d242544189800e060e2318d5c8217005c004810b02b71194003410b8006042c1528a8282170a6c57440df89fa13e46d340cb89fe13e452140a789fe13e45004039a572032a00bc0171829007e23184c2802f002401c801d002e2a6c95c8c750a36007c61482bf0692029c3f387c718ad029e1d38f2b05fd007e27e886f2599005e00e818f003e2a6c6378c750a364ddc27e8535172e1f9c3f4813528c641c43e782d918ae03bca0b8c77266e005c614409d89fa06d200fca9b0a36007c504934d172e000c1f0819e803f2a6c24a8c77074a057436a886f18ae13e496681892c464d0c614800f021a02fc13f801f0c3e1adcad291730bce042a01cc1930013002460a800901be027401c801b0072029c0c1815b031a067e09a8183099a1fa43e78c77141201ec27f8c29057e0d249698c75211e1a04a938c56830712e4630415b831a13343f4875714124d4c5cb40a790de000c05381c50a3231da053c18d0006281c15689e88073006429687b7033e008425c818d02b6060c27e800d0fd21fac3ab90750ea2282425980a7279221ac9c69077013203bc2f58681257600e20c1c52d0f6e31d20adc0210972145c63a81830966056a0cfc003031a21bc63a84cd0fd21d5c0c1935310122e3a0c1ca0705f227a206fc0df0fa6060a01ccc2100722c4a0c1c0df001206cc3f08c0a81bf00240d9809d01be306400d85192572305c0c689fb071e303a06fc01b257231d427e92b9030600840c6800d0fd2072c3068a09096620541a480df033d072e25c8517141207169a88b9683074ae40c68c75000621bc5048c770a320e3c0add351171d037e03d8c20813b00240d98c3881371abc640400982b600240d9809b01be07140c1801d07c2000c152809c838b00240d980df0329056e0ad801d0012026c29681950f6e060c5d68cd107b60be466541838136056c3e98194813700240d98183039607140e5813519a63244327801b09724ae4668809b1421072e0df81bb003606340ea872109fa4efc64941bb88ca006a0c1c009030606ec0e2ccd319961a4427f8a10837f063464a41bb831a00240c181b303f1060e00481b302b6060c00d92b91921060e66983db0a3206ac27e85330fd21d5c0c141ab94264d445d7415b801206cc06fc18d1921027650781bf1999022e11880df2c09002600481ab01161f84296801d037607140e5815b013a03bc34084ff0f6e04d40e99337054a369a0e9c1350f9e20020e5c1c5003a04d4a76852d0b6e1fac3a887b70972344c6d58119007203dc0a68201170507163f0818d003a14b43db82a514b506ee27e808b035604d425c85170a661fa43ab90750376029c25993c910d641dc9c6809901de1a042f592bb0a2e13f425c85330fd61d4467c803916cd06ee04580090fc2063416a41ab81161f840d0c2a505322ff207fc29917c5002604581bb00061f840ca801d0a5a0ee436b815f085e00242879463090e13d407f926481370e8c27f964317161a9c35586270135022e04581b30356071400e92b9034207140d581d3003a4ae40e541d3831a06ae00e81c50356) (q (ReplayFast.packedGroup 6 0x1eeca3180b304c22324000804702c2020a053d423001d011695c83a9069a075c1178231008a0d8c210909c813b0d34529403982ba00e200bc23f075e1eec0d780168073163c31e8017847e0ebc3dd909f03ca106c10f82628013006400d84650196146400b803901be002405385350fd21d5c86280391411005e06f818d002e04d40a7401781be063406585190072002425c80ff013a005c1cc820a81ff037c00c801b031a068a065c0ff0073032c1f88151019600e406f818d148e05f428c80090a661fa43ab90c50072297c11a8a448197037c0a8818d02fa06640e382a50195066606f8151031a05f400487e70fd220fc3ab86cd218a29620a8c1950032006c232801900360544231959705460b9a0a8c4cd0032006c232817d0fce20fc06f80090fe61ce42ca86cd0032006c697823502a2352a0bec0df001205f411a8019033204d414c8be88333006406f8199001205f411a87731491066606f818d02fa037c004823500320a8469a417d82fa037c004818d033201be3f4806e83330064166840c801b044400c82cd082600320bec19500fa00640be8d53056a374a0bec019003605462d1817c81bf01f406f4111803213fc0e040df81be2ba406f8111026a054454d869109f20a6453e4151822204d406f801903322a7a088c0df02222a6c36688470f964f72088c01915e1005e00b8c3b046a30ca06fc01d034a054406f811109f231440f0886f099904461d28111105e188c0c780bf2b4a003a0d2c30d02a3037c07fc01918ed037e00e81512a8a1cec27c80df0196168c07f41518b4e41c43f3806f899a18e400cc01900de00243c7801c82174ddc5e140198032065400e806f0216006420785a30f1e053a085c15100de00743c7823502160a8462b4151803a054457781a50032353c1bd8343072a0efc3d187cb03c506963c78c7482a300646a7837b0a3611ec0a88dbf03fa344a085c0191a6101be0c98019803201bca37806f02160062029d1070c9612dc9b880530e11006600c806f2866001c0d281d503d22eb43d08aa883d306943e980071995075600387d3199a0ab45d741a5834a0066037878f003106960379433034a01bc085c10b003106960ea81a5046a2b4c3d08be4834b06940108aef03d2344c18b8daa83d31b6c03741a583aa01bc28b84b9099a1f9c3f590710ea207a49bb8a85022a1fe444a8bbd034a2c0a0f4c1d5097213343f587510fce41c40b684b90a2e01bc08a87f9112a344c0d28b8283ab01bc3e981d500422ba428d91070db61a942c58d0c83ab1f4c0ea80df001907563e98ae9022a12e428b806f0fce1fac0ea90710ea2069444a8b7c83cf08fc84893711181042e11f83ad0dae1864883864b096e158c2e3854f26e2582a037c06f092a0072037c7d300de00240c6810b046a079c09a8a45046a43143af883d1b4a1f34180824883cf01bc004810b046a06343b98a44821701bc0c680090fa6042c09a82e9218a1d5c3f481e383ea1332085c06f031a00243b98a5e80df01bc00b810b0fa6334427e873b054a2a9a037c06f000600840f1827915a60e2c62b41e38006008425c84cd0fce41c457785a718e901be3e9806f03ce08d40f187a115a5079e11a8da480df2bbc63a806f0e75078e542838b172d07563f39071282e3432096c0650259074e67183171a65072e671806119b1071631084c5103d070627c8a4881db0e8c3688270810f0dbc043405380a603b20d9c5052a4d04c68ea8130818f192406340618a0601820d8cd5d2171010695c80408353057c3c0419f802e304a085c2cd021505a6431810682b713e4444414d901a042208bc36b0ae503b61b7832081cf4d344e840c9996a4ddc65840b7886e4cc205ac2b517550256217810081070fec1eb829080e72adc579929d15b900c638b943a80231bcc33486f6800f001c0c98031059a042c00e800700220f140088083016e063a018c01d08ca00c2037c4f91b5500c600e82cd021600c41be8007031e143c0188193078a16e49b882cd021601bc294842f220e06cc3a4837101ce5102037c007031e4d1428780310dae0b3408585250c960714ab24031800e064c01886cb0e320704905803106920afc00391d5098a0b3408583a9031e4dc49a2827f048a01bc0eb82150362043403980bf2c2a02542ae86ed1fea035457482b703a658ca039c2cd0216075c1d481b1042a4dc413f8245000e063c1a491d5098a0a3c934855d0d1e019446c406fa68a1434076949f20d61a5c1f54031838247542628007025e00c47f4805b831e4eb40074031800e063c9a283c526e21c6490582cd02160ea402d8031000e07048ea812f01e2063c1e28719059a042c1d4806f017e475426687e720e249540b6819e80df4d1400382cd02160c24147828b0c92190c1b781a90aba0bd4077806f00e213343f58751275a053202dc7190a1a0704003812f23aa1314166810b0752063c1e2934500b6045c0ad80b503ce0d7c811846302d20124039405b8192033c02d415b851e0a2c324864306de056a018c1d903b6072c18480310aba091c0d441c1859a042c00381c1031e143c9a285b30389072e1d490db0512076ca2584310395074e27c8da8838b148c21788a8838356940e080070c461b2c0e2959d0c7212f42fe811319f10716166810b0382020c23184cb010a23820e0c719059a) (ReplayFast.packedGroup 6 0xc6c5409b80063732044c0031b95020e0018c6c80fb000c5fd407b8006359a03cc0031aa901ce0018d6480df000c61f404d80062f3a025c24308ba54c2024c0030881011631e9530802f181c9b88016806f000c65c8aa5023631fa019c0031a8500be00186210315007e2748100803b000ca2a401b82b21a84130400f8006003a00cc0031a0d00560018496801f4b3c143400d8006073a005c00304ad001e00188571a8d000e00380190376000a004c8b5003d000e0058009005e146400186dd09fa00cc00684bd019200745d2400d8066000c0178519001600549a8838f1749000e0178519001600cc00184bd269a2e9425c8134800700cc0178003001a063c27f85190a661f9c3ea800b001203440078135006e508c00c801b09fe146429987e90eae002cad2862317160f441ac952d18f900de9a88ba6801f006400d85190016000c004848d00f6003c0d5848d27de043429580d1085e057c1d486d50a1a03a427a86f308da03ac23c83c50932499433e809b06f20cb414284e6801f03440af80f30a8206a40078c828067002c0018a10805f002c0018019196e2854017880919a900be00c800b0006044450a8cb7003612f426681bd0fd22ec43e78135211e1a040d9401d85e614d2005c00b0306007200ac009026a0bcc9f1400f847e07240f28355116a007c0c7400b801e146400a80030016003c5228003005d003e0058249001d00be2cb8a5e803f057c1d7823f21220de405880ab058a0b4c2898024801f000c00c8a49046a298a005c00d003a4ae40058519001e00bc00a8135003d00be3b98003099a1f9c41f929d1435003e005851900060054abf800e802b13fc3d5400f801e002c00e8003005e221495c84cd0fce1fac41f8751002900be007800b0a32007429987e70fd620fc3a8800d2572005600181070a32002400a8a3f14860acc4ed932103fe049c5694015826a1464001800901f2219400a89f513c64c840ff812701cd00560788014801f1dcc006801d091a003c95c801f8006089a007c0030012006411f908f26aa57c478c9207069a23e4995400b80160eec006400b80161d5c037400d80060652005c01d001604d4001801911064ae4862800300320382005c00d0007006400d84650016001c00c801b000612f42608463192d000e00f800b000e0aa400780030169003e0178519003e0e6426687e7107e1c0c31182a9055e1fa483a800b000e003c03d80b50016001c00c801b001208fc2d080b300664b1c01b40338112320a017c01f0032002c00382b5199d007e017800b000e007c25e818d1915007e017818d000e002c01780330a320064647801f0e3e324c9bb8b9f0006071200fc007005e002400c801b008a001c00580090032006c0178033001e01ec00f8c78806700640df402f80fa00cc0058007001201240178009000e002c01980490a32006400d8aa726ee29e409a807b01062a82017c4fd05b200ba024c01900362ab46678cb70f42080c5d88083190900ee21791dc806700cc005800700762aac65a84bd061a08b465f403b8032006c01980090b420124005800707b6002c003822d0075012600480190036168400784b9099a001c00587e720e21bfc01dca79055a2a9a019c00b000e006400d8009199e33542d082ad1761002e00c801b08ca00cc005837b0686006400d8009007614642ca88490f3e1e8c31190750f961f1c02480030096062406895a48097002c02480070032006c0048045286d012601d800b0b2a1e8c3e593dd001d0116a1180488077002c00c82b51ba100ce0058177286d009e335804c801701f401980270a3200ec11a800b097204d40c680450f724ddc53e402f805e003a022c00b0972003c01d8027005f13f4172400b80760e1c11a84fd0066009c28c801900360024299802f0fd217ac83a941b0dce1a2c3428045031a012c28c85330fce20fc83886d10016055c1d2930127224c549fb80d30182043c2ce85dd0339011601980270076002400c801b070e00bc2f5941b09fa146429987e920ea1f9c83886ff046a0634025403b807612f46d284b9026a0ab4180403b8066063401d8ae9008a00ec001816c808b00ec574803b0012006400d84cd0fce20fc0b680190b42020c039403b804e0c34116800e806701f40198027046a146401d84b9026a042c697403b804e146401984fd0a661fa43e78387005e17ac11a86dd000e006400d80091a5e4ddc5e18135047e02cca3182670cb6072c0238001075e00ea019c07d008a009c28c800900f2003c0538ce32c9e34cc0e98535097a00cc56040a7800e006400d80090326012629383b50daa143c0ae842f08c64fbc06387bd09ea0124092820d206a02a423994bf0b0a0b4203cc045004e006400d80090cb6338c68685a1037101160048193014e064c00c8007091a12e4022871f0389011625c848d0012006400d801f81a24fbc1848123023a105c0548105003e3bda013c027046a00646d64027803206ec013804500320634578851b003201e43e38dac80f300643f390710ff23452022c019008a374c00c801b0012020c1568c06808b00646e8818d0012006400d85a100f2146c00380090032006c2d0812b0c7213343f39071008a36b40ad8b84804f00640138d5280671fac3a8952b0065009e00c8d4d0032006c00485a1004d020e1d7815d047e)))) (q (q (ReplayFast.packedGroup 6 0x71a046d2fd02b101e632f87188093062c1a280de808b06bc02482a9055e05b4022811080934f94024405f8cb6004401f403d8146027c085402f9f023dd409f8ef4805b0cf43ec401f8542084a00ac2a101950046016818d046a0034008801f03fa0054115862106a2119c26581b12051007e00880bd2ae211ac01680bd0832144400883b90dae00340af801f024e047c092802f007a127c0158425029a04140ba8091004900f621b81ad020a1d9c212402f805a06340c095710a2200cc1b1802f086a16ec883883a805f1b5c293815f09ea21b4230401f805a0044ab8818d00664fbc41d4011805a06341138467005a00bc288818d044e004400f81b1099600b405e802f0832063411a800d0dda4d5402f9017204a01e401e812500e601dc43c8f34807b149c01e4079805a02f40c6823527c2049c2298fdd020a3cd43b4807702de01e421e8f8080bf0034265802d005e0634113835106ae508c9f0812708a61e4c00e401f8362132c016802f0a2206341138235001a149c0af940120564cd49aa8f9706a218142ac8127003d00be016818d044e08d4006871d04561884017835106ae0bec0938fef00be132c0d880b080bf07cc327848d07f2173c829906900be1cb42cc808d202a086c80140bd805a063405e803308ca1e3c41d40bd88ca089a058c71d04564bda016c00d0316003404b802d01ea0292055c29d01bd029636e80958456528a026c24503c100b60ca8239005a081c0ca804d041e0eac006815f0a1a423c30a80950b1a118c13484cb016202ac0d6845306c9021e043819e809b013404f8158809b0564156804c80f703dc0ce404d809a1194064404d87120554016800d1b1a08340d180f502ce1d54ab880a70da200340d182a9053206ac0699423006207fc19b80bc805b013401682ad019100b60ac804d005a0344070402d809a08c403d80a5005a0382071c2a50409038606580cd854a0322016c6d5001a149c0bb83b527de065411f810d09e2520c06682490a1200b2066c4b10d3900b60168018814b08940fa820b04220cec1c280f5106e02841198759034e1d4415a81af0756029493e83c5021a052c0388075022208bc01a861929d9029606880a480f708c4026942300f60844052c2a5042501ee9f080cd032a08941e2812728460ec4006815f01c60dbc16282c7014a224c35f935f09560cc403d8003020e107c070834500ea3c2a070c0e1054a053a071c6d5078a10e41bc832b065e4a1c35b86bf1126045c0db826908461ac434340a586de0b14131826500860db203dc1df1126112a026c04d00f5021e150819880f70034080806f88ce08a4071819c809b55fc04b8155070a4eec0508755010e043c02681f5035e05b415d82330fa60954126809a809b10e405d838527761d643a8875b0e861424050957101ea0e1402693ef01a206540188467021a0cdc0a5807701b201ec0fc8dff073e0292026c19507561c5cabb833700de0434026814a80df49f405f80dd009b01dc233804d053201ba087c0872846065408787172b7607b60f68215054e053a0f6c2990481043e109829902d9021e087820f032a003438b860b0e5e55dc3158086821f065404b838527761d643c2800d021e07d411582ca821f0e149dd87590f0a1c5c39786810596006204bd57f02ee09240874087aa220eac0af93e1024e56ec06695e7010e07b404b42558da21b3c04d402f8e3a00ba129c199021e078c84c81ae814b055419d82bb014a4832084c4750211094619d81828497069403e81cb0cb605f2124c1b304730634079423381ea56fc11c41479ee23e0c0a38f8c826f04dc7e18fdf02863c7209bc2331f8e04dc79c4233827a04e478741b5846606d40a481471e1108ce78b8fdd028a3efa0e6c251026904ae0ea82bb02260e7419d911b0eca1e2c18281cd01f21eb4a38807100ea02240d880df04660f0c1e287170bfa08bc0648625025641bc06542338a22089400785cf025608ca123c29900f9091610982050796067a120c29d026908e615d80f52bd505fe83884d502fd08d60198343046300340c5422d822a048a046d24f0119000e0019500806b000c01a422b80062142114c0030bc5089e00186c8844b000c14342218006341210fc0031331087600189008433000c85b4217800633f210ac0031725084e0018c6a8423000c6e2420f80063722106c0031b11082e0018a56840f000c6c3420580063092101c003143108060018c7e83ff000c67741f9800633920fbc00319b907d60018d0883e3000c68541e9800633da0f1c0031a5907860018c5283ab000c6cf41d3800636820e7c0031b45072e0018bea838f000c69b41c5800636ca0e0c0031b6d06fe00189cc837b000c55841bb80062a920dcc003157d06ce0018ae2835f000c6a241ab800634920d2c0031751068e0018ca6833b000c6574199800632320c5c003198906260018cc68307000c664417d80062eea0b6c00317f105860018a8082b7000c5ea415980062fda0a8c003164d053e0018b16826b000c5804123800629b208ec003166504460018b78821f000c511410b800628d2080c003141903fe0018a4081e7000c52a40eb80062dea074c00316c5039e0018b5881c3000c5ba40df80062dda069c0031891032e0018c688193000c6e140c780062b92060c0031a8d02d60018ae6814f) (q (ReplayFast.packedGroup 6 0x1743a09071013e05e408981f1074e0d342e586bf26bd005e0bb818f04d60034233807702ee43cc00b8039003e0214024802703ca00c433385d7016a15fc26581b104563d6a018c031002e43cc01c801f08ce0214006804900ee011406f83c50c7a119c04280770322132c0d88050808b50ec77e866901ae3ce40e18f2104120732018c46521e6005c01c801f08ce02140068049004e057403b801502ee02fc1418045009e07ecb0591e500ae00c478b935f022a0082027c1e50752057413584670cd6199c2eb83c7016a15fc8f2822b1bf1009e31e800d08ce01dc2328015051e02fc013819127d60116075813501ce00fe051805c804f0f14334864f1e761c3c7948f3308523ce200fc63d08ce56ec0eb834d064a009a00bc00d08ce01dc0bb8017010a132c0d8835300923cd200bc64f000e1b7431e846700ee0c9426581b10c4208ac7ad920123ee01fc0ba918b09be3f9c7ab805a802b1f4c879400982260472001c0090192000c15a803280070024064800d031a041c0018225002204c426282a5055a0f140ac8fc50092032cb2482428013002400a80f3001a000c0524015831a002a004c00b031a03cc00a8009002e05b2004c00b031a03cc95c800902b10056005820f0e2e56ec15380de801708c401981950326002c1548015009e0562005c01f0c9e001c005803f003e064c327800700161d8402f81ce807f07c439f81e88017064c005801f8fa6064c00881050fa60654207803f035e011400f403f801a062c3e9803f04f20752082c7d3001a193c00386dd002220441a884c5026208ac974410384f207a204acf8301b63ce4031841f08421054812902d203202548fe8fc70f4e1ebc3988fd125423fea04acf8301b63ce40f9901f084240b42cc84152032107c8128103012a12342488fdf2282500c7e34095a03e108404a902c82071ed4403912282030a9406540ff878a089205ad335016a016602c80fb819203d6156815881db03e40ea40b58e2e064a02cc19301964cd4820815d217a08fc00686d5075201ec05a86770efa0fec9fd8058805b0324001802d044a08c4037801901e607541c285050ede05ac0e2875520e20ad4019871301121ab4062c011036500b6001822b020e18847eb802d00de0f14062402d84a600b407681d301fe07a40ce83930b0103b607682010af20402076c40b03ea082c1c987e2818b1884001810704563f2a046c15b20ea023203ec123054e01f2060c16f008102ee0b68299054e084c01880c701364c8408840b58dda50a2058c0c903420ab410a40958b320252050d2ef01d1027e0e080b52842020a04bc3f907e902561fc913080e70ff403940918752079a03cc70500f1021e1cd819a80f708fc1d4837880ef01dc039404180f601040da407b836a1da409d813f1e15010e11791fb0661010609c8141027a3c32011c2ad056604d200bc165002e00240c74017a57208c407a800d012a083a004c23101ea010493b87590ea2002400b802302a60044098404189ee142c28486fb0419008e118838501ea05940aa833727fa55dc044820701961c5c41b820f0eaa0044a5180f1059e1474076401780ee119c039400982be0e9c11880f5001a059411f804100f607240248009002e22d4131804306f2069c03a82b9299e142c0884017847e181c00b80c50045010e11f9091116a098c24e9525260e010c18781031e150026306800880f7592478c406f80320cec0c5403d87860de200ec2b50191000e001807b0201002e06081f70122078a003c007041e00f407d80c9032a002c037801d001a021ca658097055206e402f80c0812f0584008824a810f066415481a48017064c0059511001a021a005d511059a0d4442b8235002200fc00586c51f5e20647f181190031001e107803d01f6032405f80970c160654820800d0142064c3059041017e027c9d58793002a144400340a1810e06ec04fc6df047e0ed40d4858d0791001e05f80b1000d025e107803d0326032404b840f0329025e0088195007e057c36a8511001a036406b823500161b141a88f851e7a0414222806f02323f8c0c296032a7901be0fb82a902f900f607d80c9007a1c5438b80c7013607d400681890cb602ea01ec0fb019200f40fa80c7279e0324006818905760634105838501ea055404d8255073e01bc109809706ce1cdc0b391af0132027c106880502d9025e064800d031201bcadb821280df026c1cf825506760aec0c6820b070a03d4064806f012e08ec05081670eaa1e1c11180bb802219d2050c16d0132028413282190419025e1c282bb04aa026c1cf806f02da05541b381970e6e069c0b391af0132536c106406f82aa027c11e875c807b003406480fb007a166c39786fb0d0213dc05d806f037e042c0dd406f8b36025c37d84f70e5e1a0495c810b00de068a085d0a9059502ee064803d0b361bec27b872f0d024ae407d81bd03fe080410181e9106e03d43ac87d1266e004410b407d82c206344fa403d807a03ec124403d82ca063c00c80c9257200f40d2815b106e1d543c387d3002201f411181ca807b062c06492b902ca00f405d80f5298d03ee06490f3041e003407d85210df205dc0c780190256062a07dc7d3011103de1ce81570f2208ec4f840d380d245d2068c36f22ed02f61a693f2816300441ba81c70cb607da048c0fb0022) (ReplayFast.packedGroup 6 0x3240068017003601bc00fc04b0201006e00b8013044a0f1400680b100de06340eb803f046e08bc98f81ef098a010200bc0130012008408a8225078a0034000818d1e2e04bc0f780e103ae012c997401380120084064800d0566004a000c001031a00240108075002e048c28f8111001a054401180d902f61d8c3e7806101d1005e000818d003604bc00b802700ed005e00b8071008205bc01480248037005c0008077031a0d3400f8149028600a40b7803101b2006c7cf4029828605240118017005605c401480db1eed00ae06d8f6e803f0d3400b800100ee00240c680250056007c014881908ce143c025861d043e0252015c34d004a005c0008077031a05bc06c802b00372064025801a80573eb40a28f9c8053005c000818d003e034c0ba4025802e01c406080db005d008e00b800100ea00240108071031a043409e805b045a04fc1a680c1152d006e0f7846322d9001600281f0802f0004262401382a2044413c80e8801f031c13c8ad2800b00dc08181f4800300340078005000201c4004822b0c42132c20e8467044a032434380d91f6e036c32b8f6b276a3ee2002c0010026063400484b1017e003402480750246054408880e901f23864977800506c205fc418400f801a002400080770c4208ac024848d001e104420e8353203640bc81085990032015404b87b3216609b403a81510ea60442009c0010996118c00084cb08ce004c00680090c4208ac00084cb02ba089438c801702e2441c24d8457011d005e11283c501920ea4006800100e2002406d9107002e12843a3821f0c3a04da00bc15d0db6441c32583d709424c5c1b7841d08ae00ac0b98f9b0caa3e52009c0010996032c23380cc800301dc011801700e200240c6800d0002004c0149599185e009414a80310252006a014c6db007200d2009c00900ea0004088800d02a2008c00b8013031a048c05f86db01d64c043b190750141004e0f68001801a01dc011801700e200240c6834d000200a401d803f03ae30bc2918109002500fe1178237008e4c7a01dc34d00ee01c4018812901b600ec8b7916d03ae55d201dc467043e18740a34029802e008c03b800d001206340258025006204a4a99916f1192119c2288034804b06344664001869a063400080b328c6233405680908003143c0c6815d069a000448a8175015202bc035932d120d000601280470002042401d4025869a08bc0eb88cc804701dc01184670449008e03b8017001205741e284670192007c0b78173122a00c409480d9055a0a9448b8215004602a410f861d1c4a03f200fc071003d005e0388077004a119c11283c5002e05bc00fcef70292007a00bc01700ee009423380c9001a01c4004818d02ba00c48c580d901b60a940268467044a0f0c06480290242008a014c467044a003438c91072b06119c112800d005201e405b803e805310940148686807f15ac0e8822b00f602e47b54025831a005c01280312afa11d419195d3231601dc038800902ba117422b8467044a03241e2813301b6194c01f8175028e138c03d861c807f1a741d4852302ba05cc8b684f5047e00040e885db0d0e516a018c07700e20104013c46701fd009600b80770a460034004818d02ba05bc0b881870cca3d5c98484ed09de11d423988cd029a01ec1d485ab118a117423391cd0d8608ac98e821f0c3a058c1e280492065007e03880d90125005e2318076801f00240c6800f0246005400b803501920a9406586db00a5005e06482ad0269003e00782b3053a032401c80ca801f003c00a80230191003e0c6816500f900260c681650dba00240078225002e56ec00a807c802f08943278006801f0024288800e80131b540c6815d001a002400f826b075202d437680170c2201ec11f80cf004a4ed435082c903d60fec14681db0b5a093c10480de804b00343bb80e502d1007e38b80c9031a0094376801e804b144437b818d0e26003438b80c9004a0024acc80270062010c035803f00d20f143088717008a08bc2ec841d04b10116006825f04b605a43bb403f878a30bc483803e808756646178514807f4b6c104804280630094013818d0e26003438b80c9078a184400495990a221b540ae8797006205d48b793b504ba01ac01e822f007e15a4021c12301d655140a7403f845e0d7c0218698806300344664027831a00340049599185e018c28a40258e2e02c2004c18d0e2e0324004801f854a0162004c0170c221c5c06487130daa0acc152801f00120594124401f82ba020c075858f22ce01ec2a0802505920fea004c01f01960ea42c791670a8208fc31183fb0bfa3d7400480258e8e0764012401f8daa0c2c06540178e2e03ea00ac017019602ac00b846508ce01dc0bb90f3003e009c1a680cb2b76030c33586690e2e1a1c11b90e703ba0054ab08f051dfe01cc780401588ca00540bb824728921d8c14c808d0175009e006818b002e032c3278007070e1b3c0138018803f43cc00b8177031e007c06580c3046200c43678387004e0112018c46700ee119400a864f000e0e9cadd834d0cd21c5c018820d013600fc0b640458032119400a8467074e56ec1a686690062091ca248299011a1d8a018c26504d21e341b7808122520caa013c2bb0676021a00fc01708ca119c04c923d23ee019403380cb21e6005c2338077002a05dc10e80c301ba))) (q (ReplayFast.packedGroup 3 0x1403780130226038407a9107001a00240369583045618847f04005800a0324080800909920892009c009044a1c64064800d00de08040fa82ad02fa038c03682b91c3207a2002c0c901f60014152805301950016004801301f6008408a851f01920034000822127be1d8c83a80050236005c04d818328e257940779463014d00160048021002606340068004802f046c1284013802608941e28017003602c404e80bd26560344163922d10ed005e00b818d03de019403f812d058a004c11283c507860324006800902ba482c38c803d003602c40eb91cd0dea40740b1808b083e04c406a401b8026007c06440178026) (q (ReplayFast.packedGroup 2 0x40378113001e1d34076814a801f044c367800904fa032c1d480f680170024002864f000e063411880f32b96022400c87550f0e088c00881c48013002c002c005003a00ca002c005001a063c001802c800b0014118818d00120894009800f01e1004e0628177031e064c002c225078a032400680090e32) (ReplayFast.packedGroup 1 0x1000606cc00a80048003002400287d3001606cc00480050c9e001c006800b0316063c00c82bb070e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37080 : (runProg 6 (evenMask 217) (s37080,get4 s37080 0) p37080).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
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
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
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
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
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
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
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
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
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
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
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
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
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
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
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
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3368 := (m.bitC 4 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3958 := (m.poolC true [55] [16, 32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4305 := (m.poolC true [19, 61] [16] 0 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4309 := (m.poolC true [19, 62] [16] 0 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4373 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [12, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [12, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [51] [12, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [12] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 6] [60] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 63] [60] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 43] [12] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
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
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u88 := (R u24 Z1201 24)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u40 := (R u104 Z2030 104)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s37080 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3794,Z7559,(R u1 Z3 1)⟩,⟨(R u24 Z996 24),(R Z5108 u106 106),(R u24 Z996 24),(R u24 Z996 24)⟩,⟨Z1826,Z5505,Z1826,Z1826⟩,⟨Z2769,Z6040,Z2769,Z2769⟩⟩,⟨⟨(R Z190 u72 72),Z4206,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1167,(R Z5217 u112 112),Z1167,Z1167⟩,⟨Z2152,(R (R Z5595 u60 60) u124 124),Z2152,Z2152⟩,⟨Z2946,Z6424,Z2946,Z2946⟩⟩,⟨⟨Z502,(R Z4404 u112 112),Z502,Z502⟩,⟨Z1370,(R Z5322 u112 112),Z1370,Z1370⟩,⟨(R u45 Z2334 45),(R (R Z5695 u60 60) u124 124),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R Z3234 u64 64),(R Z6739 u99 99),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u80 Z755 80),(R (R (R Z4664 u60 60) u106 106) u124 124),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u29 Z1504 29),Z5414,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u113 Z2551 113),Z5805,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3547,Z6985,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3847,(R Z7702 u99 99),(R u65 Z31 65)⟩,⟨Z1023,(R Z5141 u106 106),Z1023,Z1023⟩,⟨(R u104 Z1863 104),(R Z5525 u106 106),(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨Z2786,(R Z6136 u99 99),Z2786,Z2786⟩⟩,⟨⟨(R u8 Z262 8),Z4256,(R u8 Z262 8),(R u8 Z262 8)⟩,⟨(R u24 (R u8 Z1209 8) 24),Z5235,(R u24 (R u8 Z1209 8) 24),(R u24 (R u8 Z1209 8) 24)⟩,⟨Z2225,Z5616,Z2225,Z2225⟩,⟨(R Z2997 u106 106),(R Z6533 u99 99),(R Z2997 u106 106),(R Z2997 u106 106)⟩⟩,⟨⟨Z554,Z4466,Z554,Z554⟩,⟨Z1401,Z5342,Z1401,Z1401⟩,⟨(R u45 Z2398 45),(R Z5718 u106 106),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨(R (R Z3315 u112 112) u124 124),Z6795,(R (R Z3315 u112 112) u124 124),(R (R Z3315 u112 112) u124 124)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4702 u112 112),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1567 29),Z5433,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2588 49),(R (R Z5845 u106 106) u112 112),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3616,Z7055,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3881,Z7748,(R u65 Z66 65)⟩,⟨(R u93 Z1076 93),(R (R Z5173 u106 106) u112 112),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z1946 u40 40),(R (R Z5548 u60 60) u124 124),(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨Z2828,Z6212,Z2828,Z2828⟩⟩,⟨⟨(R u8 Z302 8),Z4305,(R u8 Z302 8),(R u8 Z302 8)⟩,⟨(R u93 Z1286 93),Z5266,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u12 Z2260 12),Z5642,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨(R Z3046 u124 124),(R Z6592 u99 99),(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨(R u12 Z575 12),(R (R Z4542 u60 60) u124 124),(R u12 Z575 12),(R u12 Z575 12)⟩,⟨Z1424,Z5369,Z1424,Z1424⟩,⟨(R u49 Z2499 49),(R Z5743 u112 112),(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3392,(R Z6839 u99 99),Z3392,Z3392⟩⟩,⟨⟨Z927,(R (R Z4728 u60 60) u124 124),Z927,Z927⟩,⟨(R u80 Z1638 80),Z5455,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R Z2653 u60 60),(R (R Z5861 u60 60) u124 124),(R Z2653 u60 60),(R Z2653 u60 60)⟩,⟨Z3668,Z7181,Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4148,(R Z7829 u64 64),(R u1 Z104 1)⟩,⟨(R (R Z1142 u88 88) u94 94),(R (R Z5191 u60 60) u124 124),(R (R Z1142 u88 88) u94 94),(R (R Z1142 u88 88) u94 94)⟩,⟨(R u103 (R Z2029 u99 99) 103),(R (R Z5574 u60 60) u124 124),(R u103 (R Z2029 u99 99) 103),(R u103 (R Z2029 u99 99) 103)⟩,⟨(R u104 Z2872 104),Z6288,(R u104 Z2872 104),(R u104 Z2872 104)⟩⟩,⟨⟨Z429,Z4354,Z429,Z429⟩,⟨Z1337,(R Z5303 u112 112),Z1337,Z1337⟩,⟨(R u109 Z2315 109),(R (R Z5660 u60 60) u124 124),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3176,Z6680,Z3176,Z3176⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4596 u106 106),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1473 29),(R Z5397 u106 106),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u113 Z2518 113),(R Z5773 u106 106),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3460,(R Z6873 u64 64),Z3460,Z3460⟩⟩,⟨⟨Z972,Z5084,Z972,Z972⟩,⟨Z1736,(R (R Z5489 u106 106) u112 112),Z1736,Z1736⟩,⟨(R u113 Z2708 113),Z5964,(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3735,Z7350,Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3800,(R Z7587 u64 64),(R u65 Z19 65)⟩,⟨(R u24 Z1000 24),(R (R Z5112 u60 60) u124 124),(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨Z1833,Z5509,Z1833,Z1833⟩,⟨Z2774,(R Z6068 u99 99),Z2774,Z2774⟩⟩,⟨⟨(R u1 Z195 1),(R Z4228 u106 106),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1193,Z5221,Z1193,Z1193⟩,⟨Z2158,Z5599,Z2158,Z2158⟩,⟨Z2963,Z6440,Z2963,Z2963⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R (R Z4412 u60 60) u124 124),(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨Z1384,Z5327,Z1384,Z1384⟩,⟨(R u45 Z2338 45),(R Z5700 u112 112),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3259,Z6748,Z3259,Z3259⟩⟩,⟨⟨(R u80 Z759 80),(R Z4671 u106 106),(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R u29 Z1508 29),Z5418,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u113 Z2555 113),(R Z5809 u112 112),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3574,Z6994,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3855,Z7715,(R u1 Z36 1)⟩,⟨Z1030,Z5147,Z1030,Z1030⟩,⟨(R u45 Z1879 45),(R (R Z5529 u60 60) u124 124),(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨Z2805,Z6156,Z2805,Z2805⟩⟩,⟨⟨Z282,Z4270,Z282,Z282⟩,⟨(R u24 (R u8 Z1215 8) 24),(R (R Z5244 u60 60) u124 124),(R u24 (R u8 Z1215 8) 24),(R u24 (R u8 Z1215 8) 24)⟩,⟨Z2238,Z5621,Z2238,Z2238⟩,⟨Z3012,Z6544,Z3012,Z3012⟩⟩,⟨⟨Z558,(R Z4494 u112 112),Z558,Z558⟩,⟨Z1406,(R (R Z5349 u60 60) u124 124),Z1406,Z1406⟩,⟨(R u109 (R u103 Z2422 103) 109),(R (R Z5722 u60 60) u124 124),(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨Z3319,Z6807,Z3319,Z3319⟩⟩,⟨⟨Z904,(R Z4707 u112 112),Z904,Z904⟩,⟨(R u93 Z1581 93),(R Z5438 u112 112),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2602 113),(R Z5849 u106 106),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3632,Z7101,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3886,(R Z7762 u64 64),(R u65 Z70 65)⟩,⟨Z1091,(R Z5177 u106 106),Z1091,Z1091⟩,⟨(R u104 Z1963 104),(R Z5554 u112 112),(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u103 Z2832 103),Z6228,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R u103 Z342 103),Z4316,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R u93 Z1299 93),Z5279,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R (R (R Z2293 u76 76) u112 112) u124 124),(R Z5646 u112 112),(R (R (R Z2293 u76 76) u112 112) u124 124),(R (R (R Z2293 u76 76) u112 112) u124 124)⟩,⟨(R Z3050 u124 124),Z6632,(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨(R u12 Z585 12),Z4548,(R u12 Z585 12),(R u12 Z585 12)⟩,⟨Z1440,Z5376,Z1440,Z1440⟩,⟨(R u113 Z2506 113),(R (R Z5747 u60 60) u124 124),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3403,(R Z6849 u99 99),Z3403,Z3403⟩⟩,⟨⟨Z933,Z5057,Z933,Z933⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5460,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2664,(R (R (R Z5866 u60 60) u112 112) u124 124),Z2664,Z2664⟩,⟨Z3679,Z7244,Z3679,Z3679⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4171 u112 112),(R Z7841 u64 64),(R u65 Z125 65)⟩,⟨(R (R Z1147 u88 88) u94 94),Z5198,(R (R Z1147 u88 88) u94 94),(R (R Z1147 u88 88) u94 94)⟩,⟨(R u104 Z2068 104),(R (R (R Z5578 u60 60) u112 112) u124 124),(R u104 Z2068 104),(R u104 Z2068 104)⟩,⟨(R u104 Z2880 104),Z6364,(R u104 Z2880 104),(R u104 Z2880 104)⟩⟩,⟨⟨(R u65 Z446 65),Z4364,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1347,(R (R Z5307 u60 60) u124 124),Z1347,Z1347⟩,⟨(R u109 Z2319 109),(R (R Z5669 u60 60) u124 124),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R Z3182 u64 64),Z6692,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R Z693 u16 16),Z4614,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u93 Z1489 93),(R Z5401 u106 106),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u49 Z2523 49),(R (R Z5783 u60 60) u124 124),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3465,Z6894,Z3465,Z3465⟩⟩,⟨⟨Z983,Z5088,Z983,Z983⟩,⟨Z1761,(R Z5493 u106 106),Z1761,Z1761⟩,⟨Z2731,Z5988,Z2731,Z2731⟩,⟨Z3759,(R Z7382 u64 64),Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3813,Z7625,(R u65 Z23 65)⟩,⟨Z1004,(R (R Z5124 u60 60) u124 124),Z1004,Z1004⟩,⟨(R u104 Z1855 104),Z5515,(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨Z2778,Z6084,Z2778,Z2778⟩⟩,⟨⟨(R u65 Z226 65),Z4240,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1198 u88 88),Z5226,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2198,(R (R Z5605 u60 60) u124 124),Z2198,Z2198⟩,⟨(R Z2968 u60 60),(R Z6500 u99 99),(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨(R u12 Z515 12),Z4434,(R u12 Z515 12),(R u12 Z515 12)⟩,⟨Z1389,Z5331,Z1389,Z1389⟩,⟨(R u109 Z2365 109),Z5704,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3292,Z6760,Z3292,Z3292⟩⟩,⟨⟨(R (R u80 (R Z826 u76 76) 80) u112 112),(R (R Z4683 u60 60) u124 124),(R (R u80 (R Z826 u76 76) 80) u112 112),(R (R u80 (R Z826 u76 76) 80) u112 112)⟩,⟨Z1553,Z5425,Z1553,Z1553⟩,⟨Z2574,(R (R Z5814 u60 60) u124 124),Z2574,Z2574⟩,⟨Z3589,Z7020,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3873,(R Z7722 u64 64),(R u1 Z42 1)⟩,⟨(R Z1037 u88 88),(R Z5158 u106 106),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R u109 Z1905 109),Z5533,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2817,(R Z6168 u64 64),Z2817,Z2817⟩⟩,⟨⟨Z292,Z4278,Z292,Z292⟩,⟨(R u24 Z1219 24),(R Z5253 u112 112),(R u24 Z1219 24),(R u24 Z1219 24)⟩,⟨Z2242,(R Z5634 u106 106),Z2242,Z2242⟩,⟨(R Z3023 u60 60),Z6560,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R Z562 u76 76),Z4519,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1410,Z5357,Z1410,Z1410⟩,⟨(R (R Z2457 u16 16) u40 40),(R (R (R Z5735 u60 60) u106 106) u124 124),(R (R Z2457 u16 16) u40 40),(R (R Z2457 u16 16) u40 40)⟩,⟨Z3328,(R Z6817 u64 64),Z3328,Z3328⟩⟩,⟨⟨Z908,(R (R Z4712 u60 60) u124 124),Z908,Z908⟩,⟨(R u93 Z1591 93),Z5442,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2614 113),(R Z5853 u112 112),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3642,(R Z7127 u64 64),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4128,(R Z7789 u99 99),(R u1 Z90 1)⟩,⟨(R u24 Z1108 24),Z5182,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z1970,(R Z5566 u106 106),Z1970,Z1970⟩,⟨Z2841,Z6252,Z2841,Z2841⟩⟩,⟨⟨(R u103 Z346 103),Z4332,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1321,(R Z5294 u106 106),Z1321,Z1321⟩,⟨(R u45 Z2300 45),(R (R Z5650 u60 60) u124 124),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6648,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R (R u12 Z590 12) u16 16),Z4568,(R (R u12 Z590 12) u16 16),(R (R u12 Z590 12) u16 16)⟩,⟨(R (R Z1462 u76 76) u124 124),Z5380,(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,⟨(R u113 Z2510 113),(R (R Z5751 u60 60) u124 124),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3434,(R Z6853 u99 99),Z3434,Z3434⟩⟩,⟨⟨Z958,(R (R Z5070 u60 60) u124 124),Z958,Z958⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5470 u60 60) u124 124),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R Z2675 u124 124),(R (R Z5870 u60 60) u124 124),(R Z2675 u124 124),(R Z2675 u124 124)⟩,⟨Z3710,Z7285,Z3710,Z3710⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4178 u60 60) u124 124),Z141,Z141⟩,⟨(R u24 Z1152 24),(R (R Z5205 u60 60) u124 124),(R u24 Z1152 24),(R u24 Z1152 24)⟩,⟨Z2107,Z5582,Z2107,Z2107⟩,⟨(R u49 Z2907 49),Z6380,(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨(R u12 Z460 12),Z4374,(R u12 Z460 12),(R u12 Z460 12)⟩,⟨(R Z1354 u94 94),(R (R Z5311 u60 60) u124 124),(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨(R u109 Z2324 109),Z5676,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R Z3206 u94 94),(R Z6708 u64 64),(R Z3206 u94 94),(R Z3206 u94 94)⟩⟩,⟨⟨(R u80 Z710 80),(R Z4651 u106 106),(R u80 Z710 80),(R u80 Z710 80)⟩,⟨(R u93 Z1494 93),(R (R Z5405 u60 60) u124 124),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u49 Z2527 49),Z5788,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3493,Z6912,Z3493,Z3493⟩⟩,⟨⟨Z988,(R Z5097 u112 112),Z988,Z988⟩,⟨(R Z1787 u39 39),Z5497,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2749,Z6004,Z2749,Z2749⟩,⟨Z3763,Z7490,Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3823,Z7692,(R u65 Z27 65)⟩,⟨Z1009,(R Z5133 u112 112),Z1009,Z1009⟩,⟨Z1859,Z5520,Z1859,Z1859⟩,⟨Z2782,(R Z6099 u64 64),Z2782,Z2782⟩⟩,⟨⟨Z247,Z4247,Z247,Z247⟩,⟨(R u24 (R u8 Z1204 8) 24),Z5231,(R u24 (R u8 Z1204 8) 24),(R u24 (R u8 Z1204 8) 24)⟩,⟨Z2212,Z5611,Z2212,Z2212⟩,⟨(R (R Z2993 u106 106) u124 124),Z6520,(R (R Z2993 u106 106) u124 124),(R (R Z2993 u106 106) u124 124)⟩⟩,⟨⟨(R u12 Z522 12),(R (R Z4458 u60 60) u124 124),(R u12 Z522 12),(R u12 Z522 12)⟩,⟨Z1394,Z5336,Z1394,Z1394⟩,⟨(R u45 Z2385 45),(R Z5710 u106 106),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨(R (R Z3311 u112 112) u124 124),(R Z6770 u99 99),(R (R Z3311 u112 112) u124 124),(R (R Z3311 u112 112) u124 124)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4696 u112 112),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1557 29),Z5429,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2578 49),(R (R (R Z5840 u60 60) u106 106) u124 124),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3602,(R Z7030 u64 64),Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3877,(R Z7731 u64 64),(R u65 Z62 65)⟩,⟨(R Z1041 u88 88),(R (R Z5162 u60 60) u124 124),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1924,(R (R Z5539 u60 60) u124 124),Z1924,Z1924⟩,⟨(R u103 Z2821 103),Z6192,(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨(R Z296 u72 72),Z4300,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1254,Z5257,Z1254,Z1254⟩,⟨(R u12 Z2249 12),(R Z5638 u112 112),(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z3042,(R Z6576 u99 99),Z3042,Z3042⟩⟩,⟨⟨(R u12 Z568 12),(R Z4535 u112 112),(R u12 Z568 12),(R u12 Z568 12)⟩,⟨Z1414,Z5363,Z1414,Z1414⟩,⟨(R (R (R Z2461 u16 16) u40 40) u64 64),Z5739,(R (R (R Z2461 u16 16) u40 40) u64 64),(R (R (R Z2461 u16 16) u40 40) u64 64)⟩,⟨Z3339,Z6834,Z3339,Z3339⟩⟩,⟨⟨Z923,(R (R Z4722 u60 60) u124 124),Z923,Z923⟩,⟨(R u93 Z1595 93),Z5448,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R Z2649 u60 60),(R (R Z5857 u60 60) u124 124),(R Z2649 u60 60),(R Z2649 u60 60)⟩,⟨Z3656,Z7164,Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4139,(R Z7822 u64 64),(R u1 Z100 1)⟩,⟨Z1127,(R (R Z5187 u60 60) u124 124),Z1127,Z1127⟩,⟨(R u104 (R u103 Z2011 103) 104),(R Z5570 u106 106),(R u104 (R u103 Z2011 103) 104),(R u104 (R u103 Z2011 103) 104)⟩,⟨Z2867,Z6272,Z2867,Z2867⟩⟩,⟨⟨(R u24 (R u8 Z359 8) 24),(R Z4350 u112 112),(R u24 (R u8 Z359 8) 24),(R u24 (R u8 Z359 8) 24)⟩,⟨Z1328,Z5299,Z1328,Z1328⟩,⟨(R u45 Z2306 45),(R Z5656 u106 106),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6664,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R (R Z4580 u60 60) u124 124),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u29 Z1468 29),(R Z5385 u112 112),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u113 Z2514 113),(R Z5768 u106 106),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3454,Z6865,Z3454,Z3454⟩⟩,⟨⟨Z968,Z5079,Z968,Z968⟩,⟨Z1723,(R (R Z5478 u60 60) u124 124),Z1723,Z1723⟩,⟨(R Z2679 u124 124),Z5902,(R Z2679 u124 124),(R Z2679 u124 124)⟩,⟨Z3719,(R Z7323 u99 99),Z3719,Z3719⟩⟩⟩,⟨⟨⟨Z177,Z4186,Z177,Z177⟩,⟨(R u24 Z1156 24),Z5209,(R u24 Z1156 24),(R u24 Z1156 24)⟩,⟨(R Z2133 u106 106),Z5587,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u113 Z2933 113),(R Z6400 u64 64),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u12 Z475 12),Z4388,(R u12 Z475 12),(R u12 Z475 12)⟩,⟨(R Z1359 u94 94),Z5316,(R Z1359 u94 94),(R Z1359 u94 94)⟩,⟨(R u45 Z2330 45),(R (R (R Z5690 u60 60) u106 106) u124 124),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3211,(R Z6730 u64 64),Z3211,Z3211⟩⟩,⟨⟨(R Z745 u16 16),(R Z4659 u106 106),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R (R u93 Z1499 93) u94 94),(R Z5410 u112 112),(R (R u93 Z1499 93) u94 94),(R (R u93 Z1499 93) u94 94)⟩,⟨(R u49 Z2531 49),(R Z5800 u106 106),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3500,Z6927,Z3500,Z3500⟩⟩,⟨⟨Z992,Z5101,Z992,Z992⟩,⟨Z1818,(R Z5501 u112 112),Z1818,Z1818⟩,⟨Z2757,Z6020,Z2757,Z2757⟩,⟨Z3769,Z7516,Z3769,Z3769⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3795,(R Z7565 u64 64),(R u1 Z6 1)⟩,⟨Z997,Z5109,Z997,Z997⟩,⟨Z1827,(R (R Z5506 u60 60) u124 124),Z1827,Z1827⟩,⟨Z2770,Z6048,Z2770,Z2770⟩⟩,⟨⟨(R Z191 u76 76),Z4216,(R Z191 u76 76),(R Z191 u76 76)⟩,⟨Z1186,Z5218,Z1186,Z1186⟩,⟨Z2153,Z5596,Z2153,Z2153⟩,⟨Z2952,Z6428,Z2952,Z2952⟩⟩,⟨⟨(R Z506 u76 76),Z4406,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1380,(R (R Z5324 u60 60) u124 124),Z1380,Z1380⟩,⟨(R u45 Z2335 45),Z5697,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R Z3235 u64 64),Z6741,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u80 Z756 80),(R Z4666 u106 106),(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u29 Z1505 29),(R (R Z5415 u60 60) u124 124),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2552 113),Z5806,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3564,Z6987,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3848,Z7712,(R u65 Z32 65)⟩,⟨Z1024,(R Z5143 u112 112),Z1024,Z1024⟩,⟨Z1864,Z5526,Z1864,Z1864⟩,⟨Z2787,Z6148,Z2787,Z2787⟩⟩,⟨⟨(R u8 Z263 8),Z4258,(R u8 Z263 8),(R u8 Z263 8)⟩,⟨(R u24 Z1210 24),Z5238,(R u24 Z1210 24),(R u24 Z1210 24)⟩,⟨Z2231,(R Z5618 u106 106),Z2231,Z2231⟩,⟨(R (R Z2998 u106 106) u124 124),(R Z6536 u99 99),(R (R Z2998 u106 106) u124 124),(R (R Z2998 u106 106) u124 124)⟩⟩,⟨⟨Z555,Z4468,Z555,Z555⟩,⟨Z1402,(R Z5345 u106 106),Z1402,Z1402⟩,⟨(R u109 (R u103 Z2419 103) 109),Z5719,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨(R (R Z3316 u112 112) u124 124),Z6799,(R (R Z3316 u112 112) u124 124),(R (R Z3316 u112 112) u124 124)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4703 u112 112),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1568 29),Z5434,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2589 49),(R (R Z5846 u106 106) u112 112),(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3618,Z7057,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3882,(R Z7753 u64 64),(R u65 Z67 65)⟩,⟨(R u93 Z1077 93),(R Z5174 u106 106),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1948 u40 40),Z5550,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u103 Z2829 103),Z6216,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R u8 Z308 8),Z4308,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨(R u93 Z1287 93),(R Z5272 u112 112),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R (R (R Z2290 u76 76) u106 106) u112 112),(R Z5643 u112 112),(R (R (R Z2290 u76 76) u106 106) u112 112),(R (R (R Z2290 u76 76) u106 106) u112 112)⟩,⟨(R Z3047 u124 124),(R Z6596 u99 99),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨(R u12 Z579 12),(R (R Z4543 u60 60) u124 124),(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R u12 Z1425 12),(R (R Z5370 u60 60) u124 124),(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u49 Z2500 49),(R (R (R Z5744 u60 60) u112 112) u124 124),(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3395,Z6841,Z3395,Z3395⟩⟩,⟨⟨Z930,Z4730,Z930,Z930⟩,⟨(R u80 Z1642 80),(R Z5457 u106 106),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R Z2654 u60 60),(R (R (R Z5863 u60 60) u112 112) u124 124),(R Z2654 u60 60),(R Z2654 u60 60)⟩,⟨Z3672,Z7183,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4152,(R Z7831 u64 64),(R u65 Z115 65)⟩,⟨(R (R Z1143 u88 88) u94 94),Z5192,(R (R Z1143 u88 88) u94 94),(R (R Z1143 u88 88) u94 94)⟩,⟨(R u104 (R u103 Z2057 103) 104),Z5575,(R u104 (R u103 Z2057 103) 104),(R u104 (R u103 Z2057 103) 104)⟩,⟨(R u104 Z2874 104),(R Z6292 u64 64),(R u104 Z2874 104),(R u104 Z2874 104)⟩⟩,⟨⟨(R u65 Z434 65),Z4356,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1341,(R (R (R Z5304 u60 60) u112 112) u124 124),Z1341,Z1341⟩,⟨(R u109 Z2316 109),Z5661,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R Z3179 u64 64),Z6682,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4603 u112 112),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1475 29),(R (R Z5398 u106 106) u112 112),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u113 Z2519 113),(R (R Z5776 u60 60) u124 124),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3462,Z6876,Z3462,Z3462⟩⟩,⟨⟨Z979,(R (R Z5085 u60 60) u124 124),Z979,Z979⟩,⟨Z1754,(R Z5490 u106 106),Z1754,Z1754⟩,⟨(R u113 Z2713 113),Z5968,(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3737,Z7351,Z3737,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3808,Z7614,(R u65 Z20 65)⟩,⟨(R u24 Z1001 24),Z5114,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨Z1834,Z5510,Z1834,Z1834⟩,⟨Z2775,Z6074,Z2775,Z2775⟩⟩,⟨⟨(R u1 Z201 1),(R Z4234 u112 112),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R Z1195 u88 88),Z5222,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2159,(R Z5601 u106 106),Z2159,Z2159⟩,⟨Z2964,Z6444,Z2964,Z2964⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),Z4414,(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨Z1385,Z5328,Z1385,Z1385⟩,⟨(R u45 Z2339 45),(R Z5701 u112 112),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3260,Z6753,Z3260,Z3260⟩⟩,⟨⟨Z776,(R Z4672 u106 106),Z776,Z776⟩,⟨(R u29 Z1509 29),Z5420,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2556 113),(R Z5810 u112 112),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3575,Z7016,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3861,(R Z7717 u64 64),(R u1 Z38 1)⟩,⟨Z1031,(R (R Z5154 u60 60) u124 124),Z1031,Z1031⟩,⟨(R u45 Z1880 45),Z5530,(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R Z2810 u39 39),Z6160,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z283,Z4272,Z283,Z283⟩,⟨(R u24 Z1216 24),Z5245,(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨(R Z2239 u99 99),(R (R Z5622 u60 60) u124 124),(R Z2239 u99 99),(R Z2239 u99 99)⟩,⟨Z3016,Z6548,Z3016,Z3016⟩⟩,⟨⟨(R Z559 u76 76),(R (R Z4504 u60 60) u124 124),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨Z1407,Z5350,Z1407,Z1407⟩,⟨(R u109 (R u103 Z2423 103) 109),Z5723,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3320,(R Z6809 u99 99),Z3320,Z3320⟩⟩,⟨⟨Z905,(R Z4708 u112 112),Z905,Z905⟩,⟨(R u93 Z1582 93),Z5439,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2603 113),(R (R (R Z5850 u60 60) u106 106) u124 124),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3633,(R Z7106 u64 64),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3958,(R Z7776 u99 99),(R u65 Z71 65)⟩,⟨Z1095,(R Z5178 u112 112),Z1095,Z1095⟩,⟨(R u104 Z1964 104),Z5555,(R u104 Z1964 104),(R u104 Z1964 104)⟩,⟨(R u103 Z2833 103),(R Z6232 u64 64),(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨Z343,Z4326,Z343,Z343⟩,⟨Z1304,Z5281,Z1304,Z1304⟩,⟨(R (R (R (R Z2294 u76 76) u106 106) u112 112) u124 124),(R (R Z5647 u60 60) u124 124),(R (R (R (R Z2294 u76 76) u106 106) u112 112) u124 124),(R (R (R (R Z2294 u76 76) u106 106) u112 112) u124 124)⟩,⟨Z3051,Z6636,Z3051,Z3051⟩⟩,⟨⟨(R (R u12 Z586 12) u16 16),(R Z4563 u106 106),(R (R u12 Z586 12) u16 16),(R (R u12 Z586 12) u16 16)⟩,⟨Z1441,(R Z5377 u112 112),Z1441,Z1441⟩,⟨(R u113 Z2507 113),Z5748,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3412,(R Z6850 u99 99),Z3412,Z3412⟩⟩,⟨⟨Z934,Z5064,Z934,Z934⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5461 u60 60) u124 124),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2667,(R (R (R Z5867 u60 60) u112 112) u124 124),Z2667,Z2667⟩,⟨Z3697,Z7245,Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4172 u112 112),Z7844,(R u65 Z126 65)⟩,⟨Z1148,Z5199,Z1148,Z1148⟩,⟨(R (R u104 (R Z2082 u72 72) 104) u112 112),(R Z5579 u112 112),(R (R u104 (R Z2082 u72 72) 104) u112 112),(R (R u104 (R Z2082 u72 72) 104) u112 112)⟩,⟨(R u104 Z2883 104),(R Z6366 u99 99),(R u104 Z2883 104),(R u104 Z2883 104)⟩⟩,⟨⟨(R u65 Z447 65),Z4368,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1348,Z5308,Z1348,Z1348⟩,⟨(R u109 Z2320 109),(R Z5673 u106 106),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3183,Z6696,Z3183,Z3183⟩⟩,⟨⟨(R Z694 u16 16),Z4616,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1490 93),(R Z5402 u106 106),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u49 Z2524 49),Z5785,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3467,Z6898,Z3467,Z3467⟩⟩,⟨⟨Z984,Z5089,Z984,Z984⟩,⟨(R Z1762 u106 106),(R Z5494 u112 112),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2734,Z5992,Z2734,Z2734⟩,⟨Z3760,Z7390,Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3816,(R Z7629 u64 64),(R u65 Z24 65)⟩,⟨(R u24 Z1006 24),Z5125,(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨(R u104 Z1856 104),(R Z5516 u112 112),(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨Z2779,Z6088,Z2779,Z2779⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4243 u60 60) u124 124),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1199 u88 88),(R Z5228 u106 106),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2209,Z5606,Z2209,Z2209⟩,⟨(R Z2970 u60 60),Z6508,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R u12 Z518 12),(R Z4450 u112 112),(R u12 Z518 12),(R u12 Z518 12)⟩,⟨Z1390,(R Z5333 u106 106),Z1390,Z1390⟩,⟨(R (R Z2381 u106 106) u112 112),(R (R Z5705 u60 60) u124 124),(R (R Z2381 u106 106) u112 112),(R (R Z2381 u106 106) u112 112)⟩,⟨Z3294,(R Z6763 u64 64),Z3294,Z3294⟩⟩,⟨⟨(R (R u80 (R (R Z828 u72 72) u76 76) 80) u112 112),(R (R Z4684 u60 60) u124 124),(R (R u80 (R (R Z828 u72 72) u76 76) 80) u112 112),(R (R u80 (R (R Z828 u72 72) u76 76) 80) u112 112)⟩,⟨(R u29 Z1554 29),(R Z5426 u112 112),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2575,(R (R Z5815 u60 60) u124 124),Z2575,Z2575⟩,⟨Z3591,(R Z7021 u64 64),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3874,Z7724,(R u1 Z43 1)⟩,⟨(R Z1038 u88 88),Z5159,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u109 Z1906 109),(R Z5535 u106 106),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2818,Z6172,Z2818,Z2818⟩⟩,⟨⟨Z293,Z4280,Z293,Z293⟩,⟨(R u24 (R u8 Z1220 8) 24),Z5254,(R u24 (R u8 Z1220 8) 24),(R u24 (R u8 Z1220 8) 24)⟩,⟨Z2243,(R (R (R Z5635 u60 60) u106 106) u124 124),Z2243,Z2243⟩,⟨Z3037,Z6564,Z3037,Z3037⟩⟩,⟨⟨(R Z563 u76 76),Z4520,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨Z1411,(R Z5358 u112 112),Z1411,Z1411⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z5736 u106 106),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3331,(R Z6830 u99 99),Z3331,Z3331⟩⟩,⟨⟨Z920,Z4714,Z920,Z920⟩,⟨(R u93 Z1592 93),Z5443,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2616 113),(R (R (R Z5854 u60 60) u112 112) u124 124),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3644,Z7156,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4132,(R (R Z7795 u64 64) u99 99),(R u1 Z91 1)⟩,⟨(R u24 Z1111 24),(R Z5183 u112 112),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z1975,(R (R Z5567 u106 106) u112 112),Z1975,Z1975⟩,⟨(R u24 Z2844 24),Z6256,(R u24 Z2844 24),(R u24 Z2844 24)⟩⟩,⟨⟨(R Z347 u72 72),Z4336,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1322,(R (R (R Z5295 u60 60) u106 106) u124 124),Z1322,Z1322⟩,⟨(R u45 Z2301 45),(R (R Z5651 u60 60) u124 124),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u45 (R u29 Z3125 29) 45),(R Z6652 u64 64),(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨(R (R u12 Z591 12) u16 16),Z4573,(R (R u12 Z591 12) u16 16),(R (R u12 Z591 12) u16 16)⟩,⟨(R (R Z1463 u76 76) u124 124),Z5381,(R (R Z1463 u76 76) u124 124),(R (R Z1463 u76 76) u124 124)⟩,⟨(R u113 Z2511 113),Z5752,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3437,(R (R Z6855 u64 64) u99 99),Z3437,Z3437⟩⟩,⟨⟨Z959,Z5073,Z959,Z959⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5475,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2676 u124 124),Z5871,(R Z2676 u124 124),(R Z2676 u124 124)⟩,⟨Z3715,(R Z7286 u64 64),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u12 (R u8 Z146 8) 12),(R (R Z4179 u60 60) u124 124),(R u12 (R u8 Z146 8) 12),(R u12 (R u8 Z146 8) 12)⟩,⟨(R u24 Z1153 24),Z5206,(R u24 Z1153 24),(R u24 Z1153 24)⟩,⟨(R u109 Z2121 109),Z5583,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u113 Z2921 113),Z6384,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u12 Z463 12),Z4378,(R u12 Z463 12),(R u12 Z463 12)⟩,⟨(R Z1355 u94 94),Z5312,(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨(R u109 Z2325 109),(R (R Z5677 u60 60) u124 124),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R Z3207 u94 94),(R Z6712 u64 64),(R Z3207 u94 94),(R Z3207 u94 94)⟩⟩,⟨⟨(R u80 Z712 80),(R Z4652 u106 106),(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R u93 Z1495 93),Z5407,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u49 Z2528 49),(R Z5796 u106 106),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3495,(R Z6916 u64 64),Z3495,Z3495⟩⟩,⟨⟨Z989,Z5098,Z989,Z989⟩,⟨(R Z1788 u39 39),Z5498,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2750,Z6008,Z2750,Z2750⟩,⟨Z3764,Z7494,Z3764,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3825,Z7694,(R u65 Z28 65)⟩,⟨Z1017,(R (R Z5135 u60 60) u124 124),Z1017,Z1017⟩,⟨Z1860,Z5521,Z1860,Z1860⟩,⟨Z2783,(R Z6100 u64 64),Z2783,Z2783⟩⟩,⟨⟨(R u8 Z249 8),Z4248,(R u8 Z249 8),(R u8 Z249 8)⟩,⟨(R u24 Z1205 24),(R (R Z5232 u60 60) u124 124),(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨Z2218,(R Z5612 u112 112),Z2218,Z2218⟩,⟨(R Z2994 u124 124),Z6524,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z531,(R (R Z4459 u60 60) u124 124),Z531,Z531⟩,⟨Z1395,(R (R Z5337 u60 60) u124 124),Z1395,Z1395⟩,⟨(R u45 Z2386 45),(R Z5712 u112 112),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨(R Z3312 u124 124),Z6772,(R Z3312 u124 124),(R Z3312 u124 124)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R (R Z4698 u60 60) u112 112) u124 124),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 Z1564 29),Z5430,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2579 49),(R Z5841 u106 106),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3613,Z7031,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3878,(R Z7734 u99 99),(R u65 Z63 65)⟩,⟨Z1042,Z5163,Z1042,Z1042⟩,⟨Z1931,Z5540,Z1931,Z1931⟩,⟨Z2822,Z6196,Z2822,Z2822⟩⟩,⟨⟨(R Z297 u72 72),(R (R Z4301 u60 60) u124 124),(R Z297 u72 72),(R Z297 u72 72)⟩,⟨(R u29 Z1255 29),Z5259,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2253,Z5639,Z2253,Z2253⟩,⟨Z3043,(R Z6580 u99 99),Z3043,Z3043⟩⟩,⟨⟨(R u12 Z569 12),(R Z4536 u112 112),(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R u12 Z1416 12),Z5364,(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R u49 Z2490 49),(R (R Z5740 u60 60) u124 124),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3341,Z6835,Z3341,Z3341⟩⟩,⟨⟨Z924,(R (R Z4723 u60 60) u124 124),Z924,Z924⟩,⟨Z1606,(R Z5449 u112 112),Z1606,Z1606⟩,⟨(R Z2650 u60 60),Z5858,(R Z2650 u60 60),(R Z2650 u60 60)⟩,⟨Z3661,Z7165,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4143,Z7823,(R u1 Z101 1)⟩,⟨Z1128,Z5188,Z1128,Z1128⟩,⟨(R u104 (R u103 Z2012 103) 104),(R Z5571 u106 106),(R u104 (R u103 Z2012 103) 104),(R u104 (R u103 Z2012 103) 104)⟩,⟨Z2868,Z6276,Z2868,Z2868⟩⟩,⟨⟨(R u24 (R u8 Z365 8) 24),(R Z4351 u112 112),(R u24 (R u8 Z365 8) 24),(R u24 (R u8 Z365 8) 24)⟩,⟨Z1329,(R (R Z5300 u60 60) u124 124),Z1329,Z1329⟩,⟨(R u45 Z2312 45),Z5657,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6668,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z4584,(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u29 Z1469 29),Z5386,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u113 Z2515 113),(R Z5770 u106 106),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3455,Z6866,Z3455,Z3455⟩⟩,⟨⟨Z969,(R Z5081 u106 106),Z969,Z969⟩,⟨Z1733,Z5479,Z1733,Z1733⟩,⟨(R Z2680 u124 124),Z5930,(R Z2680 u124 124),(R Z2680 u124 124)⟩,⟨Z3722,(R Z7331 u64 64),Z3722,Z3722⟩⟩⟩,⟨⟨⟨Z183,Z4188,Z183,Z183⟩,⟨(R u24 Z1158 24),Z5213,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z2144,Z5588,Z2144,Z2144⟩,⟨(R u113 Z2934 113),Z6408,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z478,(R Z4396 u106 106),Z478,Z478⟩,⟨Z1360,Z5318,Z1360,Z1360⟩,⟨(R u45 Z2331 45),(R Z5692 u106 106),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3228,Z6735,Z3228,Z3228⟩⟩,⟨⟨(R Z746 u16 16),(R Z4660 u106 106),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u29 Z1501 29),(R Z5411 u112 112),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u49 Z2532 49),(R Z5801 u106 106),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3505,(R Z6931 u64 64),Z3505,Z3505⟩⟩,⟨⟨Z993,Z5102,Z993,Z993⟩,⟨Z1820,(R Z5502 u112 112),Z1820,Z1820⟩,⟨Z2762,Z6024,Z2762,Z2762⟩,⟨Z3771,Z7517,Z3771,Z3771⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3797,Z7581,(R u1 Z11 1)⟩,⟨Z998,(R Z5110 u112 112),Z998,Z998⟩,⟨Z1828,(R (R Z5507 u60 60) u124 124),Z1828,Z1828⟩,⟨Z2771,Z6052,Z2771,Z2771⟩⟩,⟨⟨(R (R Z192 u72 72) u76 76),Z4218,(R (R Z192 u72 72) u76 76),(R (R Z192 u72 72) u76 76)⟩,⟨Z1187,(R (R Z5219 u60 60) u124 124),Z1187,Z1187⟩,⟨Z2156,Z5597,Z2156,Z2156⟩,⟨Z2953,Z6432,Z2953,Z2953⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),Z4408,(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨Z1381,Z5325,Z1381,Z1381⟩,⟨(R u45 Z2336 45),(R Z5698 u112 112),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3242,Z6742,Z3242,Z3242⟩⟩,⟨⟨(R u80 Z757 80),(R Z4667 u106 106),(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u29 Z1506 29),(R (R Z5416 u60 60) u124 124),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u113 Z2553 113),(R Z5807 u112 112),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3566,Z6990,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3853,Z7713,(R u65 Z34 65)⟩,⟨Z1025,Z5144,Z1025,Z1025⟩,⟨(R Z1868 u99 99),(R Z5527 u112 112),(R Z1868 u99 99),(R Z1868 u99 99)⟩,⟨Z2796,Z6152,Z2796,Z2796⟩⟩,⟨⟨Z267,Z4260,Z267,Z267⟩,⟨(R u24 (R u8 Z1211 8) 24),(R Z5242 u112 112),(R u24 (R u8 Z1211 8) 24),(R u24 (R u8 Z1211 8) 24)⟩,⟨(R Z2236 u99 99),Z5619,(R Z2236 u99 99),(R Z2236 u99 99)⟩,⟨Z2999,Z6541,Z2999,Z2999⟩⟩,⟨⟨Z556,Z4476,Z556,Z556⟩,⟨Z1403,Z5346,Z1403,Z1403⟩,⟨(R u109 Z2420 109),(R Z5720 u112 112),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3317,Z6800,Z3317,Z3317⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4704 u112 112),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1569 29),(R Z5436 u106 106),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u49 Z2590 49),(R (R (R Z5847 u60 60) u106 106) u124 124),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3619,Z7061,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3883,(R Z7758 u64 64),(R u65 Z68 65)⟩,⟨(R u93 Z1082 93),(R (R (R Z5175 u60 60) u106 106) u124 124),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u104 Z1954 104),(R Z5552 u106 106),(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u103 Z2830 103),Z6220,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨Z340,Z4309,Z340,Z340⟩,⟨(R u93 Z1292 93),(R (R Z5274 u60 60) u124 124),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R (R (R (R Z2291 u76 76) u106 106) u112 112) u124 124),(R (R (R Z5644 u60 60) u112 112) u124 124),(R (R (R (R Z2291 u76 76) u106 106) u112 112) u124 124),(R (R (R (R Z2291 u76 76) u106 106) u112 112) u124 124)⟩,⟨(R Z3048 u124 124),(R (R Z6599 u64 64) u99 99),(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨(R u12 Z580 12),(R (R Z4544 u60 60) u124 124),(R u12 Z580 12),(R u12 Z580 12)⟩,⟨(R u12 Z1427 12),Z5373,(R u12 Z1427 12),(R u12 Z1427 12)⟩,⟨(R u49 Z2502 49),(R Z5745 u112 112),(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3399,Z6842,Z3399,Z3399⟩⟩,⟨⟨Z931,Z4731,Z931,Z931⟩,⟨(R u80 Z1651 80),Z5458,(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨Z2660,(R Z5864 u112 112),Z2660,Z2660⟩,⟨Z3675,Z7241,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4156,(R Z7832 u64 64),(R u65 Z116 65)⟩,⟨(R (R Z1145 u88 88) u94 94),Z5193,(R (R Z1145 u88 88) u94 94),(R (R Z1145 u88 88) u94 94)⟩,⟨(R u104 (R u103 Z2059 103) 104),Z5576,(R u104 (R u103 Z2059 103) 104),(R u104 (R u103 Z2059 103) 104)⟩,⟨Z2877,Z6352,Z2877,Z2877⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4358 u60 60) u124 124),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1342,(R Z5305 u112 112),Z1342,Z1342⟩,⟨(R u109 Z2317 109),(R Z5667 u112 112),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R Z3180 u64 64),Z6684,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z671,Z4608,Z671,Z671⟩,⟨(R u29 Z1476 29),(R Z5399 u106 106),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u113 Z2521 113),(R (R (R Z5780 u60 60) u112 112) u124 124),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3463,(R Z6882 u64 64),Z3463,Z3463⟩⟩,⟨⟨Z980,Z5086,Z980,Z980⟩,⟨(R Z1759 u106 106),(R (R (R Z5491 u60 60) u106 106) u124 124),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u113 Z2714 113),Z5976,(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3756,(R Z7352 u64 64),Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3810,(R Z7617 u64 64),(R u65 Z21 65)⟩,⟨(R u24 Z1002 24),(R Z5122 u112 112),(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨Z1838,Z5512,Z1838,Z1838⟩,⟨Z2776,Z6076,Z2776,Z2776⟩⟩,⟨⟨Z218,(R Z4235 u112 112),Z218,Z218⟩,⟨(R Z1196 u88 88),Z5223,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2189,(R Z5603 u112 112),Z2189,Z2189⟩,⟨Z2965,(R Z6448 u64 64),Z2965,Z2965⟩⟩,⟨⟨Z512,Z4416,Z512,Z512⟩,⟨Z1386,Z5329,Z1386,Z1386⟩,⟨(R u109 Z2363 109),(R (R Z5702 u60 60) u124 124),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3261,Z6757,Z3261,Z3261⟩⟩,⟨⟨(R u80 Z806 80),(R Z4675 u112 112),(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R u29 Z1510 29),Z5421,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u113 Z2557 113),(R (R Z5811 u60 60) u124 124),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3578,Z7017,Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3866,Z7718,(R u1 Z39 1)⟩,⟨Z1035,Z5155,Z1035,Z1035⟩,⟨(R Z1894 u39 39),Z5531,(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨Z2815,Z6164,Z2815,Z2815⟩⟩,⟨⟨Z290,Z4273,Z290,Z290⟩,⟨(R u24 (R u8 Z1217 8) 24),Z5246,(R u24 (R u8 Z1217 8) 24),(R u24 (R u8 Z1217 8) 24)⟩,⟨(R Z2240 u99 99),Z5623,(R Z2240 u99 99),(R Z2240 u99 99)⟩,⟨Z3017,Z6552,Z3017,Z3017⟩⟩,⟨⟨(R Z560 u76 76),Z4508,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨Z1408,Z5353,Z1408,Z1408⟩,⟨(R u109 Z2424 109),(R (R Z5733 u106 106) u112 112),(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3325,Z6811,Z3325,Z3325⟩⟩,⟨⟨Z906,(R (R Z4709 u60 60) u124 124),Z906,Z906⟩,⟨(R u93 Z1583 93),(R (R Z5440 u60 60) u124 124),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2605 113),(R (R (R Z5851 u60 60) u106 106) u124 124),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3639,Z7121,Z3639,Z3639⟩⟩⟩,⟨⟨⟨Z87,Z4122,(R (R Z7781 u64 64) u99 99),Z87⟩,⟨(R u24 Z1096 24),Z5179,(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨(R u104 Z1966 104),(R (R Z5556 u60 60) u124 124),(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨Z2835,Z6240,Z2835,Z2835⟩⟩,⟨⟨(R u103 Z344 103),Z4327,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1307,(R (R Z5282 u60 60) u124 124),Z1307,Z1307⟩,⟨(R u45 Z2297 45),Z5648,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3105,Z6640,Z3105,Z3105⟩⟩,⟨⟨(R (R u12 Z587 12) u16 16),(R Z4564 u106 106),(R (R u12 Z587 12) u16 16),(R (R u12 Z587 12) u16 16)⟩,⟨Z1444,Z5378,Z1444,Z1444⟩,⟨(R u113 Z2508 113),Z5749,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3432,(R Z6851 u99 99),Z3432,Z3432⟩⟩,⟨⟨Z936,(R Z5068 u112 112),Z936,Z936⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5463,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2670,(R Z5868 u112 112),Z2670,Z2670⟩,⟨Z3703,Z7274,Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4174,Z7846,(R u65 Z128 65)⟩,⟨(R u24 Z1149 24),(R Z5203 u112 112),(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨Z2083,(R Z5580 u112 112),Z2083,Z2083⟩,⟨(R Z2888 u88 88),(R Z6368 u99 99),(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨Z455,Z4370,Z455,Z455⟩,⟨Z1349,Z5309,Z1349,Z1349⟩,⟨(R u109 Z2322 109),Z5674,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3195,(R Z6700 u64 64),Z3195,Z3195⟩⟩,⟨⟨(R Z695 u16 16),Z4618,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1492 93),(R Z5403 u112 112),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u49 Z2525 49),(R (R Z5786 u60 60) u124 124),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3488,(R Z6900 u64 64),Z3488,Z3488⟩⟩,⟨⟨Z985,(R Z5095 u106 106),Z985,Z985⟩,⟨(R Z1763 u106 106),Z5495,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2742,(R Z5993 u99 99),Z2742,Z2742⟩,⟨Z3761,(R Z7394 u64 64),Z3761,Z3761⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3818,(R Z7631 u64 64),(R u65 Z25 65)⟩,⟨(R u24 Z1007 24),Z5126,(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨(R u104 Z1857 104),(R (R Z5518 u60 60) u124 124),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨Z2780,Z6092,Z2780,Z2780⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4244 u60 60) u124 124),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1200,Z5229,Z1200,Z1200⟩,⟨Z2210,Z5607,Z2210,Z2210⟩,⟨Z2979,Z6512,Z2979,Z2979⟩⟩,⟨⟨(R u12 Z519 12),(R Z4451 u112 112),(R u12 Z519 12),(R u12 Z519 12)⟩,⟨Z1391,Z5334,Z1391,Z1391⟩,⟨Z2382,(R (R Z5706 u60 60) u124 124),Z2382,Z2382⟩,⟨Z3299,Z6766,Z3299,Z3299⟩⟩,⟨⟨(R (R u80 (R (R Z829 u72 72) u76 76) 80) u112 112),Z4688,(R (R u80 (R (R Z829 u72 72) u76 76) 80) u112 112),(R (R u80 (R (R Z829 u72 72) u76 76) 80) u112 112)⟩,⟨(R u29 Z1555 29),Z5427,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2576 49),(R (R Z5838 u106 106) u112 112),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3593,Z7024,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3875,Z7725,(R u1 Z44 1)⟩,⟨Z1039,(R Z5160 u112 112),Z1039,Z1039⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5536,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u103 Z2819 103),Z6180,(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨(R Z294 u72 72),(R Z4288 u106 106),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R u24 (R u8 Z1221 8) 24),(R (R Z5255 u60 60) u124 124),(R u24 (R u8 Z1221 8) 24),(R u24 (R u8 Z1221 8) 24)⟩,⟨(R u12 Z2246 12),(R Z5636 u106 106),(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z3038,(R Z6568 u64 64),Z3038,Z3038⟩⟩,⟨⟨Z564,(R Z4527 u106 106),Z564,Z564⟩,⟨Z1412,(R (R Z5360 u60 60) u124 124),Z1412,Z1412⟩,⟨(R (R (R Z2459 u16 16) u40 40) u64 64),(R Z5737 u106 106),(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R (R Z2459 u16 16) u40 40) u64 64)⟩,⟨Z3333,Z6832,Z3333,Z3333⟩⟩,⟨⟨Z921,Z4716,Z921,Z921⟩,⟨(R u93 Z1593 93),Z5444,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R Z2626 u99 99),(R Z5855 u112 112),(R Z2626 u99 99),(R Z2626 u99 99)⟩,⟨Z3649,(R Z7157 u64 64),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4134,Z7818,(R u1 Z92 1)⟩,⟨Z1114,(R (R (R Z5184 u60 60) u112 112) u124 124),Z1114,Z1114⟩,⟨(R u104 (R u103 Z2006 103) 104),(R Z5568 u106 106),(R u104 (R u103 Z2006 103) 104),(R u104 (R u103 Z2006 103) 104)⟩,⟨(R u24 Z2847 24),(R Z6260 u99 99),(R u24 Z2847 24),(R u24 Z2847 24)⟩⟩,⟨⟨(R u8 Z354 8),(R Z4343 u106 106),(R u8 Z354 8),(R u8 Z354 8)⟩,⟨Z1323,(R Z5296 u106 106),Z1323,Z1323⟩,⟨(R u45 Z2302 45),Z5652,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6656,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4576,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R (R Z1464 u76 76) u124 124),(R Z5383 u106 106),(R (R Z1464 u76 76) u124 124),(R (R Z1464 u76 76) u124 124)⟩,⟨(R u113 Z2512 113),(R Z5756 u112 112),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3451,Z6863,Z3451,Z3451⟩⟩,⟨⟨Z960,Z5075,Z960,Z960⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5476 u112 112),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2677,(R (R Z5872 u60 60) u124 124),Z2677,Z2677⟩,⟨Z3716,(R Z7289 u64 64),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u12 (R u8 Z158 8) 12),(R (R Z4180 u60 60) u124 124),(R u12 (R u8 Z158 8) 12),(R u12 (R u8 Z158 8) 12)⟩,⟨(R u24 Z1154 24),Z5207,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R u109 Z2122 109),(R (R Z5584 u60 60) u124 124),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u113 Z2927 113),Z6392,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u12 Z471 12),Z4384,(R u12 Z471 12),(R u12 Z471 12)⟩,⟨(R Z1356 u94 94),Z5314,(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨(R u109 Z2328 109),Z5678,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R Z3208 u94 94),Z6720,(R Z3208 u94 94),(R Z3208 u94 94)⟩⟩,⟨⟨(R Z722 u94 94),(R (R Z4655 u106 106) u112 112),(R Z722 u94 94),(R Z722 u94 94)⟩,⟨(R u93 Z1496 93),(R Z5408 u112 112),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u49 Z2529 49),(R Z5798 u106 106),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3496,Z6921,Z3496,Z3496⟩⟩,⟨⟨(R u24 Z990 24),(R (R Z5099 u60 60) u124 124),(R u24 Z990 24),(R u24 Z990 24)⟩,⟨Z1789,(R Z5499 u112 112),Z1789,Z1789⟩,⟨Z2754,Z6012,Z2754,Z2754⟩,⟨Z3765,Z7495,Z3765,Z3765⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3830,(R Z7698 u99 99),(R u65 Z29 65)⟩,⟨Z1018,Z5136,Z1018,Z1018⟩,⟨(R u104 Z1861 104),Z5522,(R u104 Z1861 104),(R u104 Z1861 104)⟩,⟨Z2784,Z6120,Z2784,Z2784⟩⟩,⟨⟨(R u8 Z260 8),Z4250,(R u8 Z260 8),(R u8 Z260 8)⟩,⟨(R u24 (R u8 Z1207 8) 24),Z5233,(R u24 (R u8 Z1207 8) 24),(R u24 (R u8 Z1207 8) 24)⟩,⟨Z2219,(R (R Z5614 u60 60) u124 124),Z2219,Z2219⟩,⟨(R (R Z2995 u106 106) u124 124),Z6528,(R (R Z2995 u106 106) u124 124),(R (R Z2995 u106 106) u124 124)⟩⟩,⟨⟨Z550,Z4462,Z550,Z550⟩,⟨Z1396,Z5338,Z1396,Z1396⟩,⟨(R u45 Z2394 45),(R (R Z5714 u60 60) u124 124),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨(R (R Z3313 u112 112) u124 124),Z6774,(R (R Z3313 u112 112) u124 124),(R (R Z3313 u112 112) u124 124)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R (R Z4699 u60 60) u112 112) u124 124),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u29 Z1565 29),Z5431,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2586 49),(R Z5842 u106 106),(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3614,Z7042,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3879,(R Z7735 u99 99),(R u65 Z64 65)⟩,⟨(R u29 Z1044 29),Z5164,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1943,Z5545,Z1943,Z1943⟩,⟨(R u103 Z2823 103),(R Z6200 u99 99),(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨(R Z299 u72 72),(R (R Z4302 u60 60) u124 124),(R Z299 u72 72),(R Z299 u72 72)⟩,⟨(R u29 Z1267 29),Z5262,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u12 Z2255 12),(R (R Z5640 u60 60) u124 124),(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z3044,(R Z6584 u99 99),Z3044,Z3044⟩⟩,⟨⟨(R u12 Z573 12),Z4538,(R u12 Z573 12),(R u12 Z573 12)⟩,⟨(R u12 Z1419 12),Z5367,(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R u49 Z2496 49),Z5741,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3361,Z6837,Z3361,Z3361⟩⟩,⟨⟨Z925,(R (R Z4724 u60 60) u124 124),Z925,Z925⟩,⟨(R u24 Z1617 24),(R (R Z5451 u60 60) u124 124),(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨Z2651,Z5859,Z2651,Z2651⟩,⟨Z3665,(R Z7169 u64 64),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4144,Z7825,(R u1 Z102 1)⟩,⟨Z1131,Z5189,Z1131,Z1131⟩,⟨(R u104 (R u103 Z2013 103) 104),(R Z5572 u112 112),(R u104 (R u103 Z2013 103) 104),(R u104 (R u103 Z2013 103) 104)⟩,⟨(R u104 Z2869 104),Z6280,(R u104 Z2869 104),(R u104 Z2869 104)⟩⟩,⟨⟨(R (R (R u8 Z375 8) u16 16) u40 40),(R Z4352 u112 112),(R (R (R u8 Z375 8) u16 16) u40 40),(R (R (R u8 Z375 8) u16 16) u40 40)⟩,⟨Z1330,Z5301,Z1330,Z1330⟩,⟨(R u109 Z2313 109),(R Z5658 u112 112),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3158,(R Z6672 u64 64),Z3158,Z3158⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4588,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1471 29),(R (R Z5387 u60 60) u124 124),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u113 Z2516 113),(R (R (R Z5771 u60 60) u106 106) u124 124),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3456,Z6867,Z3456,Z3456⟩⟩,⟨⟨Z970,Z5082,Z970,Z970⟩,⟨Z1734,Z5480,Z1734,Z1734⟩,⟨(R u49 Z2682 49),Z5956,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3724,Z7346,Z3724,Z3724⟩⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u76 76),Z4196,(R (R Z188 u72 72) u76 76),(R (R Z188 u72 72) u76 76)⟩,⟨Z1160,(R Z5215 u106 106),Z1160,Z1160⟩,⟨Z2150,(R Z5591 u106 106),Z2150,Z2150⟩,⟨(R u113 Z2939 113),Z6412,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z484,(R Z4402 u112 112),Z484,Z484⟩,⟨Z1368,(R Z5320 u106 106),Z1368,Z1368⟩,⟨(R u45 Z2332 45),(R Z5693 u112 112),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3229,Z6737,Z3229,Z3229⟩⟩,⟨⟨(R Z747 u16 16),(R (R (R Z4662 u60 60) u106 106) u124 124),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u29 Z1502 29),(R (R Z5412 u60 60) u124 124),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2549 113),Z5803,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3506,(R Z6958 u64 64),Z3506,Z3506⟩⟩,⟨⟨(R u24 Z994 24),Z5103,(R u24 Z994 24),(R u24 Z994 24)⟩,⟨Z1821,(R (R Z5503 u60 60) u124 124),Z1821,Z1821⟩,⟨Z2764,(R Z6028 u64 64),Z2764,Z2764⟩,⟨Z3773,(R Z7521 u64 64),Z3773,Z3773⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3799,Z7582,(R u1 Z18 1)⟩,⟨Z999,Z5111,Z999,Z999⟩,⟨Z1832,Z5508,Z1832,Z1832⟩,⟨Z2773,Z6060,Z2773,Z2773⟩⟩,⟨⟨(R (R Z193 u72 72) u76 76),Z4220,(R (R Z193 u72 72) u76 76),(R (R Z193 u72 72) u76 76)⟩,⟨Z1190,Z5220,Z1190,Z1190⟩,⟨Z2157,Z5598,Z2157,Z2157⟩,⟨Z2956,Z6436,Z2956,Z2956⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),(R (R Z4410 u60 60) u124 124),(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨Z1383,Z5326,Z1383,Z1383⟩,⟨(R u45 Z2337 45),(R (R (R Z5699 u60 60) u112 112) u124 124),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3245,(R Z6747 u64 64),Z3245,Z3245⟩⟩,⟨⟨(R u80 Z758 80),(R Z4668 u106 106),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u29 Z1507 29),Z5417,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2554 113),(R (R (R Z5808 u60 60) u112 112) u124 124),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3572,(R Z6991 u64 64),Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z35,Z3854,Z7714,Z35⟩,⟨Z1029,(R (R Z5145 u60 60) u124 124),Z1029,Z1029⟩,⟨Z1871,Z5528,Z1871,Z1871⟩,⟨Z2802,Z6154,Z2802,Z2802⟩⟩,⟨⟨Z281,Z4262,Z281,Z281⟩,⟨(R u24 (R u8 Z1213 8) 24),Z5243,(R u24 (R u8 Z1213 8) 24),(R u24 (R u8 Z1213 8) 24)⟩,⟨(R Z2237 u99 99),(R Z5620 u112 112),(R Z2237 u99 99),(R Z2237 u99 99)⟩,⟨Z3011,Z6543,Z3011,Z3011⟩⟩,⟨⟨Z557,Z4478,Z557,Z557⟩,⟨Z1404,(R Z5347 u112 112),Z1404,Z1404⟩,⟨(R u109 Z2421 109),Z5721,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3318,(R Z6805 u64 64),Z3318,Z3318⟩⟩,⟨⟨Z883,(R Z4706 u112 112),Z883,Z883⟩,⟨(R u93 Z1580 93),Z5437,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2591 49),(R Z5848 u106 106),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3620,(R Z7067 u64 64),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3885,Z7761,(R u65 Z69 65)⟩,⟨(R u93 Z1083 93),(R Z5176 u106 106),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u104 Z1962 104),Z5553,(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨Z2831,Z6224,Z2831,Z2831⟩⟩,⟨⟨(R u103 Z341 103),Z4310,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨(R u93 Z1293 93),(R Z5278 u106 106),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R (R (R Z2292 u76 76) u106 106) u124 124),(R Z5645 u112 112),(R (R (R Z2292 u76 76) u106 106) u124 124),(R (R (R Z2292 u76 76) u106 106) u124 124)⟩,⟨(R Z3049 u124 124),(R (R Z6600 u64 64) u99 99),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R u12 Z581 12),Z4546,(R u12 Z581 12),(R u12 Z581 12)⟩,⟨(R u12 Z1430 12),(R Z5375 u106 106),(R u12 Z1430 12),(R u12 Z1430 12)⟩,⟨(R u49 Z2505 49),(R Z5746 u112 112),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3401,(R Z6847 u64 64),Z3401,Z3401⟩⟩,⟨⟨Z932,Z4732,Z932,Z932⟩,⟨(R (R Z1654 u88 88) u94 94),(R Z5459 u112 112),(R (R Z1654 u88 88) u94 94),(R (R Z1654 u88 88) u94 94)⟩,⟨Z2661,(R Z5865 u112 112),Z2661,Z2661⟩,⟨Z3677,Z7243,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4164 u106 106),Z7835,(R u65 Z117 65)⟩,⟨(R Z1146 u94 94),Z5194,(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨(R u104 (R u103 Z2062 103) 104),(R Z5577 u112 112),(R u104 (R u103 Z2062 103) 104),(R u104 (R u103 Z2062 103) 104)⟩,⟨(R u104 Z2878 104),Z6360,(R u104 Z2878 104),(R u104 Z2878 104)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4360 u60 60) u124 124),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1343,(R Z5306 u112 112),Z1343,Z1343⟩,⟨(R u109 Z2318 109),Z5668,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R Z3181 u64 64),(R Z6688 u64 64),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R Z692 u16 16),(R (R Z4612 u60 60) u124 124),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u29 Z1483 29),(R (R (R Z5400 u60 60) u106 106) u124 124),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨Z2522,(R Z5782 u112 112),Z2522,Z2522⟩,⟨Z3464,Z6890,Z3464,Z3464⟩⟩,⟨⟨Z981,Z5087,Z981,Z981⟩,⟨(R Z1760 u106 106),(R Z5492 u106 106),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u113 Z2720 113),Z5980,(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3758,Z7380,Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3811,(R Z7622 u64 64),(R u65 Z22 65)⟩,⟨Z1003,Z5123,Z1003,Z1003⟩,⟨(R Z1840 u40 40),(R Z5514 u106 106),(R Z1840 u40 40),(R Z1840 u40 40)⟩,⟨Z2777,Z6080,Z2777,Z2777⟩⟩,⟨⟨(R u65 Z221 65),(R Z4236 u112 112),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1197 u88 88),Z5225,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2197,Z5604,Z2197,Z2197⟩,⟨(R Z2967 u60 60),Z6496,(R Z2967 u60 60),(R Z2967 u60 60)⟩⟩,⟨⟨(R u12 Z513 12),Z4418,(R u12 Z513 12),(R u12 Z513 12)⟩,⟨Z1388,Z5330,Z1388,Z1388⟩,⟨(R u109 Z2364 109),Z5703,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3263,Z6759,Z3263,Z3263⟩⟩,⟨⟨(R (R u80 (R (R Z825 u72 72) u76 76) 80) u112 112),Z4680,(R (R u80 (R (R Z825 u72 72) u76 76) 80) u112 112),(R (R u80 (R (R Z825 u72 72) u76 76) 80) u112 112)⟩,⟨Z1526,(R Z5424 u106 106),Z1526,Z1526⟩,⟨(R u113 Z2558 113),Z5812,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3579,Z7018,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3868,Z7720,(R u1 Z41 1)⟩,⟨(R Z1036 u88 88),Z5156,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u109 (R u103 Z1899 103) 109),Z5532,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u103 Z2816 103),(R Z6166 u64 64),(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨Z291,Z4276,Z291,Z291⟩,⟨(R u24 (R u8 Z1218 8) 24),Z5249,(R u24 (R u8 Z1218 8) 24),(R u24 (R u8 Z1218 8) 24)⟩,⟨(R Z2241 u99 99),(R (R Z5633 u106 106) u112 112),(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨Z3018,Z6556,Z3018,Z3018⟩⟩,⟨⟨(R Z561 u76 76),Z4510,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨Z1409,Z5354,Z1409,Z1409⟩,⟨(R (R Z2456 u40 40) u64 64),(R Z5734 u106 106),(R (R Z2456 u40 40) u64 64),(R (R Z2456 u40 40) u64 64)⟩,⟨Z3326,Z6812,Z3326,Z3326⟩⟩,⟨⟨Z907,(R (R Z4711 u60 60) u124 124),Z907,Z907⟩,⟨(R u93 Z1590 93),Z5441,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2612 113),(R Z5852 u106 106),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3641,Z7126,Z3641,Z3641⟩⟩⟩,⟨⟨⟨Z88,Z4124,(R (R Z7786 u64 64) u99 99),Z88⟩,⟨(R u24 Z1107 24),(R (R Z5180 u60 60) u124 124),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z1969,Z5557,Z1969,Z1969⟩,⟨Z2840,Z6244,Z2840,Z2840⟩⟩,⟨⟨(R u103 Z345 103),Z4328,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1311,Z5283,Z1311,Z1311⟩,⟨(R u45 Z2298 45),Z5649,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6644,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R (R u12 Z588 12) u16 16),Z4566,(R (R u12 Z588 12) u16 16),(R (R u12 Z588 12) u16 16)⟩,⟨Z1450,(R (R Z5379 u60 60) u124 124),Z1450,Z1450⟩,⟨(R u113 Z2509 113),(R (R Z5750 u60 60) u124 124),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3433,(R Z6852 u99 99),Z3433,Z3433⟩⟩,⟨⟨Z941,Z5069,Z941,Z941⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5468 u112 112),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2673,(R (R Z5869 u60 60) u124 124),Z2673,Z2673⟩,⟨Z3708,(R Z7277 u64 64),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R Z139 u99 99),Z4176,(R Z139 u99 99),(R Z139 u99 99)⟩,⟨(R u24 Z1151 24),Z5204,(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨(R u45 Z2084 45),(R (R Z5581 u60 60) u124 124),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u49 Z2895 49),Z6376,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z459,Z4373,Z459,Z459⟩,⟨Z1353,(R (R Z5310 u60 60) u124 124),Z1353,Z1353⟩,⟨(R u109 Z2323 109),(R Z5675 u112 112),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3196,Z6704,Z3196,Z3196⟩⟩,⟨⟨(R u80 Z708 80),Z4620,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u93 Z1493 93),Z5404,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u49 Z2526 49),(R (R Z5787 u60 60) u124 124),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3489,Z6910,Z3489,Z3489⟩⟩,⟨⟨Z986,Z5096,Z986,Z986⟩,⟨(R Z1786 u39 39),(R (R Z5496 u60 60) u124 124),(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨Z2748,(R Z5996 u99 99),Z2748,Z2748⟩,⟨Z3762,(R Z7396 u64 64),Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3821,Z7690,(R u65 Z26 65)⟩,⟨(R u24 Z1008 24),Z5129,(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨Z1858,Z5519,Z1858,Z1858⟩,⟨Z2781,Z6096,Z2781,Z2781⟩⟩,⟨⟨Z244,Z4246,Z244,Z244⟩,⟨(R u24 Z1203 24),(R Z5230 u112 112),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z2211,(R Z5610 u106 106),Z2211,Z2211⟩,⟨Z2990,Z6516,Z2990,Z2990⟩⟩,⟨⟨(R u12 Z521 12),(R Z4452 u112 112),(R u12 Z521 12),(R u12 Z521 12)⟩,⟨Z1393,(R Z5335 u112 112),Z1393,Z1393⟩,⟨(R u45 Z2383 45),Z5707,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3305,Z6768,Z3305,Z3305⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4695 u112 112),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1556 29),(R (R Z5428 u60 60) u124 124),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2577 49),(R Z5839 u106 106),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3595,Z7029,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3876,(R Z7729 u64 64),(R u1 Z45 1)⟩,⟨(R Z1040 u88 88),Z5161,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R u109 (R u103 Z1912 103) 109),(R Z5537 u112 112),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2820,Z6184,Z2820,Z2820⟩⟩,⟨⟨(R Z295 u72 72),(R Z4293 u112 112),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨(R u24 Z1223 24),Z5256,(R u24 Z1223 24),(R u24 Z1223 24)⟩,⟨Z2247,(R Z5637 u106 106),Z2247,Z2247⟩,⟨Z3041,(R Z6573 u99 99),Z3041,Z3041⟩⟩,⟨⟨(R u12 Z567 12),(R Z4534 u112 112),(R u12 Z567 12),(R u12 Z567 12)⟩,⟨Z1413,Z5362,Z1413,Z1413⟩,⟨(R (R (R Z2460 u16 16) u40 40) u64 64),(R Z5738 u112 112),(R (R (R Z2460 u16 16) u40 40) u64 64),(R (R (R Z2460 u16 16) u40 40) u64 64)⟩,⟨Z3337,Z6833,Z3337,Z3337⟩⟩,⟨⟨Z922,Z4720,Z922,Z922⟩,⟨(R u93 Z1594 93),Z5445,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨Z2628,(R Z5856 u112 112),Z2628,Z2628⟩,⟨Z3651,Z7160,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4136,Z7819,(R u1 Z99 1)⟩,⟨Z1120,(R Z5185 u112 112),Z1120,Z1120⟩,⟨(R u104 (R u103 Z2007 103) 104),(R (R (R Z5569 u60 60) u106 106) u124 124),(R u104 (R u103 Z2007 103) 104),(R u104 (R u103 Z2007 103) 104)⟩,⟨(R u24 Z2853 24),Z6268,(R u24 Z2853 24),(R u24 Z2853 24)⟩⟩,⟨⟨(R u24 (R u8 Z356 8) 24),Z4348,(R u24 (R u8 Z356 8) 24),(R u24 (R u8 Z356 8) 24)⟩,⟨Z1327,(R Z5297 u106 106),Z1327,Z1327⟩,⟨(R u45 Z2303 45),Z5654,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6660,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z4578 u60 60) u124 124),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R (R Z1465 u76 76) u124 124),Z5384,(R (R Z1465 u76 76) u124 124),(R (R Z1465 u76 76) u124 124)⟩,⟨(R u113 Z2513 113),Z5759,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3452,Z6864,Z3452,Z3452⟩⟩,⟨⟨Z967,Z5078,Z967,Z967⟩,⟨Z1712,Z5477,Z1712,Z1712⟩,⟨(R Z2678 u124 124),Z5874,(R Z2678 u124 124),(R Z2678 u124 124)⟩,⟨Z3718,(R Z7291 u64 64),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u12 (R u8 Z159 8) 12),Z4184,(R u12 (R u8 Z159 8) 12),(R u12 (R u8 Z159 8) 12)⟩,⟨(R u24 Z1155 24),Z5208,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R u109 Z2128 109),(R (R Z5585 u60 60) u124 124),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u113 Z2928 113),Z6396,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u12 Z472 12),Z4386,(R u12 Z472 12),(R u12 Z472 12)⟩,⟨(R Z1358 u94 94),Z5315,(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨Z2329,(R (R Z5688 u106 106) u112 112),Z2329,Z2329⟩,⟨(R Z3209 u94 94),Z6724,(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩,⟨⟨Z724,(R (R Z4656 u106 106) u112 112),Z724,Z724⟩,⟨(R u93 Z1497 93),(R (R (R Z5409 u60 60) u112 112) u124 124),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u49 Z2530 49),(R (R (R Z5799 u60 60) u106 106) u124 124),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3498,Z6925,Z3498,Z3498⟩⟩,⟨⟨Z991,Z5100,Z991,Z991⟩,⟨(R Z1791 u39 39),(R (R (R Z5500 u60 60) u112 112) u124 124),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨Z2756,Z6016,Z2756,Z2756⟩,⟨Z3767,(R Z7500 u64 64),Z3767,Z3767⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3843,(R Z7700 u99 99),(R u65 Z30 65)⟩,⟨Z1019,Z5139,Z1019,Z1019⟩,⟨(R u104 Z1862 104),Z5523,(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨Z2785,Z6128,Z2785,Z2785⟩⟩,⟨⟨(R u8 Z261 8),Z4252,(R u8 Z261 8),(R u8 Z261 8)⟩,⟨(R u24 Z1208 24),Z5234,(R u24 Z1208 24),(R u24 Z1208 24)⟩,⟨Z2222,Z5615,Z2222,Z2222⟩,⟨(R (R Z2996 u106 106) u124 124),(R Z6532 u64 64),(R (R Z2996 u106 106) u124 124),(R (R Z2996 u106 106) u124 124)⟩⟩,⟨⟨Z551,Z4463,Z551,Z551⟩,⟨Z1400,Z5339,Z1400,Z1400⟩,⟨(R u45 Z2395 45),Z5715,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨(R Z3314 u112 112),Z6793,(R Z3314 u112 112),(R Z3314 u112 112)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R (R Z4700 u60 60) u112 112) u124 124),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1566 29),Z5432,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2587 49),(R (R (R (R Z5844 u60 60) u106 106) u112 112) u124 124),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3615,Z7046,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3880,(R (R Z7740 u64 64) u99 99),(R u65 Z65 65)⟩,⟨(R u93 Z1070 93),(R Z5172 u106 106),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z1945 u40 40),(R Z5546 u112 112),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u103 Z2827 103),Z6208,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨Z300,(R (R Z4304 u60 60) u124 124),Z300,Z300⟩,⟨(R u93 Z1281 93),(R Z5263 u112 112),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u12 Z2257 12),Z5641,(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z3045,(R Z6588 u99 99),Z3045,Z3045⟩⟩,⟨⟨(R u12 Z574 12),Z4539,(R u12 Z574 12),(R u12 Z574 12)⟩,⟨(R u12 Z1421 12),(R Z5368 u112 112),(R u12 Z1421 12),(R u12 Z1421 12)⟩,⟨(R u49 Z2497 49),Z5742,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3368,(R Z6838 u64 64),Z3368,Z3368⟩⟩,⟨⟨Z926,(R (R Z4727 u60 60) u124 124),Z926,Z926⟩,⟨(R (R Z1629 u16 16) u64 64),Z5453,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R Z2652 u60 60),(R (R Z5860 u60 60) u124 124),(R Z2652 u60 60),(R Z2652 u60 60)⟩,⟨Z3666,Z7177,Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4146,(R Z7826 u64 64),(R u1 Z103 1)⟩,⟨Z1140,(R (R Z5190 u60 60) u124 124),Z1140,Z1140⟩,⟨(R u103 Z2019 103),Z5573,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨Z2871,Z6284,Z2871,Z2871⟩⟩,⟨⟨(R u1 Z408 1),Z4353,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1335,Z5302,Z1335,Z1335⟩,⟨(R u109 Z2314 109),Z5659,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3175,Z6676,Z3175,Z3175⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4595 u106 106),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1472 29),Z5388,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u113 Z2517 113),(R Z5772 u106 106),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3458,(R Z6868 u64 64),Z3458,Z3458⟩⟩,⟨⟨Z971,(R Z5083 u112 112),Z971,Z971⟩,⟨Z1735,(R Z5488 u106 106),Z1735,Z1735⟩,⟨Z2705,Z5960,Z2705,Z2705⟩,⟨Z3733,Z7348,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),Z4198,(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨Z1161,Z5216,Z1161,Z1161⟩,⟨Z2151,(R Z5593 u112 112),Z2151,Z2151⟩,⟨Z2942,(R Z6416 u99 99),Z2942,Z2942⟩⟩,⟨⟨Z491,(R Z4403 u112 112),Z491,Z491⟩,⟨Z1369,Z5321,Z1369,Z1369⟩,⟨(R u45 Z2333 45),Z5694,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R Z3232 u64 64),Z6738,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R Z748 u16 16),(R (R (R Z4663 u60 60) u106 106) u124 124),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u29 Z1503 29),Z5413,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u113 Z2550 113),(R (R Z5804 u60 60) u124 124),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3531,Z6964,Z3531,Z3531⟩⟩,⟨⟨(R u24 Z995 24),Z5106,(R u24 Z995 24),(R u24 Z995 24)⟩,⟨Z1822,Z5504,Z1822,Z1822⟩,⟨Z2768,Z6031,Z2768,Z2768⟩,⟨Z3793,(R Z7551 u64 64),Z3793,Z3793⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37080 ok37080)
