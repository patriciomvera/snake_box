import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1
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
private def s39026 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3342663) (lf 57349) (lf 57349)) (node (lf 10330573028832560971784) (lf 954875276826345539) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 1441222253865304120) (lf 8265006131814288850990) (lf 1441222253865304120) (lf 1441222253865304120)) (node (lf 1990885) (lf 138005219033136) (lf 1990885) (lf 1990885))) (node (node (lf 11208417415) (lf 3482023) (lf 11208417415) (lf 11208417415)) (node (lf 125905424130181) (lf 963869285968166928) (lf 125905424130181) (lf 125905424130181)) (node (lf 59928820162629) (lf 1130538755527983112) (lf 59928820162629) (lf 59928820162629)) (node (lf 7315693613) (lf 138004682096744) (lf 7315693613) (lf 7315693613))) (node (node (lf 112711552966797) (lf 98966247596056) (lf 112711552966797) (lf 112711552966797)) (node (lf 846771849111306380) (lf 8265105198911463276568) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 48933972369477) (lf 698140415546802196) (lf 48933972369477) (lf 48933972369477)) (node (lf 17248985273) (lf 90169885884436) (lf 17248985273) (lf 17248985273))) (node (node (lf 46730922074117) (lf 112161461657676) (lf 46730922074117) (lf 46730922074117)) (node (lf 3825524759) (lf 963869286907691038) (lf 3825524759) (lf 3825524759)) (node (lf 1777879) (lf 851995) (lf 1777879) (lf 1777879)) (node (lf 3375385) (lf 118760544075846) (lf 3375385) (lf 3375385)))) (node (node (node (lf 1335431) (lf 3424597) (lf 1335431) (lf 1335431)) (node (lf 237595) (lf 810731505474273296) (lf 237595) (lf 237595)) (node (lf 1630403) (lf 1008923976355545174) (lf 1630403) (lf 1630403)) (node (lf 7047258149) (lf 1130512371275055172) (lf 7047258149) (lf 7047258149))) (node (node (lf 10268778631) (lf 3359103) (lf 10268778631) (lf 10268778631)) (node (lf 127005338427527) (lf 810733705034432536) (lf 127005338427527) (lf 127005338427527)) (node (lf 130306960629901) (lf 1130504670935449612) (lf 130306960629901) (lf 130306960629901)) (node (lf 131407344877742) (lf 78074452492296) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 96216999387275) (lf 92369446264860) (lf 96216999387275) (lf 96216999387275)) (node (lf 11142328842871013457934) (lf 810742501396021276) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 119311307415701) (lf 137998642249748) (lf 119311307415701) (lf 119311307415701)) (node (lf 208915800096828) (lf 108861718052886) (lf 208915800096828) (lf 208915800096828))) (node (node (lf 99516339626117) (lf 878307491996762156) (lf 99516339626117) (lf 99516339626117)) (node (lf 12416622745) (lf 98967724818478) (lf 12416622745) (lf 12416622745)) (node (lf 1827027) (lf 882795697320525860) (lf 1827027) (lf 1827027)) (node (lf 3195173) (lf 17180917864) (lf 3195173) (lf 3195173)))) (node (node (node (lf 2483200005) (lf 3473755) (lf 2483200005) (lf 2483200005)) (node (lf 990878240020267148) (lf 6346391609265000529936) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1630279) (lf 138005084799003) (lf 1630279) (lf 1630279)) (node (lf 7986815079) (lf 972886381565771846) (lf 7986815079) (lf 7986815079))) (node (node (lf 80396297311661228071944203) (lf 107213659176976) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 1400875) (lf 98967322034200) (lf 1400875) (lf 1400875)) (node (lf 1504262754050588742) (lf 1130537656284774412) (lf 1504262754050588742) (lf 1504262754050588742)) (node (lf 16443662515) (lf 78074720927756) (lf 16443662515) (lf 16443662515))) (node (node (lf 44531361898505) (lf 1008892084880957468) (lf 44531361898505) (lf 44531361898505)) (node (lf 1369129474381430828) (lf 1008905283047260188) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 47834326425623) (lf 1130512368188047382) (lf 47834326425623) (lf 47834326425623)) (node (lf 3162371) (lf 135250937036836) (lf 3162371) (lf 3162371))) (node (node (lf 2080563219) (lf 918841538044854318) (lf 2080563219) (lf 2080563219)) (node (lf 1564851) (lf 1008918477992099916) (lf 1564851) (lf 1564851)) (node (lf 1008927826794610844) (lf 936839992360697894) (lf 1008927826794610844) (lf 1008927826794610844)) (node (lf 3457327) (lf 972867686445547556) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1543577607) (lf 3342691) (lf 1543577607) (lf 1543577607)) (node (lf 352291) (lf 6420241635954756255760) (lf 352291) (lf 352291)) (node (lf 972891882010476680) (lf 137997836484616) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 197919140266084) (lf 1071971070926241872) (lf 197919140266084) (lf 197919140266084))) (node (node (lf 81000834017446539126980612) (lf 963877532305375248) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 59926403964965) (lf 7822203197156533583896) (lf 59926403964965) (lf 59926403964965)) (node (lf 1843409) (lf 891797947900542990) (lf 1843409) (lf 1843409)) (node (lf 1103514964915290292) (lf 9529851918) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 936828446616682632) (lf 918841536971112478) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 103916265447589) (lf 6420241643651337650206) (lf 103916265447589) (lf 103916265447589)) (node (lf 8191327264458147414166) (lf 1269808) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3211529) (lf 16375513136) (lf 3211529) (lf 3211529))) (node (node (lf 963857191877664902) (lf 123157383241824) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 499757) (lf 7822284272944942678060) (lf 499757) (lf 499757)) (node (lf 141302345474257) (lf 107762541953072) (lf 141302345474257) (lf 141302345474257)) (node (lf 3375425) (lf 9445705857616602398800) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 155655) (lf 3457357) (lf 155655) (lf 155655)) (node (lf 101715094462601) (lf 1008918477656555596) (lf 101715094462601) (lf 101715094462601)) (node (lf 106115624304824) (lf 7896161322331974303790) (lf 106115624304824) (lf 106115624304824)) (node (lf 1990887) (lf 891813891691561016) (lf 1990887) (lf 1990887))) (node (node (lf 1122313) (lf 3277173) (lf 1122313) (lf 1122313)) (node (lf 6641602578041397330052) (lf 7896071233846752313360) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 12249124497688531386436) (lf 698139315498287116) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 15906726061) (lf 140754333728872) (lf 15906726061) (lf 15906726061))) (node (node (lf 7527046286980976582794) (lf 878307490654584856) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 8707709974640019669132) (lf 7084261378811794538524) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 46734814781461) (lf 747682760227078164) (lf 46734814781461) (lf 46734814781461)) (node (lf 140753999134904) (lf 114359142055956) (lf 140753999134904) (lf 140753999134904))) (node (node (lf 86321931657363) (lf 117660831776854) (lf 86321931657363) (lf 86321931657363)) (node (lf 7986372647) (lf 7896071241543333707806) (lf 7986372647) (lf 7986372647)) (node (lf 1777877) (lf 16846258284) (lf 1777877) (lf 1777877)) (node (lf 3391773) (lf 118761215164496) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1597579) (lf 3424599) (lf 1597579) (lf 1597579)) (node (lf 1286299) (lf 8264825971336519286800) (lf 1286299) (lf 1286299)) (node (lf 11953940565911115702338) (lf 7896161332227578953792) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 7852564549) (lf 107762542248004) (lf 7852564549) (lf 7852564549))) (node (node (lf 9731907717) (lf 3473791) (lf 9731907717) (lf 9731907717)) (node (lf 1035920284480454790) (lf 7895909108658213191704) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 8707854109071898132620) (lf 1130512367516958732) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 17248919761) (lf 7969660047360073564168) (lf 17248919761) (lf 17248919761))) (node (node (lf 96217938911371) (lf 783712101566103580) (lf 96217938911371) (lf 96217938911371)) (node (lf 105015105872015) (lf 7895981168451274506268) (lf 105015105872015) (lf 105015105872015)) (node (lf 9003002018649834406084) (lf 1130537656821645332) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 210015311806574) (lf 135249997512726) (lf 210015311806574) (lf 210015311806574))) (node (node (lf 6641530511650192507012) (lf 963864884029186092) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 864792845361676440) (lf 1008901985317683246) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 1728715) (lf 90170356203556) (lf 1728715) (lf 1728715)) (node (lf 3326245) (lf 135256305746036) (lf 3326245) (lf 3326245)))) (node (node (node (lf 10000343173) (lf 3375457) (lf 10000343173) (lf 10000343173)) (node (lf 1302559) (lf 7526983229984559317008) (lf 1302559) (lf 1302559)) (node (lf 1035945575395639430) (lf 698136016694919176) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7449927751) (lf 1062958374113345606) (lf 7449927751) (lf 7449927751))) (node (node (lf 13624270987) (lf 98966986424336) (lf 13624270987) (lf 13624270987)) (node (lf 90068884478223274941366282) (lf 963862689435271192) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1504262753647902734) (lf 698139315632504846) (lf 1504262753647902734) (lf 1504262753647902734)) (node (lf 9224480056519836713138) (lf 118756651761676) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 44533509398541) (lf 107213659291678) (lf 44533509398541) (lf 44533509398541)) (node (lf 1466419) (lf 8265006121918684200988) (lf 1466419) (lf 1466419)) (node (lf 12617969311018801217558) (lf 85222218334230) (lf 12617969311018801217558) (lf 12617969311018801217558)) (node (lf 3260675) (lf 118758396592166) (lf 3260675) (lf 3260675))) (node (node (lf 5838725143) (lf 1008901980485607470) (lf 5838725143) (lf 5838725143)) (node (lf 1466539) (lf 810743601981407276) (lf 1466539) (lf 1466539)) (node (lf 1843297) (lf 91269867831334) (lf 1843297) (lf 1843297)) (node (lf 3244337) (lf 1062963868517138480) (lf 3244337) (lf 3244337)))) (node (node (node (lf 2617368583) (lf 3260777) (lf 2617368583) (lf 2617368583)) (node (lf 1400995) (lf 7822194185559232315408) (lf 1400995) (lf 1400995)) (node (lf 118761216049288) (lf 1130511267736879112) (lf 118761216049288) (lf 118761216049288)) (node (lf 24160051300) (lf 1153059507275825232) (lf 24160051300) (lf 24160051300))) (node (node (lf 95118293049483) (lf 1008913528579162128) (lf 95118293049483) (lf 95118293049483)) (node (lf 59926672416805) (lf 918833290231250968) (lf 59926672416805) (lf 59926672416805)) (node (lf 1728595) (lf 972862741193359374) (lf 1728595) (lf 1728595)) (node (lf 974951) (lf 130851414065166) (lf 974951) (lf 974951))) (node (node (lf 1543675923) (lf 963857187447791646) (lf 1543675923) (lf 1543675923)) (node (lf 134702591025301) (lf 7822194193255813709854) (lf 134702591025301) (lf 134702591025301)) (node (lf 9076798001593970114710) (lf 13153894427) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3358987) (lf 118759604551736) (lf 3358987) (lf 3358987))) (node (node (lf 31337759301653) (lf 918839882200670272) (lf 31337759301653) (lf 31337759301653)) (node (lf 12953559197) (lf 7896125292435443646508) (lf 12953559197) (lf 12953559197)) (node (lf 1153045214564942032) (lf 114359611818032) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3506497)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3457359) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 119309428007061) (lf 1008922871206674499) (lf 119309428007061) (lf 119309428007061)) (node (lf 140750441922744) (lf 954868686199095360) (lf 140750441922744) (lf 140750441922744)) (node (lf 1925315) (lf 138001058168888) (lf 1925315) (lf 1925315))) (node (node (lf 1188959098322862084) (lf 3187075) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 8412526040113556504708) (lf 8265060158517142978576) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12249124497688531337228) (lf 9395462156) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 1067481769849749676) (lf 1153059509154873452) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 25840603766799) (lf 963853888912908312) (lf 25840603766799) (lf 25840603766799)) (node (lf 61026184060971) (lf 8264852999531353325596) (lf 61026184060971) (lf 61026184060971)) (node (lf 64327403610133) (lf 882790749048438804) (lf 64327403610133) (lf 64327403610133)) (node (lf 140753864687800) (lf 135249863294996) (lf 140753864687800) (lf 140753864687800))) (node (node (lf 117108525670547) (lf 783720904101576748) (lf 117108525670547) (lf 117108525670547)) (node (lf 1396180759429398550) (lf 8265060166213724373022) (lf 1396180759429398550) (lf 1396180759429398550)) (node (lf 15101272217) (lf 16509747227) (lf 15101272217) (lf 15101272217)) (node (lf 3522845) (lf 14496366680) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1089541) (lf 3211609) (lf 1089541) (lf 1089541)) (node (lf 1286173) (lf 6420169578360718196752) (lf 1286173) (lf 1286173)) (node (lf 14295867589) (lf 8265105227498765598796) (lf 14295867589) (lf 14295867589)) (node (lf 15906676933) (lf 1071964473856475204) (lf 15906676933) (lf 15906676933))) (node (node (lf 92919001391241) (lf 684626312694005776) (lf 92919001391241) (lf 92919001391241)) (node (lf 101716168335497) (lf 6420178589958019465240) (lf 101716168335497) (lf 101716168335497)) (node (lf 7449747531) (lf 1130522263121756172) (lf 7449747531) (lf 7449747531)) (node (lf 17181819088) (lf 9127198728) (lf 17181819088) (lf 17181819088))) (node (node (lf 783705509597364358) (lf 864780749122306076) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 1071952929991475342) (lf 7527055294175667142684) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 9003002017000365523092) (lf 16845553686) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2105473) (lf 936831192845123606) (lf 2105473) (lf 2105473))) (node (node (lf 7822230220957683957892) (lf 1008913530458210348) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 417835) (lf 117659825143894) (lf 417835) (lf 417835)) (node (lf 1663131) (lf 1107975678689460260) (lf 1663131) (lf 1663131)) (node (lf 3326247) (lf 882795691481890852) (lf 3326247) (lf 3326247)))) (node (node (node (lf 11074117765) (lf 3490145) (lf 11074117765) (lf 11074117765)) (node (lf 105014031999119) (lf 774711504548495376) (lf 105014031999119) (lf 105014031999119)) (node (lf 14564335815) (lf 1130485978969063432) (lf 14564335815) (lf 14564335815)) (node (lf 16577847527) (lf 1098987171132375110) (lf 16577847527) (lf 16577847527))) (node (node (lf 24740957888523) (lf 878307490117713936) (lf 24740957888523) (lf 24740957888523)) (node (lf 11745452171) (lf 7084324427007554584600) (lf 11745452171) (lf 11745452171)) (node (lf 6510223377) (lf 16845488142) (lf 6510223377) (lf 6510223377)) (node (lf 1675403390463279188) (lf 738667307924226060) (lf 1675403390463279188) (lf 1675403390463279188))) (node (node (lf 10035389090457605750796) (lf 783713201077731358) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 16308936883) (lf 8265105201110486532124) (lf 16308936883) (lf 16308936883)) (node (lf 119311441649815) (lf 1130534358420930582) (lf 119311441649815) (lf 119311441649815)) (node (lf 3326211) (lf 12348489776) (lf 3326211) (lf 3326211))) (node (node (lf 118208171548823) (lf 105565196410944) (lf 118208171548823) (lf 118208171548823)) (node (lf 2056363) (lf 7895990184446622285868) (lf 2056363) (lf 2056363)) (node (lf 193522637217880) (lf 1071947981182058534) (lf 193522637217880) (lf 193522637217880)) (node (lf 3424567) (lf 7969885260326791331908) (lf 3424567) (lf 3424567)))) (node (node (node (lf 4765048839) (lf 3506539) (lf 4765048839) (lf 4765048839)) (node (lf 10773348923200854310916) (lf 7084333429808762830864) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 614411) (lf 137997836943368) (lf 614411) (lf 614411)) (node (lf 16040960235) (lf 1130534362850115672) (lf 16040960235) (lf 16040960235))) (node (node (lf 95117487743109) (lf 711652308504789016) (lf 95117487743109) (lf 95117487743109)) (node (lf 90673421184014633310388236) (lf 7527136356769936703512) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 102158438002440724053245970) (lf 1062934733740933134) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 135805928259798) (lf 9445480641351349747726) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 12013707411) (lf 94569275613228) (lf 12013707411) (lf 12013707411)) (node (lf 9002857885867424759972) (lf 7084333437505344225310) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 53332287348761) (lf 13288824902) (lf 53332287348761) (lf 53332287348761)) (node (lf 3244301) (lf 114362363281476) (lf 3244301) (lf 3244301))) (node (node (lf 48932092846103) (lf 954870336271843392) (lf 48932092846103) (lf 48932092846103)) (node (lf 12953575599) (lf 864790096179101742) (lf 12953575599) (lf 12953575599)) (node (lf 827459) (lf 10402725936) (lf 827459) (lf 827459)) (lf 3195205)))) (node (node (node (node (lf 1335429) (lf 3293523) (lf 1335429) (lf 1335429)) (node (lf 7969822186296669536392) (lf 5829855753602429288464) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 581699) (lf 963882482523619404) (lf 581699) (lf 581699)) (node (lf 1876069) (lf 1130537659237564472) (lf 1876069) (lf 1876069))) (node (node (lf 84122371432583) (lf 3416479) (lf 84122371432583) (lf 84122371432583)) (node (lf 10847144907794593103878) (lf 5829873772398985314328) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 114912724033677) (lf 1130494775330652172) (lf 114912724033677) (lf 114912724033677)) (node (lf 909415) (lf 1153059509289091182) (lf 909415) (lf 909415))) (node (node (lf 2080497671) (lf 711654505380560924) (lf 2080497671) (lf 2080497671)) (node (lf 61026049810447) (lf 918826693429919772) (lf 61026049810447) (lf 61026049810447)) (node (lf 12544308436063486623764) (lf 936833944576983060) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 7852630077) (lf 7969930269934786052116) (lf 7852630077) (lf 7852630077))) (node (node (lf 117108525703317) (lf 98967589773356) (lf 117108525703317) (lf 117108525703317)) (node (lf 106115288703129) (lf 98967590600748) (lf 106115288703129) (lf 106115288703129)) (node (lf 1810643) (lf 17181139072) (lf 1810643) (lf 1810643)) (node (lf 3473695) (lf 135254426697816) (lf 3473695) (lf 3473695)))) (node (node (node (lf 4630585349) (lf 3342681) (lf 4630585349) (lf 4630585349)) (node (lf 1279055281468424204) (lf 7822122127965194256400) (lf 1279055281468424204) (lf 1279055281468424204)) (node (lf 14295801989) (lf 2056219) (lf 14295801989) (lf 14295801989)) (node (lf 15369543845) (lf 1130538759554515012) (lf 15369543845) (lf 15369543845))) (node (node (lf 6198790635083801870468) (lf 878287698908119056) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 92919873962120) (lf 7822131139562495524888) (lf 92919873962120) (lf 92919873962120)) (node (lf 7449747471) (lf 1130533258238197772) (lf 7449747471) (lf 7449747471)) (node (lf 7852679219) (lf 135249057988616) (lf 7852679219) (lf 7852679219))) (node (node (lf 1187857) (lf 918841536836894748) (lf 1187857) (lf 1187857)) (node (lf 35737416622125) (lf 864790094971142172) (lf 35737416622125) (lf 35737416622125)) (node (lf 65426915254343) (lf 1130504671606538262) (lf 65426915254343) (lf 65426915254343)) (node (lf 8657838145) (lf 114360215797796) (lf 8657838145) (lf 8657838145))) (node (node (lf 2080579607) (lf 864786796906020910) (lf 2080579607) (lf 2080579607)) (node (lf 1548467) (lf 963875884648546368) (lf 1548467) (lf 1548467)) (node (lf 15101304989) (lf 882796796832153638) (lf 15101304989) (lf 15101304989)) (node (lf 3457325) (lf 1107975676205858852) (lf 3457325) (lf 3457325)))) (node (node (node (lf 13221798021) (lf 3195235) (lf 13221798021) (lf 13221798021)) (node (lf 999903581552459918) (lf 918826692624613392) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 14027366537) (lf 738675560167014408) (lf 14027366537) (lf 14027366537)) (node (lf 16577781927) (lf 1153059506604736582) (lf 16577781927) (lf 16577781927))) (node (node (lf 42334217707533) (lf 954842291477438480) (lf 42334217707533) (lf 42334217707533)) (node (lf 26941055131685) (lf 8264916047727113371672) (lf 26941055131685) (lf 26941055131685)) (node (lf 1712333) (lf 85221681004558) (lf 1712333) (lf 1712333)) (node (lf 16443547861) (lf 9445705820233207054348) (lf 16443547861) (lf 16443547861))) (node (node (lf 114908697059469) (lf 864780749256523806) (lf 114908697059469) (lf 114908697059469)) (node (lf 101716973740181) (lf 864783498035593246) (lf 101716973740181) (lf 101716973740181)) (node (lf 135804653068487) (lf 11007123492) (lf 135804653068487) (lf 135804653068487)) (node (lf 3482023) (lf 14496235568) (lf 3482023) (lf 3482023))) (node (node (lf 711652314142883974) (lf 116560313475156) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 4362575917) (lf 954862088592457772) (lf 4362575917) (lf 4362575917)) (node (lf 141302345490649) (lf 1107976778201088038) (lf 141302345490649) (lf 141302345490649)) (node (lf 3473723) (lf 9445705851019532632132) (lf 3473723) (lf 3473723)))) (node (node (node (lf 13355786375) (lf 3260781) (lf 13355786375) (lf 13355786375)) (node (lf 95119098552453) (lf 8264925050528321617936) (lf 95119098552453) (lf 95119098552453)) (node (lf 1679437) (lf 1130534357481406472) (lf 1679437) (lf 1679437)) (node (lf 1941613) (lf 1153059507812696152) (lf 1941613) (lf 1941613))) (node (node (lf 112711552868493) (lf 783709901133471768) (lf 112711552868493) (lf 112711552868493)) (node (lf 130303739125925) (lf 7822338305145354944536) (lf 130303739125925) (lf 130303739125925)) (node (lf 16309215443) (lf 1098963530759962638) (lf 16309215443) (lf 16309215443)) (node (lf 17249001689) (lf 9445705821332718682126) (lf 17249001689) (lf 17249001689))) (node (node (lf 1220629) (lf 12080971939) (lf 1220629) (lf 1220629)) (node (lf 9002857885867424645268) (lf 8264925058224903012382) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1549291054346960920) (lf 16846028880) (lf 1549291054346960920) (lf 1549291054346960920)) (node (lf 3408145) (lf 134153572876356) (lf 3408145) (lf 3408145))) (node (node (lf 48932092846089) (lf 1008911876090232867) (lf 48932092846089) (lf 48932092846089)) (node (lf 1581121) (lf 1008905284255219758) (lf 1581121) (lf 1581121)) (node (lf 548899) (lf 130852286480432) (lf 548899) (lf 548899)) (lf 3162439))))) (node (node (node (node (node (lf 286725) (lf 3375437) (lf 286725) (lf 286725)) (node (lf 84122774184073) (lf 954875284275494988) (lf 84122774184073) (lf 84122774184073)) (node (lf 1441222253865304112) (lf 7822338317239982850094) (lf 1441222253865304112) (lf 1441222253865304112)) (node (lf 1876163) (lf 140754333728816) (lf 1876163) (lf 1876163))) (node (node (lf 13355901063) (lf 3178869) (lf 13355901063) (lf 13355901063)) (node (lf 99517413499013) (lf 1008905282241953808) (lf 99517413499013) (lf 99517413499013)) (node (lf 44535388872717) (lf 1153059502443986952) (lf 44535388872717) (lf 44535388872717)) (node (lf 7315497005) (lf 138005084799080) (lf 7315497005) (lf 7315497005))) (node (node (lf 6346382602072256233604) (lf 107214464548888) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1062952877763674276) (lf 6346391615862070296604) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 64327403610195) (lf 1130485979774369812) (lf 64327403610195) (lf 64327403610195)) (node (lf 16443449529) (lf 9932505108) (lf 16443449529) (lf 16443449529))) (node (node (lf 46731190509573) (lf 112163273637964) (lf 46731190509573) (lf 46731190509573)) (node (lf 7986421799) (lf 1008905283181477918) (lf 7986421799) (lf 7986421799)) (node (lf 14564384921) (lf 1269864) (lf 14564384921) (lf 14564384921)) (node (lf 3408153) (lf 130855172161606) (lf 3408153) (lf 3408153)))) (node (node (node (lf 1597575) (lf 3473749) (lf 1597575) (lf 1597575)) (node (lf 253979) (lf 7084234350616960499728) (lf 253979) (lf 253979)) (node (lf 1663171) (lf 7822338327135587500096) (lf 1663171) (lf 1663171)) (node (lf 7852630117) (lf 936856485035114564) (lf 7852630117) (lf 7852630117))) (node (node (lf 11342520455) (lf 3383707) (lf 11342520455) (lf 11342520455)) (node (lf 783718705347707014) (lf 7084252369413516525592) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 8707854109071898132676) (lf 882790748511567884) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 17248936173) (lf 639585920856735752) (lf 17248936173) (lf 17248936173))) (node (node (lf 87420906365063) (lf 107213659275292) (lf 87420906365063) (lf 87420906365063)) (node (lf 11142328842320922066958) (lf 7084324429206577840156) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 134704738771093) (lf 1130533258775068692) (lf 134704738771093) (lf 134704738771093)) (node (lf 208914994790460) (lf 114359276273686) (lf 208914994790460) (lf 208914994790460))) (node (node (lf 117108525670533) (lf 918828892922937388) (lf 117108525670533) (lf 117108525670533)) (node (lf 12953526441) (lf 864786797241565230) (lf 12953526441) (lf 12953526441)) (node (lf 1827019) (lf 891802896575283236) (lf 1827019) (lf 1827019)) (node (lf 3227941) (lf 134156257230956) (lf 3227941) (lf 3227941)))) (node (node (node (lf 4630683653) (lf 3490139) (lf 4630683653) (lf 4630683653)) (node (lf 990895282651873428) (lf 6420178585559972954128) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 12027736550504384708614) (lf 138005219033115) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7047274567) (lf 1130522267014070342) (lf 7047274567) (lf 7047274567))) (node (node (lf 9597722763) (lf 774708755769425936) (lf 9597722763) (lf 9597722763)) (node (lf 3154485291) (lf 864783497632940056) (lf 3154485291) (lf 3154485291)) (node (lf 1504246260973486094) (lf 1107970729880502284) (lf 1504246260973486094) (lf 1504246260973486094)) (node (lf 16577880275) (lf 9395634188) (lf 16577880275) (lf 16577880275))) (node (node (lf 44533509398543) (lf 1008913529384468508) (lf 44533509398543) (lf 44533509398543)) (node (lf 1369121227842879504) (lf 7527136358968959959068) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 65426781003799) (lf 936833944711200790) (lf 65426781003799) (lf 65426781003799)) (node (lf 3187075) (lf 140748495257636) (lf 3187075) (lf 3187075))) (node (node (lf 47830836371475) (lf 954858784151683107) (lf 47830836371475) (lf 47830836371475)) (node (lf 1564843) (lf 963886879764824148) (lf 1564843) (lf 1564843)) (node (lf 15101321431) (lf 1130517866820010022) (lf 15101321431) (lf 15101321431)) (node (lf 3506479) (lf 9076870031144286797860) (lf 3506479) (lf 3506479)))) (node (node (node (lf 2617319431) (lf 3178857) (lf 2617319431) (lf 2617319431)) (node (lf 417827) (lf 810742500590714896) (lf 417827) (lf 417827)) (node (lf 114362498449544) (lf 828747552714588168) (lf 114362498449544) (lf 114362498449544)) (node (lf 197919140266084) (lf 1130534362313244752) (lf 197919140266084) (lf 197919140266084))) (node (node (lf 86321394720907) (lf 1008885487810928656) (lf 86321394720907) (lf 86321394720907)) (node (lf 59926403964941) (lf 7895990173451506008088) (lf 59926403964941) (lf 59926403964941)) (node (lf 15101206673) (lf 1130512367651176462) (lf 15101206673) (lf 15101206673)) (node (lf 2023543) (lf 108861181181966) (lf 2023543) (lf 2023543))) (node (node (lf 114358941237388) (lf 954849988058570782) (lf 114358941237388) (lf 114358941237388)) (node (lf 103916265447573) (lf 810742501530239006) (lf 103916265447573) (lf 103916265447573)) (node (lf 9076798002144061571222) (lf 2056240) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3227913) (lf 16509747248) (lf 3227913) (lf 3227913))) (node (node (lf 963857191810515078) (lf 123157382692931) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 499741) (lf 7896071249239915102252) (lf 499741) (lf 499741)) (node (lf 141302345441489) (lf 138001863180336) (lf 141302345441489) (lf 141302345441489)) (node (lf 3408193) (lf 1153035862406922320) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 286727) (lf 3490125) (lf 286727) (lf 286727)) (node (lf 119309428007063) (lf 1008918473160097859) (lf 119309428007063) (lf 119309428007063)) (node (lf 1153027620231151800) (lf 8265096203806836424750) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1892547) (lf 1130512370469748792) (lf 1892547) (lf 1892547))) (node (node (lf 13745036271623) (lf 3309941) (lf 13745036271623) (lf 13745036271623)) (node (lf 8412526040113757855906) (lf 8265006115321614434320) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 12248998395249496195084) (lf 1130484879725854732) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 15906676941) (lf 1071986464089030764) (lf 15906676941) (lf 15906676941))) (node (node (lf 7527046286980775231620) (lf 918817891968114712) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1062952877763625100) (lf 7526983236581629083676) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 64327135158293) (lf 1130494775867523092) (lf 64327135158293) (lf 64327135158293)) (node (lf 1153056760913395896) (lf 118757188632596) (lf 1153056760913395896) (lf 1153056760913395896))) (node (node (lf 99516071190675) (lf 123156577386531) (lf 99516071190675) (lf 99516071190675)) (node (lf 7986372631) (lf 8265006123018195828766) (lf 7986372631) (lf 7986372631)) (node (lf 14564368537) (lf 15973179502) (lf 14564368537) (lf 14564368537)) (node (lf 3440925) (lf 130855843250256) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1335443) (lf 3473751) (lf 1335443) (lf 1335443)) (node (lf 1302683) (lf 5829873768000938803216) (lf 1302683) (lf 1302683)) (node (lf 11953868503918561476612) (lf 8265096213702441074752) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 7852564517) (lf 138001863475268) (lf 7852564517) (lf 7852564517))) (node (node (lf 92919001325701) (lf 3506559) (lf 92919001325701) (lf 92919001325701)) (node (lf 1035923583015338118) (lf 8264843990133075312664) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 8707854107422429315212) (lf 936833944040112140) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 140753462198480) (lf 82472499068936) (lf 140753462198480) (lf 140753462198480))) (node (node (lf 96217938911367) (lf 878297595318222876) (lf 96217938911367) (lf 96217938911367)) (node (lf 131403384938639) (lf 8264916049926136627228) (lf 131403384938639) (lf 131403384938639)) (node (lf 8117540287063797563540) (lf 1130538756333289492) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 25636634742) (lf 140747555733526) (lf 25636634742) (lf 25636634742))) (node (node (lf 7822122132367603810436) (lf 1008900880973791267) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 499763) (lf 105565197238336) (lf 499763) (lf 499763)) (node (lf 2056403) (lf 1062939682415673380) (lf 2056403) (lf 2056403)) (node (lf 3162407) (lf 140753863966836) (lf 3162407) (lf 3162407)))) (node (node (node (lf 11074084997) (lf 3408225) (lf 11074084997) (lf 11074084997)) (node (lf 157232243359766) (lf 7822131135164449013776) (lf 157232243359766) (lf 157232243359766)) (node (lf 14027382981) (lf 1130481580922486792) (lf 14027382981) (lf 14027382981)) (node (lf 7449927719) (lf 1130533262130511942) (lf 7449927719) (lf 7449927719))) (node (node (lf 7453250302387237781643) (lf 98965710725136) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 11745468587) (lf 1008898685709058072) (lf 11745468587) (lf 11745468587)) (node (lf 1712209) (lf 1130484879860072462) (lf 1712209) (lf 1712209)) (node (lf 2007157) (lf 130851279847436) (lf 2007157) (lf 2007157))) (node (node (lf 44533509398537) (lf 774708756708950046) (lf 44533509398537) (lf 44533509398537)) (node (lf 417811) (lf 7896125283639350624284) (lf 417811) (lf 417811)) (node (lf 12618104419557713788950) (lf 137998776467478) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 3285391) (lf 130853024677926) (lf 3285391) (lf 3285391))) (node (node (lf 87421443301523) (lf 1008913530592428078) (lf 87421443301523) (lf 87421443301523)) (node (lf 1466523) (lf 7084333445201925619756) (lf 1466523) (lf 1466523)) (node (lf 70925010280529) (lf 137999850209318) (lf 70925010280529) (lf 70925010280529)) (node (lf 3309873) (lf 1153040260453302320) (lf 3309873) (lf 3309873)))) (node (node (node (lf 4764852231) (lf 3309929) (lf 4764852231) (lf 4764852231)) (node (lf 1466531) (lf 7895981161854204739600) (lf 1466531) (lf 1466531)) (node (lf 630859) (lf 891797947497889800) (lf 630859) (lf 630859)) (node (lf 7449976939) (lf 138003205652568) (lf 7449976939) (lf 7449976939))) (node (node (lf 112710479093899) (lf 734172511369134104) (lf 112710479093899) (lf 112710479093899)) (node (lf 59926672416781) (lf 954862087250280472) (lf 59926672416781) (lf 59926672416781)) (node (lf 5839167571) (lf 1130522263255973902) (lf 5839167571) (lf 5839167571)) (node (lf 974935) (lf 135249460641806) (lf 974935) (lf 974935))) (node (node (lf 3422724115) (lf 1008893184392323102) (lf 3422724115) (lf 3422724115)) (node (lf 103915996881045) (lf 7895981169550786134046) (lf 103915996881045) (lf 103915996881045)) (node (lf 1777753) (lf 13154607172) (lf 1777753) (lf 1777753)) (node (lf 3457291) (lf 12348883000) (lf 3457291) (lf 3457291))) (node (node (lf 48929945346069) (lf 918841539252813888) (lf 48929945346069) (lf 48929945346069)) (node (lf 12685058221) (lf 8265060173910305767468) (lf 12685058221) (lf 12685058221)) (node (lf 1153045214564909264) (lf 138002668585008) (lf 1153045214564909264) (lf 1153045214564909264)) (lf 3522881)))) (node (node (node (node (lf 1106053) (lf 3539279) (lf 1106053) (lf 1106053)) (node (lf 828746454143238280) (lf 1008922877850550356) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 140750441906360) (lf 963875885453852736) (lf 140750441906360) (lf 140750441906360)) (node (lf 1925283) (lf 1130533261190987832) (lf 1925283) (lf 1925283))) (node (node (lf 1188963496369373188) (lf 3219847) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 1368103) (lf 7896161305839299887120) (lf 1368103) (lf 1368103)) (node (lf 130305886871749) (lf 10403020812) (lf 130305886871749) (lf 130305886871749)) (node (lf 1957999) (lf 1130537662861443182) (lf 1957999) (lf 1957999))) (node (node (lf 2080514063) (lf 1008895936929988632) (lf 2080514063) (lf 2080514063)) (node (lf 26941189316623) (lf 783718704608559132) (lf 26941189316623) (lf 26941189316623)) (node (lf 64327135043605) (lf 1130511268542185492) (lf 64327135043605) (lf 64327135043605)) (node (lf 2056435) (lf 140747421515796) (lf 2056435) (lf 2056435))) (node (node (lf 117110136283283) (lf 783720897659125804) (lf 117110136283283) (lf 117110136283283)) (node (lf 1396180759429300246) (lf 7896161313535881281566) (lf 1396180759429300246) (lf 1396180759429300246)) (node (lf 1777817) (lf 16510050422) (lf 1777817) (lf 1777817)) (node (lf 3359007) (lf 129756868477016) (lf 3359007) (lf 3359007)))) (node (node (node (lf 872488965) (lf 3227993) (lf 872488965) (lf 872488965)) (node (lf 10478020865789331144716) (lf 810733704497561616) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 15369609413) (lf 137997836312584) (lf 15369609413) (lf 15369609413)) (node (lf 15906676901) (lf 1130534361507938372) (lf 15906676901) (lf 15906676901))) (node (node (lf 10268844169) (lf 878285499884830736) (lf 10268844169) (lf 10268844169)) (node (lf 101716168319113) (lf 810734804546076696) (lf 101716168319113) (lf 101716168319113)) (node (lf 5436432399) (lf 85221547245580) (lf 5436432399) (lf 5436432399)) (node (lf 17181802704) (lf 101164197019656) (lf 17181802704) (lf 17181802704))) (node (node (lf 783713206245908618) (lf 864776894858919964) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 1071961176664260750) (lf 7822203199355556839452) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 9003002018649834291348) (lf 738675561106538518) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 1056865) (lf 11006246948) (lf 1056865) (lf 1056865))) (node (node (lf 7822230220957885309060) (lf 98967723819043) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 417819) (lf 123157383282784) (lf 417819) (lf 417819)) (node (lf 9224371956932425629850) (lf 91269867372582) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3244331) (lf 891802890870849572) (lf 3244331) (lf 3244331)))) (node (node (node (lf 13221601413) (lf 3514795) (lf 13221601413) (lf 13221601413)) (node (lf 855771350710796430) (lf 783718703803252752) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 14027382921) (lf 9127026696) (lf 14027382921) (lf 14027382921)) (node (lf 16040911047) (lf 1130537660177088582) (lf 16040911047) (lf 16040911047))) (node (node (lf 42333143932939) (lf 918823943845543952) (lf 42333143932939) (lf 42333143932939)) (node (lf 15772016811) (lf 7527046284777389129752) (lf 15772016811) (lf 15772016811)) (node (lf 53331750395921) (lf 738675560569667598) (lf 53331750395921) (lf 53331750395921)) (node (lf 16443662549) (lf 936825693676109836) (lf 16443662549) (lf 16443662549))) (node (node (lf 10035389090457605750792) (lf 98966986539038) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 16308920467) (lf 774711505488019486) (lf 16308920467) (lf 16308920467)) (node (lf 135804250415255) (lf 1098963531296833558) (lf 135804250415255) (lf 135804250415255)) (node (lf 3350935) (lf 13153894448) (lf 3350935) (lf 3350935))) (node (node (lf 118207768879239) (lf 107215270084672) (lf 118207768879239) (lf 118207768879239)) (node (lf 2056347) (lf 8264925065921484406828) (lf 2056347) (lf 2056347)) (node (lf 193522637217872) (lf 1130534359494672422) (lf 193522637217872) (lf 193522637217872)) (node (lf 3522871) (lf 936856481612562500) (lf 3522871) (lf 3522871)))) (node (node (node (lf 9597689991) (lf 3178861) (lf 9597689991) (lf 9597689991)) (node (lf 1315106069256880132) (lf 7527055287578597376016) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 15772262603) (lf 1062934733338279944) (lf 15772262603) (lf 15772262603)) (node (lf 16040943819) (lf 1130537661385048152) (lf 16040943819) (lf 16040943819))) (node (node (lf 112709673787525) (lf 107213659242520) (lf 112709673787525) (lf 112709673787525)) (node (lf 90673421238059478307651596) (lf 7822284261949826400280) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 14430150867) (lf 1130533258372415502) (lf 14430150867) (lf 14430150867)) (node (lf 17249001717) (lf 1152999578522746894) (lf 17249001717) (lf 17249001717))) (node (node (lf 12013723795) (lf 107213927809068) (lf 12013723795) (lf 12013723795)) (node (lf 9002857885867424759956) (lf 7527055295275178770462) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 53332287332377) (lf 16845946950) (lf 53332287332377) (lf 53332287332377)) (node (lf 3293453) (lf 118760409858116) (lf 3293453) (lf 3293453))) (node (node (lf 31337759285257) (lf 963875879145439267) (lf 31337759285257) (lf 31337759285257)) (node (lf 12953575583) (lf 918833291707645998) (lf 12953575583) (lf 12953575583)) (node (lf 843843) (lf 16845176880) (lf 843843) (lf 843843)) (lf 3227973)))) (node (node (node (node (lf 1597573) (lf 3342675) (lf 1597573) (lf 1597573)) (node (lf 972878684850667656) (lf 756688309945827344) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 614467) (lf 1008918478797406284) (lf 614467) (lf 614467)) (node (lf 7315726437) (lf 1130538758749208632) (lf 7315726437) (lf 7315726437))) (node (node (lf 92918464454791) (lf 3473789) (lf 92918464454791) (lf 92918464454791)) (node (lf 96218610196615) (lf 756690509505986584) (lf 96218610196615) (lf 96218610196615)) (node (lf 130306155323533) (lf 85221546786828) (lf 130306155323533) (lf 130306155323533)) (node (lf 909359) (lf 1153059509691744372) (lf 909359) (lf 909359))) (node (node (lf 3154370575) (lf 711654507528044572) (lf 3154370575) (lf 3154370575)) (node (lf 61026049777679) (lf 963862689703706652) (lf 61026049777679) (lf 61026049777679)) (node (lf 12544308434414017740820) (lf 1130517865612050452) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 208915800162412) (lf 90170020102166) (lf 208915800162412) (lf 208915800162412))) (node (node (lf 99516071190661) (lf 864785690750451747) (lf 99516071190661) (lf 99516071190661)) (node (lf 12953526453) (lf 864785697729937452) (lf 12953526453) (lf 12953526453)) (node (lf 1810635) (lf 17181925504) (lf 1810635) (lf 1810635)) (node (lf 3490079) (lf 140751984918616) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1409392645) (lf 3359067) (lf 1409392645) (lf 1409392645)) (node (lf 103914386137229) (lf 7895909104260166680592) (lf 103914386137229) (lf 103914386137229)) (node (lf 125908377247941) (lf 137999849668635) (lf 125908377247941) (lf 125908377247941)) (node (lf 1099008066820014244) (lf 1153059506470518852) (lf 1099008066820014244) (lf 1099008066820014244))) (node (node (lf 1006739467) (lf 711647910458277904) (lf 1006739467) (lf 1006739467)) (node (lf 828755251310133384) (lf 7895918115857467949080) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 7449698375) (lf 1071941932861472780) (lf 7449698375) (lf 7449698375)) (node (lf 7986896979) (lf 140746616209416) (lf 7986896979) (lf 7986896979))) (node (node (lf 9346855575561) (lf 954848888547205148) (lf 9346855575561) (lf 9346855575561)) (node (lf 26941189365777) (lf 918833290499686428) (lf 26941189365777) (lf 26941189365777)) (node (lf 48934106488855) (lf 882790749182656534) (lf 48934106488855) (lf 48934106488855)) (node (lf 2105569) (lf 118758262374436) (lf 2105569) (lf 2105569))) (node (node (lf 47830836387863) (lf 864786790463569966) (lf 47830836387863) (lf 47830836387863)) (node (lf 1548459) (lf 1008911880922333248) (lf 1548459) (lf 1548459)) (node (lf 14832804045) (lf 1130511269750145062) (lf 14832804045) (lf 14832804045)) (node (lf 3506477) (lf 1153011673150652452) (lf 3506477) (lf 3506477)))) (node (node (node (lf 7231862348606289805445) (lf 3228003) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 8191210140077751713934) (lf 954855489643642896) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 14564237449) (lf 747682759421771784) (lf 14564237449) (lf 14564237449)) (node (lf 15503777959) (lf 1130522267685158992) (lf 15503777959) (lf 15503777959))) (node (node (lf 42333143932933) (lf 954870333050617872) (lf 42333143932933) (lf 42333143932933)) (node (lf 26941055131661) (lf 810743600639229976) (lf 26941055131661) (lf 26941055131661)) (node (lf 14027432081) (lf 1130504671069667342) (lf 14027432081) (lf 14027432081)) (node (lf 16443547829) (lf 82472901722126) (lf 16443547829) (lf 16443547829))) (node (node (lf 114908697059465) (lf 864777994370547742) (lf 114908697059465) (lf 114908697059465)) (node (lf 99517816152213) (lf 918826693564137502) (lf 99517816152213) (lf 99517816152213)) (node (lf 122609976533143) (lf 11141341222) (lf 122609976533143) (lf 122609976533143)) (node (lf 3514795) (lf 852016) (lf 3514795) (lf 3514795))) (node (node (lf 7895918115861830975622) (lf 116560312827971) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 4362575901) (lf 963869287847215148) (lf 4362575901) (lf 4362575901)) (node (lf 141302345490641) (lf 1130538757541249062) (lf 141302345490641) (lf 141302345490641)) (node (lf 3506491) (lf 936857581124190278) (lf 3506491) (lf 3506491)))) (node (node (node (lf 10134610055) (lf 3309933) (lf 10134610055) (lf 10134610055)) (node (lf 125905692598437) (lf 864790094165835792) (lf 125905692598437) (lf 125905692598437)) (node (lf 59928551710789) (lf 1098963530357309448) (lf 59928551710789) (lf 59928551710789)) (node (lf 7315742797) (lf 129752774836328) (lf 7315742797) (lf 7315742797))) (node (node (lf 95118293049477) (lf 783715955561054232) (lf 95118293049477) (lf 95118293049477)) (node (lf 103915460010125) (lf 7896125281440327368728) (lf 103915460010125) (lf 103915460010125)) (node (lf 14430134419) (lf 1107970730014720014) (lf 14430134419) (lf 14430134419)) (node (lf 17249001657) (lf 82473304375316) (lf 17249001657) (lf 17249001657))) (node (node (lf 15944596496403) (lf 13087703208) (lf 15944596496403) (lf 15944596496403)) (node (lf 3825623079) (lf 864790095105359902) (lf 3825623079) (lf 3825623079)) (node (lf 14564384981) (lf 14496235547) (lf 14564384981) (lf 14564384981)) (node (lf 3457297) (lf 135253084520516) (lf 3457297) (lf 3457297))) (node (node (lf 10330573011789929414664) (lf 1008911880586788928) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 70922862534705) (lf 7527136368864564609070) (lf 70922862534705) (lf 70922862534705)) (node (lf 106994141370981130044981282) (lf 134150821412912) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3211591))))) (node (node (node (node (node (lf 548869) (lf 3391821) (lf 548869) (lf 548869)) (node (lf 101715094462613) (lf 963882476215304227) (lf 101715094462613) (lf 101715094462613)) (node (lf 1441222253865271344) (lf 7896125293534955274286) (lf 1441222253865271344) (lf 1441222253865271344)) (node (lf 1876131) (lf 882806692436803640) (lf 1876131) (lf 1876131))) (node (node (lf 13356032135) (lf 3195253) (lf 13356032135) (lf 13356032135)) (node (lf 125906229502117) (lf 7527136352371890192400) (lf 125906229502117) (lf 125906229502117)) (node (lf 59928820162573) (lf 698136016963354636) (lf 59928820162573) (lf 59928820162573)) (node (lf 13429720636300764741676) (lf 135250333057128) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 7526974222789667537028) (lf 864774695634100248) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1062944631225090188) (lf 6420178592157042720796) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 48933972369429) (lf 10403086356) (lf 48933972369429) (lf 48933972369429)) (node (lf 17248755897) (lf 101165002326036) (lf 17248755897) (lf 17248755897))) (node (node (lf 83418980732527781374738436) (lf 116561320149076) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 7986421783) (lf 7527136360068471586846) (lf 7986421783) (lf 7986421783)) (node (lf 14564384921) (lf 2056296) (lf 14564384921) (lf 14564384921)) (node (lf 3424537) (lf 135253218738246) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1204363) (lf 3359063) (lf 1204363) (lf 1204363)) (node (lf 221203) (lf 7526956208386795044880) (lf 221203) (lf 221203)) (node (lf 1728707) (lf 7896125303430559924288) (lf 1728707) (lf 1728707)) (node (lf 7315693637) (lf 972885282054144068) (lf 7315693637) (lf 7315693637))) (node (node (lf 84122371432581) (lf 3408255) (lf 84122371432581) (lf 84122371432581)) (node (lf 1035923583082487970) (lf 7526974227183351070744) (lf 1035923583082487970) (lf 1035923583082487970)) (node (lf 8117504253868195217548) (lf 1130511268005314572) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16040960209) (lf 5534689829625983565832) (lf 16040960209) (lf 16040960209))) (node (node (lf 96216999387271) (lf 774708756574732316) (lf 96216999387271) (lf 96216999387271)) (node (lf 96218744414351) (lf 7527046286976412385308) (lf 96218744414351) (lf 96218744414351)) (node (lf 134705007206597) (lf 1071941933398343700) (lf 134705007206597) (lf 134705007206597)) (node (lf 8658018415) (lf 118757322850326) (lf 8658018415) (lf 8658018415))) (node (node (lf 117110136348821) (lf 918841537910636588) (lf 117110136348821) (lf 117110136348821)) (node (lf 12953526425) (lf 918829992770109486) (lf 12953526425) (lf 12953526425)) (node (lf 2056415) (lf 1130512369127571492) (lf 2056415) (lf 2056415)) (node (lf 3260709) (lf 135255768875116) (lf 3260709) (lf 3260709)))) (node (node (node (lf 4630814725) (lf 3539291) (lf 4630814725) (lf 4630814725)) (node (lf 990895282651873420) (lf 810734804009205776) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 15503909063) (lf 698134917183275016) (lf 15503909063) (lf 15503909063)) (node (lf 7047274535) (lf 108862053875782) (lf 7047274535) (lf 7047274535))) (node (node (lf 13624254603) (lf 774698305241579536) (lf 13624254603) (lf 13624254603)) (node (lf 3154468875) (lf 918826693161484312) (lf 3154468875) (lf 3154468875)) (node (lf 1504262754050588686) (lf 1130538755796418572) (lf 1504262754050588686) (lf 1504262754050588686)) (node (lf 16577880243) (lf 101164465455116) (lf 16577880243) (lf 16577880243))) (node (node (lf 26939175837705) (lf 92369916772382) (lf 26939175837705) (lf 26939175837705)) (node (lf 1369129474381430800) (lf 7822284264148849655836) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 65426780905495) (lf 1130517865746268182) (lf 65426780905495) (lf 65426780905495)) (node (lf 3195139) (lf 11140464678) (lf 3195139) (lf 3195139))) (node (node (lf 5838659603) (lf 963865983540813870) (lf 5838659603) (lf 5838659603)) (node (lf 1564827) (lf 1008922876038611028) (lf 1564827) (lf 1564827)) (node (lf 15101321375) (lf 972868789379727398) (lf 15101321375) (lf 15101321375)) (node (lf 3178801) (lf 1153012772662280230) (lf 3178801) (lf 3178801)))) (node (node (node (lf 4764803079) (lf 3211625) (lf 4764803079) (lf 4764803079)) (node (lf 1351843) (lf 7084324422609508073488) (lf 1351843) (lf 1351843)) (node (lf 118760544960648) (lf 1130504670667014152) (lf 118760544960648) (lf 118760544960648)) (node (lf 197919140266084) (lf 1130537660848177232) (lf 197919140266084) (lf 197919140266084))) (node (node (lf 95117487743115) (lf 1008895936393117712) (lf 95117487743115) (lf 95117487743115)) (node (lf 33538393350181) (lf 8264925054926368129048) (lf 33538393350181) (lf 33538393350181)) (node (lf 1712273) (lf 936833944174329870) (lf 1712273) (lf 1712273)) (node (lf 7986896983) (lf 114358739402766) (lf 7986896983) (lf 7986896983))) (node (node (lf 114358941237384) (lf 954849988058832926) (lf 114358941237384) (lf 114358941237384)) (node (lf 101716973625493) (lf 7084324430306089467934) (lf 101716973625493) (lf 101716973625493)) (node (lf 9076770979996205891734) (lf 12349300792) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3293449) (lf 17180917808) (lf 3293449) (lf 3293449))) (node (node (lf 1253401) (lf 123158390014048) (lf 1253401) (lf 1253401)) (node (lf 12953559221) (lf 8265006130714777223212) (lf 12953559221) (lf 12953559221)) (node (lf 1013431976714764496) (lf 108862053597232) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3440961)))) (node (node (node (node (lf 548871) (lf 3359055) (lf 548871) (lf 548871)) (node (lf 101715094446217) (lf 1008918479804039244) (lf 101715094446217) (lf 101715094446217)) (node (lf 1153027620231151800) (lf 8265105211006091182126) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1892515) (lf 1130517868027969592) (lf 1892515) (lf 1892515))) (node (node (lf 9739988966106397196292) (lf 3252619) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 8412490009117514285188) (lf 7822338300747308433424) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 12249124497688531386380) (lf 698140415009931276) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 15906676909) (lf 1130534364192292972) (lf 15906676909) (lf 15906676909))) (node (node (lf 7527046286980976582788) (lf 918841536568459288) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 1433647) (lf 7822131141761518780444) (lf 1433647) (lf 1433647)) (node (lf 64327403610181) (lf 85222083657748) (lf 64327403610181) (lf 64327403610181)) (node (lf 135256306548920) (lf 129752305074196) (lf 135256306548920) (lf 135256306548920))) (node (node (lf 117108257235091) (lf 123156577935456) (lf 117108257235091) (lf 117108257235091)) (node (lf 7986274327) (lf 7822338308443889827870) (lf 7986274327) (lf 7986274327)) (node (lf 14564368537) (lf 16846274670) (lf 14564368537) (lf 14564368537)) (node (lf 3473693) (lf 135253889826896) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1597587) (lf 3490135) (lf 1597587) (lf 1597587)) (node (lf 1269907) (lf 756690508969115664) (lf 1269907) (lf 1269907)) (node (lf 11953940561512599404548) (lf 8265105220901695832128) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 6778560549) (lf 1062957274601717828) (lf 6778560549) (lf 6778560549))) (node (node (lf 10268778629) (lf 3539327) (lf 10268778629) (lf 10268778629)) (node (lf 101716168335525) (lf 756691609017630744) (lf 101716168335525) (lf 101716168335525)) (node (lf 8707854109071898083468) (lf 1130517865075179532) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 17181819116) (lf 6789077433839769534472) (lf 17181819116) (lf 17181819116))) (node (node (lf 6420178585566483398790) (lf 98966986522652) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 855780147877691534) (lf 810743600907665436) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 9003002018649834406036) (lf 1153059503249293332) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 25636634734) (lf 738672805482364950) (lf 25636634734) (lf 25636634734))) (node (node (lf 7822230220957885309074) (lf 1008900885470511148) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 499755) (lf 112162267005004) (lf 499755) (lf 499755)) (node (lf 1728667) (lf 1071946881670430756) (lf 1728667) (lf 1728667)) (node (lf 3211559) (lf 7305658340891777351716) (lf 3211559) (lf 3211559)))) (node (node (node (lf 13221568645) (lf 3440993) (lf 13221568645) (lf 13221568645)) (node (lf 157232243359758) (lf 7895918111459421437968) (lf 157232243359758) (lf 157232243359758)) (node (lf 14564253893) (lf 698139315229851656) (lf 14564253893) (lf 14564253893)) (node (lf 7986798663) (lf 1071965573368102982) (lf 7986798663) (lf 7986798663))) (node (node (lf 1155085) (lf 864780748316999696) (lf 1155085) (lf 1155085)) (node (lf 11611234443) (lf 6420241640352802766872) (lf 11611234443) (lf 11611234443)) (node (lf 6510223437) (lf 698140415144149006) (lf 6510223437) (lf 6510223437)) (node (lf 7852679253) (lf 135249326424076) (lf 7852679253) (lf 7852679253))) (node (node (lf 10035244958226898321416) (lf 774706001822973982) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 942131) (lf 8265060165114212745244) (lf 942131) (lf 942131)) (node (lf 12618104419007622332438) (lf 1130533258909286422) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3293443) (lf 135251071254566) (lf 3293443) (lf 3293443))) (node (node (lf 118207768879251) (lf 105565196386339) (lf 118207768879251) (lf 118207768879251)) (node (lf 2056371) (lf 7527055302971760164908) (lf 2056371) (lf 2056371)) (node (lf 1585337444088873040) (lf 1062940781927301158) (lf 1585337444088873040) (lf 1585337444088873040)) (node (lf 3326257) (lf 1153052355081388080) (lf 3326257) (lf 3326257)))) (node (node (node (lf 2617434119) (lf 3342697) (lf 2617434119) (lf 2617434119)) (node (lf 1351717) (lf 8264916043329066860560) (lf 1351717) (lf 1351717)) (node (lf 7181279307) (lf 1130512367248523272) (lf 7181279307) (lf 7181279307)) (node (lf 7315742763) (lf 1130533263338471512) (lf 7315742763) (lf 7315742763))) (node (node (lf 112711552835723) (lf 702645109250031640) (lf 112711552835723) (lf 112711552835723)) (node (lf 59926403915789) (lf 963869286505037848) (lf 59926403915789) (lf 59926403915789)) (node (lf 7718215763) (lf 85221681463310) (lf 7718215763) (lf 7718215763)) (node (lf 16577880279) (lf 140747018862606) (lf 16577880279) (lf 16577880279))) (node (node (lf 5570207763) (lf 1008893184392585246) (lf 5570207763) (lf 5570207763)) (node (lf 134702322458773) (lf 8264916051025648255006) (lf 134702322458773) (lf 134702322458773)) (node (lf 53332287348821) (lf 16845930564) (lf 53332287348821) (lf 53332287348821)) (node (lf 3178765) (lf 135252279214136) (lf 3178765) (lf 3178765))) (node (node (lf 31337759301641) (lf 954868679756480547) (lf 31337759301641) (lf 31337759301641)) (node (lf 12685058205) (lf 7896161321232462676012) (lf 12685058205) (lf 12685058205)) (node (lf 1153045214430691536) (lf 118757658394672) (lf 1153045214430691536) (lf 1153045214430691536)) (lf 3547567)))) (node (node (node (node (lf 1138821) (lf 3244369) (lf 1138821) (lf 1138821)) (node (lf 972861642219094152) (lf 1008923970718318659) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1597507) (lf 1008911881727639616) (lf 1597507) (lf 1597507)) (node (lf 1990819) (lf 1071957876786708536) (lf 1990819) (lf 1990819))) (node (node (lf 1188963496839159814) (lf 3375485) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 3154436103) (lf 8265096187314162008080) (lf 3154436103) (lf 3154436103)) (node (lf 121510062301381) (lf 738675560435449868) (lf 121510062301381) (lf 121510062301381)) (node (lf 909419) (lf 1108016360619688046) (lf 909419) (lf 909419))) (node (node (lf 3154255887) (lf 1008889885857701912) (lf 3154255887) (lf 3154255887)) (node (lf 61026184060967) (lf 98967322066972) (lf 61026184060967) (lf 61026184060967)) (node (lf 12544308436063486623812) (lf 891797948303196180) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 2056427) (lf 738671705970737172) (lf 2056427) (lf 2056427))) (node (node (lf 86321931657349) (lf 878297596391964716) (lf 86321931657349) (lf 86321931657349)) (node (lf 1515577) (lf 8265105202209998159902) (lf 1515577) (lf 1515577)) (node (lf 190221015138330) (lf 16846340214) (lf 190221015138330) (lf 190221015138330)) (node (lf 3408159) (lf 130856380121176) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1409359877) (lf 3277145) (lf 1409359877) (lf 1409359877)) (node (lf 1279038238836817932) (lf 7084252365015470014480) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 13758931077) (lf 137998641618964) (lf 13758931077) (lf 13758931077)) (node (lf 16443547845) (lf 1130537660042870852) (lf 16443547845) (lf 16443547845))) (node (node (lf 11342585993) (lf 734172510832263184) (lf 11342585993) (lf 11342585993)) (node (lf 828755251310133384) (lf 7084261376612771282968) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 7449747527) (lf 137998105378828) (lf 7449747527) (lf 7449747527)) (node (lf 7986913395) (lf 114358336749576) (lf 7986913395) (lf 7986913395))) (node (node (lf 783713206245908614) (lf 878307490923020316) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 1071961176664227982) (lf 7895990175650529263644) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1761367) (lf 747682760361295894) (lf 1761367) (lf 1761367)) (node (lf 1056833) (lf 101166076067876) (lf 1056833) (lf 1056833))) (node (node (lf 1237015) (lf 98967724777518) (lf 1237015) (lf 1237015)) (node (lf 1414163271698956314) (lf 918839888374759488) (lf 1414163271698956314) (lf 1414163271698956314)) (node (lf 15101305045) (lf 137999849750566) (lf 15101305045) (lf 15101305045)) (node (lf 3326251) (lf 972867685371478052) (lf 3326251) (lf 3326251)))) (node (node (node (lf 11074183301) (lf 3539297) (lf 11074183301) (lf 11074183301)) (node (lf 999886538786652302) (lf 98967321968656) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 14564253833) (lf 10402988040) (lf 14564253833) (lf 14564253833)) (node (lf 16040911015) (lf 1107994367903711259) (lf 16040911015) (lf 16040911015))) (node (node (lf 24740957921293) (lf 918813493921603600) (lf 24740957921293) (lf 24740957921293)) (node (lf 8633859947400709554314) (lf 7822194189957278826520) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1513262256791060496) (lf 747682759824424974) (lf 1513262256791060496) (lf 1513262256791060496)) (node (lf 16443662517) (lf 7969930265536739541004) (lf 16443662517) (lf 16443662517))) (node (node (lf 10035389090457605734408) (lf 98966650249246) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 1089970077883973778) (lf 783718704742776862) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 135804116164807) (lf 1130537656955863062) (lf 135804116164807) (lf 135804116164807)) (node (lf 3416479) (lf 13288128560) (lf 3416479) (lf 3416479))) (node (node (lf 118208171532435) (lf 112162266964044) (lf 118208171532435) (lf 118208171532435)) (node (lf 9224227824150015983770) (lf 864790096044884012) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1585337444088873040) (lf 1098969578946330662) (lf 1585337444088873040) (lf 1585337444088873040)) (node (lf 3359035) (lf 972885278631592004) (lf 3359035) (lf 3359035)))) (node (node (node (lf 10134560903) (lf 3195245) (lf 10134560903) (lf 10134560903)) (node (lf 10773348923200854310916) (lf 7822203192758487072784) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 13758980235) (lf 1130533257969762312) (lf 13758980235) (lf 13758980235)) (node (lf 16040943787) (lf 1108004263508508699) (lf 16040943787) (lf 16040943787))) (node (node (lf 95118293082253) (lf 774702703288090648) (lf 95118293082253) (lf 95118293082253)) (node (lf 90673421238059478307602444) (lf 7896071238244798824472) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 16309199059) (lf 1071941932995690510) (lf 16309199059) (lf 16309199059)) (node (lf 16577896665) (lf 882783599270068238) (lf 16577896665) (lf 16577896665))) (node (node (lf 14161207443) (lf 95668787241006) (lf 14161207443) (lf 14161207443)) (node (lf 9002839869819446395028) (lf 7822203200455068467230) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1549291054346977364) (lf 13959299099) (lf 1549291054346977364) (lf 1549291054346977364)) (node (lf 3162383) (lf 129755526299716) (lf 3162383) (lf 3162383))) (node (node (lf 48929945329673) (lf 963875879145463872) (lf 48929945329673) (lf 48929945329673)) (node (lf 12819226783) (lf 954862088726675502) (lf 12819226783) (lf 12819226783)) (node (lf 876611) (lf 129752774836272) (lf 876611) (lf 876611)) (lf 3293509)))) (node (node (node (node (lf 1138823) (lf 3375445) (lf 1138823) (lf 1138823)) (node (lf 972878684850651272) (lf 6346364587667236257808) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 680003) (lf 963886880570130516) (lf 680003) (lf 680003)) (node (lf 7852597349) (lf 1153059505665212472) (lf 7852597349) (lf 7852597349))) (node (node (lf 9731907719) (lf 3506557) (lf 9731907719) (lf 9731907719)) (node (lf 127005338443943) (lf 6346382606463792283672) (lf 127005338443943) (lf 127005338443943)) (node (lf 130306960629957) (lf 137998104920076) (lf 130306960629957) (lf 130306960629957)) (node (lf 16040943791) (lf 1153059509825962102) (lf 16040943791) (lf 16040943791))) (node (node (lf 81604190059559036492267526) (lf 878288799225069596) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 11142049619144025096206) (lf 1008898685977493532) (lf 11142049619144025096206) (lf 11142049619144025096206)) (node (lf 134704470319301) (lf 1130522263658627092) (lf 134704470319301) (lf 134704470319301)) (node (lf 1711438234930479164) (lf 10066722838) (lf 1711438234930479164) (lf 1711438234930479164))) (node (node (lf 117108257235077) (lf 864785697394393132) (lf 117108257235077) (lf 117108257235077)) (node (lf 101716973658265) (lf 918828893258481708) (lf 101716973658265) (lf 101716973658265)) (node (lf 2056413) (lf 747687708499165220) (lf 2056413) (lf 2056413)) (node (lf 3522847) (lf 15972810856) (lf 3522847) (lf 3522847)))) (node (node (node (lf 2483134469) (lf 3391835) (lf 2483134469) (lf 2483134469)) (node (lf 121506572181645) (lf 8264843985735028801552) (lf 121506572181645) (lf 121506572181645)) (node (lf 117111747289221) (lf 138001057775643) (lf 117111747289221) (lf 117111747289221)) (node (lf 1892455) (lf 936857584546742342) (lf 1892455) (lf 1892455))) (node (node (lf 2885787659) (lf 92369916657680) (lf 2885787659) (lf 2885787659)) (node (lf 101166412513416) (lf 8264852997332330070040) (lf 101166412513416) (lf 101166412513416)) (node (lf 7449698319) (lf 1130534357749841932) (lf 7449698319) (lf 7449698319)) (node (lf 16577896691) (lf 74773770403848) (lf 16577896691) (lf 16577896691))) (node (node (lf 26939175854093) (lf 963856087936163868) (lf 26939175854093) (lf 26939175854093)) (node (lf 35737416622097) (lf 954862087518715932) (lf 35737416622097) (lf 35737416622097)) (node (lf 65426915254295) (lf 1130511268676403222) (lf 65426915254295) (lf 65426915254295)) (node (lf 2105537) (lf 11006705700) (lf 2105537) (lf 2105537))) (node (node (lf 1677910023) (lf 878307492130979886) (lf 1677910023) (lf 1677910023)) (node (lf 1548443) (lf 954875282463555660) (lf 1548443) (lf 1548443)) (node (lf 14832803997) (lf 891803996086911014) (lf 14832803997) (lf 14832803997)) (node (lf 3359023) (lf 8781478931584518651940) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1105927) (lf 3260771) (lf 1105927) (lf 1105927)) (node (lf 303139) (lf 963862688898400272) (lf 303139) (lf 303139)) (node (lf 14564335753) (lf 1130494775062216712) (lf 14564335753) (lf 14564335753)) (node (lf 1108016365720617126) (lf 114359612014672) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 42334217805837) (lf 963849490866135056) (lf 42334217805837) (lf 42334217805837)) (node (lf 59926672416811) (lf 7084333434206809341976) (lf 59926672416811) (lf 59926672416811)) (node (lf 15101206733) (lf 882790748645785614) (lf 15101206733) (lf 15101206733)) (node (lf 16443416757) (lf 90169483231246) (lf 16443416757) (lf 16443416757))) (node (node (lf 114908697043081) (lf 878307491057238046) (lf 114908697043081) (lf 114908697043081)) (node (lf 134702322573477) (lf 963862689837924382) (lf 134702322573477) (lf 134702322573477)) (node (lf 135804116066455) (lf 16845684774) (lf 135804116066455) (lf 135804116066455)) (node (lf 3547567) (lf 15838576688) (lf 3547567) (lf 3547567))) (node (node (lf 963857191877664914) (lf 117659824472131) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 532541) (lf 1008905284121002028) (lf 532541) (lf 532541)) (node (lf 123709890961617) (lf 1153059504457252902) (lf 123709890961617) (lf 123709890961617)) (node (lf 3522875) (lf 9445705852119044259910) (lf 3522875) (lf 3522875)))) (node (node (node (lf 11208351879) (lf 3342701) (lf 11208351879) (lf 11208351879)) (node (lf 99517145063557) (lf 918833289694380048) (lf 99517145063557) (lf 99517145063557)) (node (lf 42336231399437) (lf 1130537656016338952) (lf 42336231399437) (lf 42336231399437)) (node (lf 7315742765) (lf 138004547862632) (lf 7315742765) (lf 7315742765))) (node (node (lf 112710479093893) (lf 783709902542848024) (lf 112710479093893) (lf 112710479093893)) (node (lf 130304812884133) (lf 8265060162915189489688) (lf 130304812884133) (lf 130304812884133)) (node (lf 16309182611) (lf 1130538755930636302) (lf 16309182611) (lf 16309182611)) (node (lf 16577667257) (lf 6789077440436839301140) (lf 16577667257) (lf 16577667257))) (node (node (lf 15944596496389) (lf 105564391079971) (lf 15944596496389) (lf 15944596496389)) (node (lf 3825623063) (lf 918833290633904158) (lf 3825623063) (lf 3825623063)) (node (lf 14564384981) (lf 14496784472) (lf 14564384981) (lf 14564384981)) (node (lf 3195157) (lf 140750642741316) (lf 3195157) (lf 3195157))) (node (node (lf 10330573028832560988180) (lf 1008911876090257472) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 1441187618913452080) (lf 7822284274044454305838) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 1892581) (lf 138005084799024) (lf 1892581) (lf 1892581)) (lf 3260743))))) (node (node (node (node (node (lf 90119) (lf 3440973) (lf 90119) (lf 90119)) (node (lf 119307280507029) (lf 963882476215304259) (lf 119307280507029) (lf 119307280507029)) (node (lf 141300197744825) (lf 8265060175009817395246) (lf 141300197744825) (lf 141300197744825)) (node (lf 1925351) (lf 1130511270958104632) (lf 1925351) (lf 1925351))) (node (node (lf 7305658333200028598407) (lf 3228021) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 125906229436549) (lf 7822284257551779889168) (lf 125906229436549) (lf 125906229436549)) (node (lf 59928551661581) (lf 1130481581190922252) (lf 59928551661581) (lf 59928551661581)) (node (lf 15906726093) (lf 138005219033192) (lf 15906726093) (lf 15906726093))) (node (node (lf 7527046280383705464964) (lf 864774695835664408) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1062952877763674252) (lf 810734804814512156) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 64327135158341) (lf 738675560972320788) (lf 64327135158341) (lf 64327135158341)) (node (lf 140753999134936) (lf 107762072190996) (lf 140753999134936) (lf 140753999134936))) (node (node (lf 10182981044251920580612) (lf 117659019165731) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 3422871575) (lf 7822284265248361283614) (lf 3422871575) (lf 3422871575)) (node (lf 15101272277) (lf 15838961772) (lf 15101272277) (lf 15101272277)) (node (lf 3375389) (lf 140750776959046) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1335435) (lf 3408215) (lf 1335435) (lf 1335435)) (node (lf 221195) (lf 7895891089861657165840) (lf 221195) (lf 221195)) (node (lf 1613893) (lf 8265060184905422045248) (lf 1613893) (lf 1613893)) (node (lf 7315693605) (lf 1130522266879852612) (lf 7315693605) (lf 7315693605))) (node (node (lf 92918464454789) (lf 3441023) (lf 92918464454789) (lf 92918464454789)) (node (lf 8486285992611741450374) (lf 7822122132363240767512) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8707800064226900869260) (lf 891797947766325260) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 17248936145) (lf 6789068426640514777096) (lf 17248936145) (lf 17248936145))) (node (node (lf 96217938927759) (lf 878296495806578716) (lf 96217938927759) (lf 96217938927759)) (node (lf 131403384971407) (lf 7822194192156302082076) (lf 131403384971407) (lf 131403384971407)) (node (lf 134704470204565) (lf 1130534358286712852) (lf 134704470204565) (lf 134704470204565)) (node (lf 210015311806574) (lf 130851950936086) (lf 210015311806574) (lf 210015311806574))) (node (node (lf 117110136283269) (lf 954857684640038947) (lf 117110136283269) (lf 117110136283269)) (node (lf 12416524441) (lf 963865989043896366) (lf 12416524441) (lf 12416524441)) (node (lf 1826971) (lf 972867689868099620) (lf 1826971) (lf 1826971)) (node (lf 3309861) (lf 135255903092846) (lf 3309861) (lf 3309861)))) (node (node (node (lf 9463472261) (lf 3318163) (lf 9463472261) (lf 9463472261)) (node (lf 8117414155484147122316) (lf 7084261372214724771856) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 14430036103) (lf 1130480481410842632) (lf 14430036103) (lf 14430036103)) (node (lf 7986864231) (lf 138001997692998) (lf 7986864231) (lf 7986864231))) (node (node (lf 11476787339) (lf 878296495001272336) (lf 11476787339) (lf 11476787339)) (node (lf 7181033515) (lf 954855490180513816) (lf 7181033515) (lf 7181033515)) (node (lf 1504262754050555918) (lf 1153059502712422412) (lf 1504262754050555918) (lf 1504262754050555918)) (node (lf 16309182643) (lf 114358605185036) (lf 16309182643) (lf 16309182643))) (node (node (lf 44531361882121) (lf 92369580482590) (lf 44531361882121) (lf 44531361882121)) (node (lf 1369129474381414416) (lf 7896071240443822080028) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 12618104419557713788998) (lf 1130522263792844822) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 3219847) (lf 114360350015526) (lf 3219847) (lf 3219847))) (node (node (lf 47830836371463) (lf 1008901984982138926) (lf 47830836371463) (lf 47830836371463)) (node (lf 2056383) (lf 1008923975550238806) (lf 2056383) (lf 2056383)) (node (lf 14967038111) (lf 1130522264866586662) (lf 14967038111) (lf 14967038111)) (node (lf 3211569) (lf 9445669805729839185958) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1543626759) (lf 3228009) (lf 1543626759) (lf 1543626759)) (node (lf 1368227) (lf 7527046280379342618640) (lf 1368227) (lf 1368227)) (node (lf 118761216065672) (lf 882790748243132424) (lf 118761216065672) (lf 118761216065672)) (node (lf 24160051302) (lf 1130538760359821392) (lf 24160051302) (lf 24160051302))) (node (node (lf 112709673787531) (lf 1008885487811190800) (lf 112709673787531) (lf 112709673787531)) (node (lf 26941055082509) (lf 864790094702706712) (lf 26941055082509) (lf 26941055082509)) (node (lf 15101206673) (lf 1130517865209397262) (lf 15101206673) (lf 15101206673)) (node (lf 974963) (lf 118756785979406) (lf 974963) (lf 974963))) (node (node (lf 114358941221000) (lf 963857187447529502) (lf 114358941221000) (lf 114358941221000)) (node (lf 134702591025317) (lf 7527046288075924013086) (lf 134702591025317) (lf 134702591025317)) (node (lf 9076798002144061472918) (lf 16845832248) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3326217) (lf 114361557975096) (lf 3326217) (lf 3326217))) (node (node (lf 13745439023113) (lf 918839888039215168) (lf 13745439023113) (lf 13745439023113)) (node (lf 12953559213) (lf 7822338316140471222316) (lf 12953559213) (lf 12953559213)) (node (lf 1153045214564942040) (lf 138001997414448) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3473729)))) (node (node (node (node (lf 548875) (lf 3408207) (lf 548875) (lf 548875)) (node (lf 119307280490633) (lf 963886874261880899) (lf 119307280490633) (lf 119307280490633)) (node (lf 140750441922748) (lf 918839889180065856) (lf 140750441922748) (lf 140750441922748)) (node (lf 1990891) (lf 1130522266074546232) (lf 1990891) (lf 1990891))) (node (node (lf 9739988966106397196292) (lf 3449251) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 8412526037914533249156) (lf 7896125277042280857616) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 12249124496039062568972) (lf 1130485979237498892) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 15906480301) (lf 1130537662727225452) (lf 15906480301) (lf 15906480301))) (node (node (lf 1171471) (lf 954846689523949592) (lf 1171471) (lf 1171471)) (node (lf 26941189349415) (lf 7895918118056491204636) (lf 26941189349415) (lf 26941189349415)) (node (lf 48933972254741) (lf 1130504671472320532) (lf 48933972254741) (lf 48933972254741)) (node (lf 140753998905528) (lf 134150351650836) (lf 140753998905528) (lf 140753998905528))) (node (node (lf 99516339626131) (lf 123158389915744) (lf 99516339626131) (lf 99516339626131)) (node (lf 1396146674166186006) (lf 7896125284738862252062) (lf 1396146674166186006) (lf 1396146674166186006)) (node (lf 1843417) (lf 16846323828) (lf 1843417) (lf 1843417)) (node (lf 3490077) (lf 140751448047696) (lf 3490077) (lf 3490077)))) (node (node (node (lf 7158066364012550996100) (lf 3539287) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1269899) (lf 6346382602065745772560) (lf 1269899) (lf 1269899)) (node (lf 11953940565910645915652) (lf 7896161338824648720460) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16443613413) (lf 1130533261996294212) (lf 16443613413) (lf 16443613413))) (node (node (lf 11342520453) (lf 107215269134371) (lf 11342520453) (lf 11342520453)) (node (lf 92919941079177) (lf 6346391613663047041048) (lf 92919941079177) (lf 92919941079177)) (node (lf 5436432455) (lf 972862741059141644) (lf 5436432455) (lf 5436432455)) (node (lf 15973843152) (lf 7969669054559328321544) (lf 15973843152) (lf 15973843152))) (node (node (lf 711647915559436422) (lf 98966516031516) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 1071961176664260774) (lf 7084333436405832597532) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 9002984002601856041108) (lf 10066550806) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 25636552814) (lf 7969822184643240591382) (lf 25636552814) (lf 25636552814))) (node (node (lf 7822230218758660702340) (lf 1008900880973979692) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 499739) (lf 116560313516116) (lf 499739) (lf 499739)) (node (lf 2056395) (lf 1098968479434702884) (lf 2056395) (lf 2056395)) (node (lf 3309863) (lf 8781397866791225835556) (lf 3309863) (lf 3309863)))) (node (node (node (lf 10000375941) (lf 3473761) (lf 10000375941) (lf 10000375941)) (node (lf 1288046537603203086) (lf 8264852992934283558928) (lf 1288046537603203086) (lf 1288046537603203086)) (node (lf 13356277897) (lf 1130484879457419272) (lf 13356277897) (lf 13356277897)) (node (lf 6912794663) (lf 1130534361642156102) (lf 6912794663) (lf 6912794663))) (node (node (lf 42332338626571) (lf 864770297789153296) (lf 42332338626571) (lf 42332338626571)) (node (lf 15772000427) (lf 810742501127585816) (lf 15772000427) (lf 15772000427)) (node (lf 5436448785) (lf 10403037198) (lf 5436448785) (lf 5436448785)) (node (lf 7852564565) (lf 140746884644876) (lf 7852564565) (lf 7852564565))) (node (node (lf 10035389073414974177288) (lf 878296495940796446) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 12148170899) (lf 7896161312436369653788) (lf 12148170899) (lf 12148170899)) (node (lf 135804250415303) (lf 1071941933532561430) (lf 135804250415303) (lf 135804250415303)) (node (lf 3318163) (lf 140748629475366) (lf 3318163) (lf 3318163))) (node (node (lf 87421443301511) (lf 105565197197376) (lf 87421443301511) (lf 87421443301511)) (node (lf 1400987) (lf 7822203208151649861676) (lf 1400987) (lf 1400987)) (node (lf 193520556769360) (lf 1130533259983028262) (lf 193520556769360) (lf 193520556769360)) (node (lf 3359031) (lf 1071957873766760504) (lf 3359031) (lf 3359031)))) (node (node (node (lf 4764917767) (lf 3457387) (lf 4764917767) (lf 4764917767)) (node (lf 1315106069726666786) (lf 810743600102359056) (lf 1315106069726666786) (lf 1315106069726666786)) (node (lf 876619) (lf 1130522262853320712) (lf 876619) (lf 876619)) (node (lf 13355938164705535279146) (lf 1071975468972752984) (lf 13355938164705535279146) (lf 13355938164705535279146))) (node (node (lf 86321394720901) (lf 711652306357305368) (lf 86321394720901) (lf 86321394720901)) (node (lf 90671650296583557193433100) (lf 1008905282778824728) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 5839151123) (lf 137998239596558) (lf 5839151123) (lf 5839151123)) (node (lf 16577781975) (lf 7674593210272011567118) (lf 16577781975) (lf 16577781975))) (node (node (lf 10134659219) (lf 1008913529518686238) (lf 10134659219) (lf 10134659219)) (node (lf 6936804533563976614036) (lf 810743601041883166) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 48934106603545) (lf 13288128539) (lf 48934106603545) (lf 48934106603545)) (node (lf 3195149) (lf 108864805060676) (lf 3195149) (lf 3195149))) (node (node (lf 48929945346057) (lf 954868679756505152) (lf 48929945346057) (lf 48929945346057)) (node (lf 12684992669) (lf 8265105209906579554348) (lf 12684992669) (lf 12684992669)) (node (lf 843877) (lf 138003205521456) (lf 843877) (lf 843877)) (lf 3178821)))) (node (node (node (node (lf 1204357) (lf 3293521) (lf 1204357) (lf 1204357)) (node (lf 972878684850667668) (lf 1008923977362178134) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 565315) (lf 954875283268862028) (lf 565315) (lf 565315)) (node (lf 8929278100447367282850) (lf 1130534360702631992) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 1188963496839159812) (lf 3391869) (lf 1188963496839159812) (lf 1188963496839159812)) (node (lf 6912598055) (lf 8265105194513416765456) (lf 6912598055) (lf 6912598055)) (node (lf 130306155323589) (lf 747682759690207244) (lf 130306155323589) (lf 130306155323589)) (node (lf 7449960495) (lf 1130538762373087342) (lf 7449960495) (lf 7449960495))) (node (node (lf 2080497675) (lf 1008913529116033048) (lf 2080497675) (lf 2080497675)) (node (lf 61026184060943) (lf 864783497901375516) (lf 61026184060943) (lf 61026184060943)) (node (lf 12544182333624451366932) (lf 1130512368053829652) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 8658002029) (lf 7969822183543728963604) (lf 8658002029) (lf 8658002029))) (node (node (lf 99516339658901) (lf 98967590559788) (lf 99516339658901) (lf 99516339658901)) (node (lf 4362543129) (lf 783720904437121068) (lf 4362543129) (lf 4362543129)) (node (lf 1827037) (lf 17180917787) (lf 1827037) (lf 1827037)) (node (lf 3440927) (lf 134154915053656) (lf 3440927) (lf 3440927)))) (node (node (node (lf 2483101701) (lf 3293529) (lf 2483101701) (lf 2483101701)) (node (lf 1279055281468424212) (lf 7526974222785304559632) (lf 1279055281468424212) (lf 1279055281468424212)) (node (lf 15369674949) (lf 137998775836694) (lf 15369674949) (lf 15369674949)) (node (lf 16443547813) (lf 1107993268392067099) (lf 16443547813) (lf 16443547813))) (node (node (lf 11342651529) (lf 702640711203520528) (lf 11342651529) (lf 11342651529)) (node (lf 101166412513444) (lf 7526983234382605828120) (lf 101166412513444) (lf 101166412513444)) (node (lf 5436399631) (lf 1062934733606715404) (lf 5436399631) (lf 5436399631)) (node (lf 7852679251) (lf 118756383326216) (lf 7852679251) (lf 7852679251))) (node (node (lf 783713206178758790) (lf 918820090991370268) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 8781505959233624260750) (lf 8264925057125391384604) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 48934106587207) (lf 85222217875478) (lf 48934106587207) (lf 48934106587207)) (node (lf 8657838145) (lf 108862657576996) (lf 8657838145) (lf 8657838145))) (node (node (lf 1677910035) (lf 864786790262095907) (lf 1677910035) (lf 1677910035)) (node (lf 1564861) (lf 954868685393788992) (lf 1564861) (lf 1564861)) (node (lf 15101305037) (lf 1130504672680280102) (lf 15101305037) (lf 15101305037)) (node (lf 3391789) (lf 1098968476816900132) (lf 3391789) (lf 3391789)))) (node (node (node (lf 13221666949) (lf 3162467) (lf 13221666949) (lf 13221666949)) (node (lf 999903581552459926) (lf 864783497096069136) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 14564335813) (lf 16845438984) (lf 14564335813) (lf 14564335813)) (node (lf 16577781959) (lf 1130538759688732742) (lf 16577781959) (lf 16577781959))) (node (node (lf 42333143965709) (lf 918841536031588368) (lf 42333143965709) (lf 42333143965709)) (node (lf 1417261) (lf 7895981166252251250712) (lf 1417261) (lf 1417261)) (node (lf 15101206733) (lf 1130494775464869902) (lf 15101206733) (lf 15101206733)) (node (lf 134706483601589) (lf 8707800028486463782924) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 79724190736521) (lf 864777994168983582) (lf 79724190736521) (lf 79724190736521)) (node (lf 101716973740197) (lf 98967322083358) (lf 101716973740197) (lf 101716973740197)) (node (lf 118211661586583) (lf 1130538756467507222) (lf 118211661586583) (lf 118211661586583)) (node (lf 3449251) (lf 13959299120) (lf 3449251) (lf 3449251))) (node (node (lf 118208171532423) (lf 112162266251331) (lf 118208171532423) (lf 118208171532423)) (node (lf 1548349) (lf 918833291573428268) (lf 1548349) (lf 1548349)) (node (lf 123710025179345) (lf 1130537658029604902) (lf 123710025179345) (lf 123710025179345)) (node (lf 3391803) (lf 8781623064364780814404) (lf 3391803) (lf 3391803)))) (node (node (node (lf 11208302727) (lf 3244397) (lf 11208302727) (lf 11208302727)) (node (lf 99517413531813) (lf 7895990169053459496976) (lf 99517413531813) (lf 99517413531813)) (node (lf 1053954476615417994) (lf 1071941932593037320) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 9224444023324234301610) (lf 1130538760896692312) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 112710479126669) (lf 878296495538143256) (lf 112710479126669) (lf 112710479126669)) (node (lf 95119232770189) (lf 8265006119719660945432) (lf 95119232770189) (lf 95119232770189)) (node (lf 14295916691) (lf 1130534357884059662) (lf 14295916691) (lf 14295916691)) (node (lf 16577896633) (lf 891790798524825614) (lf 16577896633) (lf 16577896633))) (node (node (lf 7748434236364146507923) (lf 107214062026798) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9002857884217955877012) (lf 7895990176750040891422) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1549287205854937112) (lf 13959913552) (lf 1549287205854937112) (lf 1549287205854937112)) (node (lf 3375377) (lf 130855037943876) (lf 3375377) (lf 3375377))) (node (node (lf 48932092846101) (lf 963877535526600768) (lf 48932092846101) (lf 48932092846101)) (node (lf 105565935485086) (lf 963869287981432878) (lf 105565935485086) (lf 105565935485086)) (node (lf 942147) (lf 138004547862576) (lf 942147) (lf 942147)) (lf 3342661)))) (node (node (node (node (lf 1204359) (lf 3391829) (lf 1204359) (lf 1204359)) (node (lf 1269787) (lf 6420151563962208682000) (lf 1269787) (lf 1269787)) (node (lf 1614019) (lf 1008922876843917396) (lf 1614019) (lf 1614019)) (node (lf 7047258181) (lf 891820488761327684) (lf 7047258181) (lf 7047258181))) (node (node (lf 92919001325703) (lf 3539325) (lf 92919001325703) (lf 92919001325703)) (node (lf 127004935774343) (lf 6420169582758764707864) (lf 127004935774343) (lf 127004935774343)) (node (lf 130305886822541) (lf 828747552983023628) (lf 130305886822541) (lf 130305886822541)) (node (lf 16040911023) (lf 76974940848136) (lf 16040911023) (lf 16040911023))) (node (node (lf 87420906365067) (lf 92369916755996) (lf 87420906365067) (lf 87420906365067)) (node (lf 11142328842871013457958) (lf 6420241642551826022428) (lf 11142328842871013457958) (lf 11142328842871013457958)) (node (lf 134704738771141) (lf 85222084116500) (lf 134704738771141) (lf 134704738771141)) (node (lf 208915800162364) (lf 101165136543766) (lf 208915800162364) (lf 208915800162364))) (node (node (lf 117110136316053) (lf 864785690951942188) (lf 117110136316053) (lf 117110136316053)) (node (lf 12416622761) (lf 1008900885806055468) (lf 12416622761) (lf 12416622761)) (node (lf 1810587) (lf 90170355744804) (lf 1810587) (lf 1810587)) (node (lf 3178789) (lf 16509747304) (lf 3178789) (lf 3178789)))) (node (node (node (lf 4630618117) (lf 3440987) (lf 4630618117) (lf 4630618117)) (node (lf 846763051944411276) (lf 756691608480759824) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 8412670172895966150788) (lf 138001863180315) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7449944167) (lf 1130517868967493702) (lf 7449944167) (lf 7449944167))) (node (node (lf 2885804043) (lf 92368640958480) (lf 2885804043) (lf 2885804043)) (node (lf 101166412497032) (lf 783718704340123672) (lf 101166412497032) (lf 101166412497032)) (node (lf 7449665551) (lf 1098963530625744908) (lf 7449665551) (lf 7449665551)) (node (lf 16443662547) (lf 7969822176946659196936) (lf 16443662547) (lf 16443662547))) (node (node (lf 26939175854089) (lf 1008895937198424092) (lf 26939175854089) (lf 26939175854089)) (node (lf 35737416605713) (lf 963869286773473308) (lf 35737416605713) (lf 35737416605713)) (node (lf 65426781003847) (lf 891797948437413910) (lf 65426781003847) (lf 65426781003847)) (node (lf 17248821441) (lf 129753378816036) (lf 17248821441) (lf 17248821441))) (node (node (lf 5838675991) (lf 918829986595848227) (lf 5838675991) (lf 5838675991)) (node (lf 2056381) (lf 963882481718313036) (lf 2056381) (lf 2056381)) (node (lf 14832738461) (lf 1130512369261789222) (lf 14832738461) (lf 14832738461)) (node (lf 3408175) (lf 891802893152731172) (lf 3408175) (lf 3408175)))) (node (node (node (lf 1006706695) (lf 3309923) (lf 1006706695) (lf 1006706695)) (node (lf 319523) (lf 1008898685172187152) (lf 319523) (lf 319523)) (node (lf 118761216065732) (lf 85221278351368) (lf 118761216065732) (lf 118761216065732)) (node (lf 197919140266084) (lf 138002668781648) (lf 197919140266084) (lf 197919140266084))) (node (node (lf 80999653353768227677749252) (lf 963849490866397200) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 24741897609229) (lf 7527055291976643887128) (lf 24741897609229) (lf 24741897609229)) (node (lf 14027432081) (lf 1130511268139532302) (lf 14027432081) (lf 14027432081)) (node (lf 134705544077493) (lf 91268994875406) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 79724123619464) (lf 918821190502998046) (lf 79724123619464) (lf 79724123619464)) (node (lf 134702322573461) (lf 1008898686111711262) (lf 134702322573461) (lf 134702322573461)) (node (lf 9076798002144061571270) (lf 393243) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3178761) (lf 15972810800) (lf 3178761) (lf 3178761))) (node (node (lf 963853893275631750) (lf 123157382692899) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 4094009373) (lf 7527136367765052981292) (lf 4094009373) (lf 4094009373)) (node (lf 141302345474265) (lf 138001057775664) (lf 141302345474265) (lf 141302345474265)) (node (lf 3350935) (lf 972891875701358672) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13355835527) (lf 3285391) (lf 13355835527) (lf 13355835527)) (node (lf 125906229469349) (lf 954862086713409552) (lf 125906229469349) (lf 125906229469349)) (node (lf 59928551710733) (lf 1107970729612066824) (lf 59928551710733) (lf 59928551710733)) (node (lf 7315693645) (lf 130852286480488) (lf 7315693645) (lf 7315693645))) (node (node (lf 112711552835717) (lf 98966986489880) (lf 112711552835717) (lf 112711552835717)) (node (lf 130303739076749) (lf 7896161310237346398232) (lf 130303739076749) (lf 130303739076749)) (node (lf 1744981) (lf 1153059502846640142) (lf 1744981) (lf 1744981)) (node (lf 17248985305) (lf 7969669061156398088212) (lf 17248985305) (lf 17248985305))) (node (node (lf 46731190542357) (lf 105564391891008) (lf 46731190542357) (lf 46731190542357)) (node (lf 7986421811) (lf 954862087652933662) (lf 7986421811) (lf 7986421811)) (node (lf 119311441764505) (lf 16846094424) (lf 119311441764505) (lf 119311441764505)) (node (lf 3277077) (lf 114362497499206) (lf 3277077) (lf 3277077))) (node (node (lf 10330573028832560988168) (lf 1008913531800387648) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 11806492703664571351088) (lf 7896071250339426730030) (lf 11806492703664571351088) (lf 11806492703664571351088)) (node (lf 1925349) (lf 135250333057072) (lf 1925349) (lf 1925349)) (lf 3293511))))))
set_option maxRecDepth 524288 in
private def p39026 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x10ba436c7df10da19822a2c64d0a8a110a898d11900ca44be43580930ecb211c3b2512d808e055c880512b802e004c0ec512984be0a6486f809286f309f40d3837586f20ee41ba424b84461cac801824aa0c30214830512783a2171c2b15125833216f429641e187ba0f845ea41dd83c2007c0ee4f6984ca01441444f25a24a3c2c7b481e91e4944968928f0503e23bea892c1f703d63c7a891c16f03514486270858f2225447e01280eb2039447606c90b10d060bcc88dc89b0f7322043dc51198c86199288bc63905214456061810285570fd415551138e7617aa888c8051132203a809d0130641443e3ef886c84e3097401e82ed04e144360b781ae8efb199412e82ed007a1df2885c3a322131cf420851078bfa17fc35086aea20b030c0985103818604b2880c0c3020d43fe0b780c3005d43d60c890f4a1fb099c32c82aaa1f70fc483d50f98c621aba2f6c3a3082117ae2f685970bd51f761da87ed0fb943de27d85c70abd1f4644787d0a1eb16f47f650f386060c2c1668104848b08a412250f187461022877c0c3020943b61178229020943ae27a86c8a1d31fec442c8931109439e061812ea1cb09a4166802ea1c70fc42044889883201c4221487f90fe2222870c2670caa185a86fd0190ebd437604887a18f42436e4498760a1b3219c3e4c88d0f91435e33190d58532434e80c8862902f211c40b50d191221f12867c7f911221d7a866c01f004a04ba44bc2cb0659208644788208d87185c38986c30b6509d612e905504e91d5644b87552197212c2e850c987b61002216c4170859431e44887f8a18b097413846bf8e261afa861c4170c3e10b235fc6bf0b65430630f8664a17f0b2c063812ca17b05bc0d550bb88d6122a086c1d10b8e096a084c109002a0432855d0ab0ba142e62dd8431094942de11181b9049542d6111811b049942ce26c86b2a1630f843418720a15f0f74856c5d32157100c83cc85110a61fa212bc22b04ad09663ab8796846f167c2cb8258836708842e88511046d06b60d680170365104e132804b0c6e0d9c159828e8823104c1db84108e8f1d843a2c0110e8e1d12834c67308ed10ae041842aa0a3174c3c2c72d0a4b22844244449911e1e12215c4210aba195c224400980ca05140048f5481171884138400b8d362afa004c14500c23c74004814500c6017c02e8ee11e8a3d7c1959070801305140a38f5708420514045806300ca01747a282670cb611442248f5b1eb214d4225863f1ea6002c834842b00123ccc243850d1e063d747b080550c660db4147905120f1147628e85250b6542a631f866688570034000842aa14f16ec25450a58dba1c32851c3dd080520d644888628e971d2c41a8576a14305bc0ef50518cb610840a2805f00ba3b8419584491ebe3d6c228855d1ec64144243800b1eba3ccc15686a90e1d427e20f826500b200ba84ec4ff0aed426e84b866491170b2c180474f8e9e222a84cccf719ea16ca84bd09510c9061642387f48013143c00480010309425644987a0a12705c41ea483182de1ea602a836d035d002e31f861f00160004834866501b21df643682710ea71d4c3d440cb845e032a215c61f0cca413421741858aee10ac418889301ae1df40c2509190fe20d2847d04b19b1420613c802e8ebb1e742e9875d10a91e4e8408792a11b1a4c199508b8986405e3ac87989023405c40850518c824142844c6590551421e13382aaa10b05bc0ec508387de090a406c80d2103228c424507f83460644017507d831a0674017507b85960cca83ccf5520e23d12121c5bd048541de2dd852aa0eb108422450738842196c224505984524162838c2670cb60aaa837c3e9081d41b62798530a0d71fcc3b8c88d0ee141a631f9050a0cf164c7f350578452415a832c8a310191dfe43f877e90ef223443b506391261fc2830c65b0551417e00680010c4a1a142168877111a1fca412c8a3104941763c4884a8eb31d6440847b791321eda82dd009109520b6429882c8eaf1d5c41450598b7e415e1f48244a0ab1fd442387a6a0a70f9c81c442b801a000421585770fe2224c4184ff38b7e3fca828c00d0002187c216904f8cca41363f8889310c9412e115822f025d3fe62fd8ff910e54126165832ea08f1d6c44e5045819a19e481c504391422252820c3e7081140fe1cc8ffe866f0f2419b503d81fa091281dc26904d60f5281cc2cb060d40de8118400a06b1f8c3c4c8990f1140ce13b903187d60c02817c12b04b140b621184250b6540ae275854aa05305e4365852ca04f0b2c1f583d4a04b088411b5023a0121f8a810c3ed203f065c7f6501d848a09041f681aea037067c10e501991221eaa09ac1111dc104ce099801d0269215e45683ff0fd71d743f547438e86215c2fd5013a0261cb280bc88111514056190901391521f0644087c08f7b228c3de501182de00ba807c0ff060d40361158258a01713cc29650099132225a803c7e1200b228c3c9500391561e6e429879a9143228c4505001819a0c1a7ffc3e508113ff61f583029ff717ec4318ff99122215a7fbc4031feb228445187e09fe708a408083ef04893fc61ed82210672100c06a87e904721d6e3ad878e9fdf088406a823902a21e2444c8778848708a40cc82429fdb08a41214feb84420f6c11b4fe98446092a7f3c0b704393f9633b83cf0b65) (ReplayFast.packedGroup 6 0x4726310909aa38f4254139477f8efe1e928e2c523035d470e0cb91c187da16fc7f651bf808a1884331886520c6425421690c508f20b5c89651bd8c4219928ddc04504e53cb63228f2c895b018c8bf44a7894e166c25651afa0e644ee01281dea0e7193c038901922b60a62835c68f0d5d3f061958fbf8caa421a451c32b11453ee64329063099e430a7dac61f1f713b76037913a8aeb15d476e4fb38ba23ebe3eb884a85a70b4c30b4575a35e15d27d6c59301713cde293843e8aeb3cdc2ba807720e53cf61f9840e8aeb3b748d785749e2b189405d803f05d60384835842c8aeb3ce42ba8fad00f23eba2e5c529035d15d62ba8fb508aa3eca2bac5cb1e723ecc03c844f0ad63cf42ba8f148b973ce47d980790b953ed67da86691f813ece7d986691f7d435e24090c29f871e247f54fbb877609127dcd04f20c13ede1f8840c9f63194c83a45cb897241d432b86531f860e0c7de45758c8a19a47da8fb121820e344348fb921221bdc7db850d0df63eec2e58579037e15d2796d0d721753c563348fb51e2a3ec2334c66921753c5632290c1231e218c80c90bb1e5a455c78a51b9a0c646de43286669f5f12e483a86531f5d46d64319118a36721ac3334669a03219a28d8c19302ed418601f9060a35f12dc79c46298c5210ba8d6d04d085146ae0df8442a353187c43851a787d23fb28d2c3f304a544f689e86669e373c6c79b51a3869e05da8bec5bb226b14ac79dc5a90949205640a87f28cd3218c333c6690bde199a78dcf3b0a763c6a894c475019536966d18da50b65447682690c0a1af434c86050d5a182187c021886520c610ba85dc06922f942be3228298a0c3120c861503d8e221af4387502f8c3a19a280ec0e3005d3fbe2e2900c9fcb16e412048a38caa0a9a44cc61f223100463bf80109127018c89448918e7242ba446c229203922061ef8fee90e3191486b486f8c8a4352430c6450ccd217e1f0911c90bb1c547f2485b81024282429c05f22f921460319060908f107c89a454588321512045c25d0115211626690ba849b088c12648438b7e40f2137c25d04dd09ce12e82728473088411c4233844208ca11ac221046910a620b8428849f088c12744438832110a14cc25f05311fb61fa902e8fa71fb43e9479d8fda1e723c8c7ed0f211f6642987d89017214c42847df90a6202a3b4c7df0ed11d463ef87508f9b1f7c3e647678fbe1d9a3dac8470f691d36423874c906f211c41b47ff908e1ffa3b9c8470ee5210644088408e9322043a44809910220223bdc8810ef51f5e44c87d68ed722643b54805913220123edc8a30fb5030645180c08f9f228c3e742c9911a0b2240ac88d10291dbe449876e8e8322443a0466f90e219ba420c86f0cdd17ee43085fa907f217c2fd483d90ba17ea41dc85b0bf516564228594903720fc2ca4819908216523edc83b0b291f6642185948faf20f42ca44f1903613c23dac81909e10ed63ed83b48f671f641da476b8fae0ed2164c7b305911da63da82c881831da406047498ed60302008c74900211d063a080108e9b1d3400847518ea200428b1c22922c50aae13382aaa22f099488b50eb8e2643aa138c62704e10436115810ca0d3108c834504187e241020bbc22d02ed1b2638986c885ab09a416a42a784ce0a9a23bc42308ed08fe114823e848308a412042478452091a148c26505210a3e132828e85170994145428d84ca0a32151c267054510fe20f843e8cef1c5433b435584d60d52144c26505110956115825484b708ac12d42538456094a8d0c3e30e3d467e0409088a0e30214838519d839600ba185c6bd0de10c1618283bb0615466e03c9074a33316541da9199108520d602191328ff3190c3fc883522311e3e3c783b52333214c3ed519780ee0aa613386550551465642585ce8ff310643fc84430a6a077a86ac25f21520c5486a50d784be0c5486b5193804a04c28c8c61d0cbd463e02190c1209a44ca414c5951052152a8c6c01502610a9613386590549447e2df911ea113099c844518b9096207e44c881ea267105c30f9132a31340d41fe513b883244ea8c3c08320e546160429072885f105c2175183827602428c0c08121f945fe01a81f5012544ee29d8442911f097c89d48299052223c41f517d8c8a41828bdc0c50b6545e603f9074a2ef187c8bac63f0cc545ce0a28090a2e3187488c516fa09a4462436c86d0ecd443e88787668ab3437c04645558ab215528b6c5bb0a5921d64498874a2d718a428986d08eeb22443ba516985d618942439160a2cf1eac1a1514d804a04da3eac8a30faa0ed2830c25f229914ce13390608a5f14bc2cc8532a2cb0f9c18051638b7a0902868c3c906591eae86887aa86c70d8c1ac83d4a2c319ac342515f86d206b28aec0c3027204c28adc30d026115562aa85b28fe3224c3f8856690b301948a447f5912621642fd474f84ce0aa204bc74f0fe9025604a8001012d456620b8039085d455e10290a0a2ab03340b351538f121e528a8c2d307a9436e86d87f0a29f00e42b3514d86260a628a5c30d026d452620c864d0a72110a8a3c86b0cbd451643186628f6321b43d851438b46128a8a0c61b0cc944fe32886f10c1f183c350513da18e218a89dc3150531159e20b86290a1a10ba2b2c5650b42159a89cc57f226f13cc2b151358d7a18d430b51338a1e)) (q (ReplayFast.packedGroup 6 0xe403286430cc6219443590630eca10bc04984ff03ca07cc0d58c88a6c732ec357936326df32ec65b861b077a0f3c1838c9b045a0f141178c97065e0c544c882e9192a09940178421194e4db60388870932308b41178995132200ba9b1c22d045e099c9b1802ea6d70ba464a5369845e08b484f8ca30c7e099c145802f0842180c653828d097e0abc3318c85188a21ac01c80650eca02449b3c13920950a2e117822d213e328c018804b00aa311464490d50cc6144c4358cbf0eca18dc9b281f3193e0ab41455365845e08ac04a8749027204bc64253638842329c25f8c8526c31394825474b8a721d2c8a4428b86ce0a2a9afc29b053a41d29aec0dd04714d6e0cf839d04314d6615c8265005e0a0430b5357874e086402a82be8d171a1c3458616a6ab1ce49a9d0370e414d4637784450d3e4d3e14e865ca69b1c5433985b2a69709a4133832c819316f406480c30b660efc12251dd834e477221ac4d9086a11a29a4c1d503ae00ba9a3c2210fad0cd61b68334a68b0b441995343883e108c251533d8586045499e53418b8e074412a482b89861d64415533f8b8e074412b533d86761a6c809533ba65e41742e8533989a24cde997905d0ba54cd6222845ea66703f412353318b52168c2b143ad849a0bd63c985d085e30bd41d682f0a65f0f7c06a8238a65b03340878162a65713ac2b78518a4df49bc97553298b0a0872993c19706e94c861ec833926414c960588166866b18dc1484331866a0f0c19853238332458a97ec3ed25f94a5694a90b0a6430b0c179531f89d61f6a98ec1990a554c6e0e9821aa6331fac2ca53178b72408298ac8a70e554c4e34d83209feb3fd4395531181ee0902987c73b0bcd4c3639a92c8a02b1a6c80a872ea61718dc1465309819a08fa42fc2c30676217a983c189260b13ec0bb52f58dd64bd2981c3e526030e6420652ff80fa0a8a97ec197047d4bee319828ca54b05e495252f987e240fa97bc08121094bd60e4872f2006093a846c10f21194bce1cd840ca5e318cc14552ef81ee4162976c4cb25c14bae3418722a5d318dc38652e781624b961d382bea5c705e428b52e188d6123296fc6930e594b763a6883ea5b71a343448616a5b31b2c8d052d78e7a4a0296ac8ab101613342e6454b905a152a969c277069e0dba959c3ef01ea08fc0c48195013202c487292b2a59f03c496744e78b22139a968c27706dd4b3e072802ea59b168c25452cba0461c7a964c3ff258f408c39052c58a5a16a425452c3a4e21222273c73b09cd4b0607c8166a57f11ac24452bd833e14b295ac3ef25694aee450872ca57313dc0bb52b7824a0cb295ac5b924d94ace07a823f060e0c040ca8633051d4ac61f192af8cf21c82956c19706e54aae13b8370a5530f9c93d52a789e61582952c6cb06e54a8e07a823ea5431cf494d44e789ce17aa94fc07d005d4a7604f82bea5370e94208529980e604da94bc73d081d4a5644e880b0b994a4e34780f9060d4a4608d824ea02f405c262528f8f820c7a7f7c3f51fdd4a36395900304994a2e2359286a5131a6c39652878e5a2044262528587920c0a941c1a51fd94a061cd8410a4ff1f7c455527d8fb222aa93dc3f1081d49e6375872aa4eb49d42454fef824e3fba93bc127066549d6404878c905b20b445552738dc61caa938c7df113949be44d8809091949b607a82448513015414450cf80c6193c04990cf088547ce31691f4a38b287c08d8a188f67012c146474980be04fc046474583e647cc3d0809485cb05bc103804f23890b6612e84190ec21d7c84a90c7218a110c17282d9070e07143d9874508e21d22808c07b202149ae0a58094a4d305bc84f52678c9e0a62932d1f5028a4372931c291020206b2930c07d1f81453603d914d03c5497e01b814521ba48ca92ec0930012025292dc64523794966048876510d6446292bc03522fe436c89946298a2618a292ac0392261494e031825f00721d1423884c50eb22062451c07d114549463228664a49f1914860524d87d21022925c621006e49268e38760a48f00d48f0524580a20a32921c55120e946ee31691baa483171c806523f82ca042291ec6c106a948ee040874ea473015431b836d051d48de2ad9074a46b00cc91652338c4247d2918c63900b210fa834c0c520d148be8d98094a45b46cc048522b8fc61002914c643006e489e3109216a44b00e404951b38eca46ca911c6210c7e426c8fa52218c4245d290fc86d230700cc02f9182a43b05bc1b281aea4370ab42995219806618fc0a3921790da02423bfc77f04e548563b2886b2151484e0fc8094a423187c217842d09d6483e2468809103148361738342911f192c447520b86ca0a3a904c64b10a1481e316842ca3ff192c019813b23fd19de2398676a40b01ec839477f8efe061a901c50f23b148063258063028247fe18d91fd8122437c14c51fb8cb60a9a8fcd04f085947de0398157018641ca8fac03d05ce43128f9c04304e547c6410881aa3df18dc14751eda12e199a8f5d1c710c943661a190d90ccd47a62cb8562a3cf0fac81c51e581f2129a8f1c1cd02ed4786287842ea3bf0114310904f085d477636e852ea3b719148df51d98c5a431482a842ea3af426c04551d58c720a3a8e9c339143947461e18306a39f18e414651cd9dba14ec3a5c74b0ff9472e03a82090171) (q (ReplayFast.packedGroup 6 0xc43b18df51272189c86287a30f920d0c1e783c526ce0cca3b1c3cf078a0a2c19783330c1a0ef4183822f04561d8c4a5c139025d1d8e02a830d0062252c3b18990932b44ac69d4763845e08b484f80910ec61f241a182eb194618949b48cb293230c3465d82eb21b239fa4a5c22f045a427c4a580950ec21d8c83187c900ca0d0c1758ca31912329c3129247085a32bc228938892970184117822d213e08ac0f2894b03b219ac6468d3b05d6121c82f494b80ca349472681f32436385249cc0311bea32546d6814506861f1c3e588750eca45a46d080571a0e4974495c22d045607940f3864983b234ca145c28b0c923562493d10f01211926324828b1b1637d413887a30f920a9c117822b026e333a324c60d0516362c6fa86488f57018c4474649992a189c01890c5212a21948ba8cb2854f0c5c09e83428517362c2cf85b1045e08b484f84ab0c1a015402583bd079e0c1c3d589271946311464486250c92325c153863d051632ca493c2eb124e121c34d8bcc924f0bac6338145124e36e4153865b1c3e38a4032861b243229442728e22924f0c545cb47ab80aa012c117822d213e00c449382eb1256319c6888145127236e418a864b00c60d0c3d58298927308bc116909f055a381471481f30c7e4504887925c9257121c312916910f60614216492780aa012c117822d213e328c6228c890c4a192464b8cb30c7e0a2a324c22f04560c54325806305321eb48319247195e04dc64284bf0972329c2288caa8c1b0ef41e783070b6208b42cf822f0c1a249c132826d213e204c49c802f0956252c32482eb26e24dbc65946498842167c2d884ab079e08a41e28cb71d1638b47248649065e373418a89c101ba24aa324c649007e0abc6398e7b028a01949bd494b9b0e0ef41e783070b3e16c4117822d124e427c2558265005e24e4136860d078a4dc41979372924f18341de83cf060e08b41e2822f129626546fa89a313220cbc133802f124e33c49b18cb299e3107c2438d6a924f37d41148927196e36ac06b80db26ed26466fa822d045e08ac4c8936b26e63a2c6d58315062e00f46e68cf104ce04b4017813926ed4dce4c8822f045604dc116822f18be099c017841f270d4dae4c8822f045632ec18b8137190937d66fa936b196d26564a5860d077a0f3c18385b1045a0f142cf822f0956107c0178267065e269462f89911bea265465b4df585ce0bac6d54c5f98be0c5c1898dd098bf16c42d3859f0b5a335418a9098934b08bc1158136929718341de83cf060e16c411683c50b3e08bc1158df5193637e46cf89a505da12ac20f802f04ce0cbc6d98991063604dc66c460d877a0f3c18385b1045a167c117822b0c1a37d464d89391b3e0bb44d284ab083e00bc133894b1b6625c49c082711bca1e7c327807120320a641868137023633624d2cd9f05da08b411789a3090a121c6f48de1083e00bc13393849273326c6fa83bd079e0c1c2d8822d0452167c1178265213e204c01784ab1bc210842438625007e37944d2893901aa235c21680b50fee317c3b39374932b325c6428c9506260ba44c84813845a08bc409460d932a0ef41e7830726e608b4117860d05d20bac64a8265213e00bc2108603194e0a349c18cab096e3214825938b816a118a9c1c2eb0842329c117822d05d2325484f8ca30b3e16c42558c97079e0f149c1832d190a0c4c34189c0a70701c4327937f188a00e49acc22f045604dc825830d027247f24a7d0df0121204e14682650c0600ba306c3bd079e0c1c9b989950c1a167c2d884ab26b2268c9c484cb021e1a4c116822f045624949c18265005e253c23584c510261e741265383845a08bc9c1802f057225ca4d1c22d045e268c4d2802ea7134e24242848119454e2665584871c4524969bf8924a6b30f3c11683c5045e08ac1968991270e00bc4a5935913454e1e11589a5129e4d6608d8cdd090e3212492c22d045208bc492802f134a249c4b980b526b2231a492c229124a268c9c389708c1b0ef41e7830726e616c411682290b3e08bc20f909f005e24949c284a9134625c43069387816a230c9acc4cf01ae32aa306c9710c26183430a822d045e4d629c2c45927070ae44b8537f82b6412a4cac3bd079e0c1c9b9822d045e32dc4ca802f04ca36ac173897126fe38b41328cb7077a0f3c18385b10b3e4e0c4d184a908b20ae29c1c229124a184c3068615045a08bc06b88c3016a4d629c0c44f05714dfe1de83cf060e09946d58cb705ce25c411489250b62167c21384ab1346035c4619379816a0ae24cac3bd079e0c1c9b98cb70d2639ec6e684211c9201c4327841f1c5a00fc1e7821f04520f1430f9379030a1ffc217842d20c2110c23e84eb0fae203c262810f06260cb449580dd13294de63279146a6e716c4116859f045e099c017841f0842180c2559373196e38b4724803f26f236ac14682af18e639ec0a2937d80ca190c9bdc61f242d4de620f8e2d007e08a417389a5124e035c9bbce7b118e1084724808b12e61e9c05a876518e64dd60328090a6e7167c2d8841f095610849b882e90c4e26949ba8ca3194e01149b98cb2a6eb107c01e84871c520ba4210841f1c3e189c9b9c64323ad4dc63018421083e08a49b882eb134a249c243848501ae388c27288c6a6e308b41148ca3194e3254312828d055a0abc64f8c451966) (ReplayFast.packedGroup 6 0x994025802f213e35ac0a4848311ae34ee05a898298ff10846b84973845a08bc4b88973005d31de65384b5197531ae7188cdd114636e2633c4b51c61318e04890df111d31669068da08ab3018c2ac888e80b7016c6c14927806e00cc64a433580aa0cd2470c53518911e8e470856d11b5192602f845119d1153e80c885280b7358462a805b04ba08bc1158649124e3164019854f0f46318c3218065189a3ce425a84b71b5a334c9ac813706563672631c5b10b4e167c2d68da524be488c031805f1c9a36f47e08ce098b7387c6268da08f4708b4117909f08c5153e62a825d1ac2016c3248c59045a08bc2a787a31b4e427c23447a3a4be488c031805f1cde371449c8ce88a9f09746b0805b18aa192462c89270f463564324825d1ac2315402d8c5918b6249c3d18421045a08bc132909f005e01542a78e311a2242a4019886510d6418c3b2925d011a07946e68c628a9f1084019854f10ca21ac831876518ce418492e808d03ca37346a1454fa2ee430431e86410a9e3a5262dc9272366316a633c22d045e099484f802f00aa34648308d1098c708b41178d331a86427c8308d3a98b700cc92e91830122079403180611b9a34d449c8ccc8f4700cc173923324be1e8c3d3805f00c21f243b2834324ba0c340f28dcd134a333262cc927195e316462d8c95006e46cc9b2809103ca01846314c5b98b21084116822f04ca18cc84f802f194600c402a8c8918b64d9404681e518c737346464c5b8ec21d94831886b0c5245dc8608cbf1976190432286711986325c35e90e098b308b41178ca718b2190c032909f194600e49bd492782960514655464998aa35843248927028a324a493c25d0d4a35842d885a70b3e16b44938c5918b636949118e4c98b700cc0328c4d012248546d64c59992a329c626c0652451249e12e86a5045a08bc84f8c4d194632ec653803922ee01944934c4d845e08b484f8c591c6239343218c4c98b308bc116909f0c7e35ac626c033218221ac3b28c45812201946b8464980b611446be454f8a9e41d202dcd61045a08bc02d8649188a319c84f8c4d18b119266b086491946199c0a2803310ca21ac84a8765246649740488da103f201940318e051c3e486c6dc46499ac208b4117909f0c923254310803723d6199a324cc4d045e08b484f91b3006608b4115925d03ca07bc3244c4da3da48ca02dc05b1ac13126032844280b746cc6248c6b237200e430f8427106a10bc2b384ff1aca318c0a2925d0122079402d8063045237548af8d0880b7318c0a2809100ca49740f781e5045a08bc1338c4d055a316c68a805b1c59316e114822b18b5318e1148c89197e0da40d681e5040a024c0308c8c989b08a4115814524ba02440f281ef00ca313462dd2f7035a0da46a94c4d8a663452624cc6b188a318c626863d0c7e19043228c7718fe316c844908724c20ab41868c4918b204f463dc2e721b1313601f861f045a08a4332918f10ca31348319095085e159c8f984ff18f631641b48055036131ae30f822d045231ac332918f10ca21ac83190950eca38546228c4d007e47cc217856718b213fc63d805506da06c2635d1b70c8a190c116822f20c6425441a866710d61d9470a8c4518d6316c62691f304ce316402a8e2d884200ba70ac03903f249749b24df58ce243826e6c22d045615440ed4dab8c3e18846f080591b3d347e3208664996f0a0c1804c7383f2024a4c8c7530bf51df66f284b51bd1183665b827084bb09746b0427584ea10b2145c1490906299a12ec25d1b0d023603081e70119097630683bd079e0c1c2d8859f0b5a097414582eb18e6347c0268049095614ac0548dab13221df471193890292299a3bec4531c521df470f4dab85d6121c5f38a671b5604f40a48cc926fe34626d5c50f1af91df631386430ef9347e12e8c5498e70ef41e783070c1a097462a828b009a35ac2cf85b1009a12ac175848708ba2e743a4c0a714ce05246bb428b80623114026804b0092328c6fa8c95191232cc04587a7030a435c8998cab08ba32ba12ecc930516183401883bd079e0c1c0a2874918e6019412e876319da26941958dc90c9e4d623b1c0650c36496212ec065083205141758031017636ac3b18e2900b2015c6d48d1f04ba09c43cf87a30f4e1d043b8876501be05ec0464763828a1d8a6d5c61b0c86487a639c03118e605141758e451b561eb43e38343061a269467090bb1f7e36f26d5c61b0b6208b42d3859f0b5a08bc831909504e2369484f8e1f19e3121c2164c73828a16c42cf844b095631cc9b082eb19ba121c2728a6698e705143b18e29134746cc8c14749828a0bac044860d00620ef41e783070b62167c2548c73090a4e2472e80591e720974919879f0f461e9c3e4876506860c344d2816119ca017c4d1874898e716c42cf84a9028a0bac04483bd079e0c1c6394cb78f4e1d9492e4c7382ce299a4d1c0310452299c51788c5090a4e2406980570e8205ec68c494b885a436c0484939845e08ac19581368ec7121c78a428b879e0f141458333061a18341de8307045e08ac3b1894b006224e44d18c45009a012c6518df5192a18941a190c5172f42543e349a385d60d0c3e38875212a45a41388991932201640268c589323319c0258da0927316c42cf8cbb18ee0bac02684ab1c62121c5ce80a714cd1d8e145830d0c1a)))) (q (q (ReplayFast.packedGroup 6 0xf1403f83cf065a09740b0884700fe020c042805d023a32cc6a48ced1b923a2c69d411d80ba0214041807f023a08ac67c8c5f1486111c53b854f19aa333467a8c85037600cc2ac454f992612e43af854f1ba104766728d4319563704649803301760c4c08e4cf98042361c33886330046194c30b807f0106021402e8dfb19aa33346428645006602443b2886b071a198c67d861d0d7a33e26fdc08519261d7c80c90bb1ab5324e8c18c92908f016c03f8085010600846c38db319b237c464d8d371bd219140199201230637e43b087650ce2194c831886b20c20e346f08dff108e46446fd4f159b820c4c6724e5d897e12dc73f86a51cb939be3528de89b4f01447374d3390fe1b423fec631083e369c13385b1045a169c2cf85ad045e015c64a802f1b4a02043218d3303de14ec76e87fd2122427421f849708cd025e04b916a9d2b080c05c4e6f8c660bfc1464e29893643b2702c15700b536a6114822f00b643b434781028bcb163c2f24d658026011c02d4209841244ac8e54d5383ea44c23bfc62b0efd34ee01991830176047608e875e9a0b014c24c90ec99470f3c1de8229045e0414084805106053256116822f04ce02140174c898c5a011486e90c498ff07b404a47758b12119a08ec25f0eea406414c811d0be607043a04c778c8a489a4d2c07f1349205640a842c98d74dec7114b979c9a353c6e8828b1cdd29461f1872092e7401c200492582ce04ca463c08523f522e639a87208bd31a8c12e83bd078a17a452f8d99081e1ce452b45e98d46169c2cf85e88e9308ac51f85b1079e169c1e2859f0b5a0ccc529811b19b2339484c8c5f096a02146704611a21e45020c3c31522ce223a008c011030d0f2e3ea8848851707bc29d90ce84bb016c6b08c93027a0514667807318a9016e145805b04ba3584649813d0c210a2e02d825d08b20f2c05a80af1ac20f3c11683bd045e0a2c0178265060225cc461428b84ba016c22c83cb016e02d46b083cf077a08a445988b919261d24180828b01ba231a3a4c3bd078a0acc2048d65072e2342145cd59051635aa308d37f199d0f2e12e805b1ac20f3c1de83cb04ca0c044b8861105ce4dfc1338c97078a4d2c642831312e91846114891f04ca325406e80d51302136c45e43cb80b60f2c02480311b0609746b08611192635ac68292330f4e0614899845d1af918460258d58879708bc116802f04ba0f2c27288c08797097402d822b129208a449184d913064dfc06b8113190909763088e5d124a097432a874f00b624941338e050c22388c30f8cab0b62167c2528d61079e08b41de822f05620abc1808d3b1e7247d484a8865079600bc21088991c790f2e1de822907960124053836f0e922c8406b8a628c23016c49282671c0a3584116822f192618441578b9714a238a46d48c5989060a2e01f828a94a316c42d3859f0b5a29448308fb50fee190c3a992331b49294670f8da10c86204e8e492328c23204c492825d0d26016c1338e050526184470f84b718d51846117822d124a099c308802f1ac209744518c93029216c42cf805b1c0a1294241816311ad18466b089250b62167c02d82671c0a12946498149079e0ef430848139ac224942d8859f00b6099c70284a5192605241e7822d077a08bc210802f0c23012c180822914a10a2e173862d04e9097602d892504ce381414582af04ba32546598cbb1946011431091eb22ed09766b0805b124a099c702828b055e204c62c825d1aa63a5212ec5b11ac2016c492859f04ce3814252828b077a0f3c15783011026316412e8c770c213166133822d045e2e5e21080af005d204e6558e231cc2397479c91f30c7e187c84d428b9aee016c4928267045a08bc145804b005e108463f428b9ac2016c49288130b62167c1338e05094a09741e783bd060218440248f1523f60c346448149051638a46d08c59172e48ca644cc8919453c562d8859f094a31de63b8c67051702a41454c6798ce387a308c22d045e00bc30186110d21204e16b88131e2a34ea409c04b10253c5678a85331d2932266598cbb191218fc86a850f08aa32ba78ac44118ee354e17384b51b5934ee65582e71e7131fe6bb8d71096a362a4b9cd3b19252496492805b12e6113c6b849739ac2016c6bb8d53077a0f3c18089250b62167c2528c7f12e6324a74ac5b10b4e167c2d68ca705ce3692745cced0626372273dcd9d0626334a716cd9d217636a2702c22d045e107c026802e924b24946bb89c1896e333a492c925077a0f3c6a983011aee016c6b085b10b3e270470284a512e70524114897314a302bc0548a2d14b203745284973829208b411789729c0b0524116822f009a25ce0178d5905ce25cc05a88c29a770b9c6ac49c1992e3254659864f00e208bc115925b10c640648a58298924b0ef46a98d771ac209742d383c50b3e107c4928ca3192e3254038864f008a12d465d86a319664304432886320c6425480c90c301160a6419c84cd081e17a44ff492593820ef41e78d53060216c42cf841f094a006c6bb805b1ac208bc115812f124a34ec1738da09a77120c69d49c1879e16c42cf841f094a35dc6b083c5065a38144e08e2d1b9236e4724c6431f6938b6327831319ba3ed467649c19382120c70ac4b719b9381625b8c849aa735dc117822d213e16c42cf84a500b63584649822f045a) (q (ReplayFast.packedGroup 6 0x8bc114810b05fe108464a8d9f1b3a018c32280910ebe1d9480c886b10a642bc860821e8cd30614210811d0112361c114822f006200e401b80350ea632540a581c5093e042c16b82ff1b3a19a486c821f924e0c344d241c59b4234443198da705fe0a441b282bc830b04740448d87038a061410f8031007200dc01a87490e8a132c3d0849f1ad51e86114822f02160bfc6d08d070c6210fc29084668e8b02246c38229045e318c642810b05fe3ce46d08d070c6210fc22b85270ffa36bc71690d322e1087e6c38229045e1d143fd87a1027204147148103172e0b5c17f87f7043e3ce23d0c7fb0e8a361c3d0806501221d848318925172f11e48618c62924b01940488761212a361c114822f02160b5c17f808b0d4a3ce23d0cd87045208bc71e849b1c5205640858ce105ae0bfc02f8da301221e8404547fb8e8a052c3fd876118891fee0a58d870b6208a42d3859f0b5a08bc83190950ff635ac861847902160b5c17f808b26fa36923fdc14b099602246c385b10452169c2cf85ad045e18c424f843f0216119c28f82d705fe022c6d28daf00ca190c30e92168e8b361c0098053009e0144492874508f203cc3fd90632186387c6318da11347052c626492580a2013c00982d701e21fec84a808b1ab11fee492822d04561d843fd8091012604fc0f28d710c86110c29a904b03b633240f38ccc924b08bc115806500c6017c6de8ce1065604b23a2c051009e014c114822b021204e43a2876101220254032806103ca44ac69f474598b6418c30f937d1a2a368c3a28629106a382472887031c8106166c38229045e379403281850ea602443b0876520c64254435877d0f3e042c6d591188f3f11e424f90c31bc11df66c382d705fe022c6cf4753845208bc492418580ca361c114822f027206140188039020a127c6f041858272361c114822f030a04140818479093e0b5c17f8de12186367c3fb821f8ea6022a0c2c1390c86033410f822900a601446d58de11b3e1df408482d701161e7c3d390c7030a110c216846b099e48423bec0531bc2190c6c3849b1bd23ee486041c5823a361c0e28139134637946fc80650efa00c45cb477d9bf238a43be4b978c8603346c3821f0452014c0288de11b3e12d46f4849b02120b5c045879f0f4e431c0c28b96934704e46c385b10b4e167c2d6813f0296268c64690991cc238a4009904a991b190c6c38229191a318c87681090062014c02882d71b4218848eb4c8d8c860194066821f007245dc432886320c6431c5cbc443097648424d1cd870452393471e849b1c523414084803100a2387c16b8da322ee425c04541c5823a08b411581c504ce2e5c4d18e4d0c7e32348bb886b0eca024404a805d00c207940ec8d3e991b361c116822f1c3e107c029802f0e92017491349a39b0e08a4117806501221d843b2909510d6323464988991c62268c24f808b05ae042a649c64300a643047184c8d9b0e12fc25a9177189a3214029805118b532166318229045e249c082810b02b2319e17f8f3898c7126c24f8e22972f099c6c3822d045208bc0188039006e268c3a484bf124e01f4017841f18b60bfc085849b096a388a3a4c5b10452169c2cf85ad045e36943a48e1e934708a41178e310e9236b2493c229045e33743a48cd2924b00c4492428b82b2412a0e2c11d079e0f1419781c51bca37e425f828b19b1249601c80371bc2367c3a4c49f05fe042a145c22b0efa056409941c5838a04741458d8a8a83127c231428b80c6361c114822f111e21c40c387af0c3e0b5c3b280910062042c24d849f18ce388a0e2c11d1b0e08a41178dbd1ba231346ce82ff00a2042c24d84b51b81047602d825d00ba04743a4807d00f6249449381c5192e36f469a8dd10066190c25a80911b821d7c3b290c710d63b742a784571b89071602d874900fa249408e892700f607140198c9b194e32344d18cbb26da0e0430e8c9f0dee32fa0e2c64500b601ec02e825d01221d7c3b2901910d642bc0e283151bca34dc145877d1bda115c8608de0838b016c02e864504ba02443af90c70ec20f3c1e2807d065e01ec0878089043e08ac7268d4f172e10642218541038a04cc0b384cb08ae494c718492780b6017412e8df11966372473f803318c524966c3867100b61d2403d807d00ba09743528c8519262494186825d00b6017408e874900fa01ec4938cab1966325c4d18643215e1af480c8cbf10c64642655c05b00ba097401980910ebe406402d874900fa01746c190af1ab5324e02d811d0042008c0448d870c2e18c42314c858ca2268c019922d1b9235241c68e849347323464b838d198524963a48d870d4a02241158924924f391491a8ca68e9304743a48e4519c2268c65347498e92361c4938033190a12fc25b8cbb0d4a32aa493c05b00ba0974916485188f2430a423c64f10a11d266768e5d1b0d15663528d86823b097402d80891b0e021403f811d057215640b085e98bd21d222acc05b010a047403f805d1b0e1a942ac8dc91b3a36cc92f8c968ab3016c02e85591bf239fc6d6925f19751566493805b00ba09744a7864b111e0a6418d8cd8823b016c03f808500ba361c08e86a5089615646fc8db319b247fc64d45598ab233d46768cd5235233722accc930ebe1d9480c886b0a9e214c9048e7e8a9f37246e891771b710476044805b010a) (ReplayFast.packedGroup 6 0x4682644c17f190b0f8c8124c7787b20cfc1fe4c6ba00a2284633cfe918c70e143954c5f8e6e174262dc1a50dba14b262acb970c2e1c4c1a89026989b0d3c4154c4581ea4bf25cbc29d0d3e41224e0c197073a0dd41b786c1069e185c34f882a934b32c465785b2932b0edc1814011817600ec008497783763fa24a7c5d112731494395492b88d61652493c5970b42249636e92bc90a70f241dc8277060520ae197833301864a7a3fec3eb073e09dc94292aa8ff701f487e47b18b7e09123d0c0d704711e7e07a83ef04ee0e7c81982bf0792026c053836f031e43923bec277057d12761d8849d07f91d4e19c82c307fa0ed424ec37b06390a4602882ff0521124e249849d0b651d2601c861f2262190c30f9119007221944319063218e10bc2b78c488e8b196c83a85c70556095a2f4c3af103116c6275882b0a91169e01b86212261167e0b8923c8aeb018c85745598c3e413c8a7454fa12a46ea145c0571e6d08be03a816f0406077a10fc077211106162c0870e823b1ec414c405d80ba315408e818500e638120c2c11d1aca361c04e805b0a9e3594116822f016a061401784210b3d06161e28267269625d46ad8ccf0626358208ecd871aca36a46b2821f1b0e169c2d6807900ee028c050807300ea15842ac825d030a43b4145849f023a15d22acc3c5079e0cb41158a53143628fc52e81bb1a6e34d41898ccc823b08bc114810305ae43b423c811d04eb18b413a421f8ab2115410f428b845208bc17f8102823b047470f4275808a09d210fc05d18aa16c46c3845b08ba17a4023828b043e39146f28dbd1c3e055c7968ce08bd3361c02d825d013a028c03985e88517361c1e783c5008e087c05a8157013a0cb414589c11e2a37a22d8cd870ab201dc22e805b008e087c702859f9aee27046b8455980ba31522a7c15d1c51126e022862d21890a2e116822f12ea25dc017421f845208bc08181c58d1e04120c2c1391c52097208ece151c4502363fb8767012901766c1811d0112361c114822f030a108410f805d006200e401b8035192a318c0e2810b0896319a02ec21f030a04746c3828b00ba02342ac8d870842325402986a51c45023608e8185043e0a2c02e842109363254029804f00a237840468139027e412c66e449b823a061410f828b00ba08b4117849b213e112c79c8e611bd237043108648893736e42d880631bc2337409f80911bc2317c2a7405d9b0e318c114822f00260174042807f021643b43a282ff0272112c6d0924b01210a2e10f8185023a361c114822f084e167c145801300ba01fc3a2849b0d4a38a4085813905ae0bfc0488c891b3e39ec2a747459bd21d246e0428b8b3e087c6c3828b0ab31a946e080630e8a19142ac93590e93339409f894f10a51d167378d868517167c30f8427043e0614210811d051636cc6f480630e8a013c686925708a237b23a2cd87093608b4114822f1c5200bc085813904ca0b5c6448d9e851716c462f828b00be153c334c13f0121153e3af8765203221ac857854e85173354145864980c621c22d8c10f20960a2c09c81590c7e37040318c6a8b3f087c0c28421023a021464a804f0c9204e46b0813f0b3e412c664459f8cd204e42108c9500a2021430f813f051616c431f886510d6435484a87650a1e1df4049904b0b3d19a62108c9500a2013c04289390cd21d146f4813f19c91d1609c8d870452126c228810905ae1d1402f813f24ae37b23a2ccd3240633a2334cd0d027e3322324c11d030a108464a8051009e187c10f8d870f3e192468c91770d4a3492324c1850842325408e804f00a2187c3cf8085043e02246c382290c921d848319095172e19a449c85591e72022c16b923e8cd302141e783c50cd20ccc8384669821e16c2324c421192a013c028861f0f3e0214048809500be07d42cf89390b6345dc145459f80be1924672428b8b62169c2cf85ad21320a2c730421f830a0474334821f0026014c02780510e8a1d243a98939011a187c333879f802608ac432886b212a1d94048809500c207943be912b1a011df6139892a811b08ac6d08d110c4238c431f866310d61d9404a808d03ca26523a9c01300a61d2402887531b423374310805f249202423a9c0130e92014402784cb084202246c382290efa430c23c816502120b5c3cf87610eca4254435808b22ee430468386410c521d4a3cfc09100be333a3bec22b0fee1d9c048809500be01840f2912b19991d4e6d68db11b5e19c435e862f21c11d261158139029605048738cd88e8b087c00987450272052c0a0908e8e8b047410f804f002619a40c2874501220254031806103ca342469a8dcd03ea37123a2c11d043e01440278053003219a40c2876510d61d143a4806318ed1d263b2886b0ec2418c2108d871b72153c68486710ca618a48608dd50c8218bc6ec86bd0c2d1d166d0924f1b39087e3348185084204746c3822d045e325410f8479093e1d4c3a2874901221d843af906320321e7c8618da11b720994429802f00fe249a3a4c22d045e0174031802f04ca36723a2c11d0cd2087c3a98185084232543a487448ea7361c114822f0272052c081877d20aa1e7a3a4cd87093e11e43b0876520c621ac861925b1b71087e0c28421192a19a408e8229045e042c87682d70272087c04587a70eca1d1604880631ab5087e87681391b0e))) (q (ReplayFast.packedGroup 6 0x54c39489c7899619b634986ae858f1cd44e382c716f2272c3365219912a227c6358db09397065c6d183dd0f2a401480487e10e3a3784201466d87ba2cdc90c80bd049a100c3ca8de10f1219b40bc9024858f271c1ee833d21461f8c80482c7032e1c744e5811116bd48562c28ff98dc61c324e5c3dd067a428c3f19009058e065c38e89c70e3e1b2c4e58c0d8dc6425a4e5d28d16bd0b1e19e90a30fc640243c487e11142271c1f582d707ba272c088924912d625b490a87a123421c8416383190c461ca434286e70dd23fe24e5c33d21461f8c3c487e1200a0f744e58179204a093458849cb867a428c3f1900907ba1f8438e90050b26085c0da824f16bd271e1f58c0d021e492c4e389cb24324bf480f80e901f6165c12a919d839e467290cc3dd166e02f42018de1027a09dc3369219199a0afc3c8820f113e350c3864c0da4a6065c97e80cd24ae30346888de0981b0f7420187e10fce22843bd9279029a30340449328a4af4bf407d80e9019a065c1ee833d21461f8c3f390090ef61c7c38e814d0d96022466e821304d60d3c0e7898f005d494e1ee924b166e02f42018de104ee486415f866d02f2083c812870d0f22227c6a1466d84ee0fac38e836f113a214c3ad868f23d902f61f582d70fc648543c49009199a1e848d08721017a188c336471d87d609dc38e524b867a428c3f190090fc222841ee85931a861c34371869b0e513cde0808f36a4932c440888b36a48f466c812523f850a1b6c1ba5237a65e2fba914cb6d265e2c42913cbd3265e2cda90fc1cb25711c761b7837510a61b2c33c871ca43309dc892929d21f9449613b82b690fb15fc27991248ed30334853466d8cda1da443e8684a42b1f8c3f08221191a0d243ea5211a01a0144880520da386309a904c22d069e409a903c3e324024092901c5830435434e36d870c9e4f04ac8694f238506066c1ba4c4d9e423c8c25a8f26910342c43dcd2711b711a5e0d09332864301dc15f42ef87923132060c11505860cec1f0822101aa220499787870f1a1ef43ea877b0f720c74190834b069a053417982ef0c960a5434b84b10d0200dc06092dca403411c8d051ff89b21a3c35551fb9bda4bf28fac6cb0a5d47b659b87a1180d478626c906aa3b30a0c87751cf8d6a025a6f6d00d018637b28e4cc8d0f2946ee0c781a1005d466e81a8402a3070fb466e8197048e0dbc07e930aa2d710c425351699b462e428b3cda316d936e63418db8a2bf144c86a514ba692095a899d0a30fc2401485a511f819a333288bc4331bb143b61e483bb079e0b4a86fcb0103922af286ec3c907760dc2869c129005d433e13f80b7057d42be0c5802ea13b0d443644097812e18a284dc37106e601541465099872e2b6284bc5930e19423e16583eb20920ccc8f3830304ce030c03e8ca304ee0a0c3a790270c16417e1a7802ea0ab0fac813903b06a2185a825cf8f1dda12dc7c34d718b7610c46b885289d171e547458b488f770cec16183e10d06036469f87bb0fbe36ca7e0c3e1265e411c3904f378b7e091a78ac7e31d171e249974e858d960dda297c19f0a5d39fe14d812b066139ee0c7802e9cdf0cfc5cf4e51865e394419942d588e611d416a4e6180a611a2169d03b05a60f5272ec33d067e2f4a728c07d0e9d39361228fed009e4402722cb9f1782390619f8da09c7b0e7c5dd4e3184ee0ae2716d0bf220640ca714c1471d85388e06190329c3f0d441ea4e15883e108422f46df8222093231dc4370dbe18ea704c11502262de2702cbc10f422c726ffc285060937ee4b990b69bf30b340984df1859a37b612b900d1bd301ec0984de580a610fa137c865212a09ba6f0c33d17513766234919b08bd375603b82a29ba310c42514dcd85060c12297c4310b1614ba6e4c35707a937160d282469b830cf48514dbd822a133c0a94c978b7a325a6dcc0d91b67133c9704d3f8d0634fa6a7c5891a9d36c63f584009b5f46840bc86cb0a5d36b62c5931c9b5740243904da987de04041834da5821e40326d1c113049936861ee90b1113e1fac2014d9f8f724c826cec27710a60dba6c3c79d125515161f685449b0707247f44d718b52128a6b2c19f0a5d35861cb8f509ab709fc15f4d59886618ea6a7c4310a5d352636687f49a871b2c38f4d3f81b20bca69dc5fd0de134de13f82b69a6b1f7c3dd4d259a0e1ab268fc6cb0e45346632886f09a2b0fb47f64d11816e1df2686c3eb050a342616583029a0f1a7434f86169a0b013c9314d01988a4aca67dc6452281032611480c899f30f749aa4c7380c631ca306c03d0c1933d602291d899db005488f4c5b8b7a316a3a2c0850e8933a631f914099cb187468f42b18c5609ca104c2b10411338626692e099bb0fb49564cd98066497266ac3eb2555334e02191e08f6b10743da44f1883a13c2060c22701811da61308768859309841644ccf87be4d72493c58d124d33361f18238999301149034cc380e2499a314c0430c5132fe32992369977081497b4cb387c24baa421c3ef24d915162de928280df01bc2a247ed8452210a31ac22b0fd9167e1f48242852318cc148435f86be167a145c635051532562108c94995f01648e74cab80b2445a653d0051142326a64fc3f3267d326e3958fe90dc606d42b14c979fda0914061907e9927068c1234c8d87c61e248049025254a) (q (ReplayFast.packedGroup 6 0x4e161f581a101f608fa9b3c0b91c46012411f5105912a440e4509278a17f168412b4e2d9e8a3b8418d8f5e9c47011c05c4df9a17e440c18344098c164e1413b82bf07d610249c28277270e30044fd89ff027201dc9c48af71bf22e2c716811103723b6c98e81d89bf3388c12991051bf240ca711d36704ee0fac98e87d10b8e388c806536784ee0fac024804726cd388e9a490e51c454e2605b9384a70f44949c2c3eb08122eea9c1d12b00ea02e29bfd2790392495a9bec35b07a94dee0da81c904321614616537782f208624e5c3e30cf21a3c39189cb184d4dd63ad8ccc8fa301d40ef43938fa20e4a9b9c04706014dc6165832d2092409e0878693204e09323c1c81f0f054dbe1f98408a32f0ccc8cb832ca6d701dc3a7536991721a2462a52bd857e0adc03b90fc9f7f01dc7df50f780920dd2813d0030e593816288871e9a1b0fd481348b98d1a3432305c60b059622e411480bd07ba43dc1cf912504ce1cd47028895113e1fac20082cb07d609dc18186890d1a0e5c6358917157a0fd462a4e0584ee0fac70250f78c1602f4994873507ba02f420087e10fc64014450900925be26344c78acb059649e485b8bc716be0fd4199832f1ca214cc377858105960fac87b8e0505063c9a957c0fb060140ae08792df0661381695783028e3b15bc815460b917202f41ee8e0504ee1cd41cf9125057e01dc305889f0fd63704200839715c9182e133871d210e06840c7860b005e439495e5367a0660f241b7536587ba4d8a6e2c5bd1b894d8e39a936188064d763f0935991424a22702c3dd017a1cd47025355890a1c8280fc6e70dd23a163a191449c0b378499483fd0fc222849448ba885470a9483882a30102159245cce85059638141f580bd07ba22e439a934b060609dc80f932924554d2e1ee86790e42227c999c7eb23db0e5c20048b987ba0b2c1f58aab159609dc8198303019a19e46668791113e22e2742ce05067a02f46f08ae5072e1cd41ee8277166e0fac20087e30f1240248f68e850d1e214a742d025234205e47424e059c0a4c2e39a8f649c0b4ccc05e839f0e0a1c04398930b0fc61e243f088a107ba381456552c58b764b12702cb1d1c0a4094644927902f22f145e385bb20154cce39a8f65017a1cc498587e320121e241ee93330e3a3d440bc902525ed4cce7a89329872e2b2a98ec34f02de0dba985c40508060f6c97bc39715554bae1ee871e846f0e8411b52e186de4b361e08deca573161495c52bd81d240ca95cc1d1042d4ace33c8d24a55b1b740cf8374a55709dc18252a58b261c4294fc6db04fe0dd2942c68f060948de8cd87a0a307454c6d1516984fa0dba8b3c27d06e9433e1ed87a0817b0e8405e501f87ba39bc9088b1c9a87014c29549c180e601ec10a47e79b6222b211bc23701560b1e13e82be84db14cc2b240bd8e6a48dc05e82c707ba04e43f380b7057e09f411b8d43067e3684201826d0fc216fc4e04d438e6a0f745b6921902264a343718d43212d09b691b819707da091c0668139058e02f405b82bf04fa08dc15e829b04da0994867873507ba100c3f087e3200a1edc8b38da105e245a433c84d901d64d0c357802f0d3a43841a7896f8daa337211bc3ed07ea470c97e901f220208da3f3c735032e0fb41ee81391cde100c3f087e3200a228480487e722ce49e46d091690b7e091c8c180eb01fa09ac1a785931b461cac4b78b950dc600bc941c1d3088e1592936c7e124cf40146d142ef87820bba92ec26d0d964c9a91bc735246d495e8018fe8a46f02f491b833f07ba495c3c387911142227c93c8d43242a2fba92bc0bd24ae48dc19f8b2b07ba1e846668beb0292051492e52638b3216a4255525d816e136475a52598b26086291bc3dd08061f8c8048d43246d04361fa810ca46f0f7420187e30f121f844509279246e485690a872aa4af02f41ee8e6f08061f8c8048d4307ba39bc20187e11142303439552538f120cfc9255237a46e2d42925c7e3080502f639a80bca11f09ac82f49c1a00a45a205ec2c7027202f40cb82cb07d60f74847827720661c74993830306de03ec44a889f0c5e1a2413583c111421fac4e0840118d649e44b7933f142d423e1ee898d131e49245af92190e3e423c36583c119b9423e1f581971e6e2634390871f0cf21b2c6868cdd079a0d44847524987d60fd497e901f01d203ec2cb859d0c6a4824017508d8e5a423412640bd85960fac1ee80bd04ee40cc18180cd0cf21a24346805d0e42225444e889f0eb61fac6668401128624fc6358c5507ea2c4205ec30d07ba2c7405e9211080222943ca9279178e49246338b5ea49316141fa81d10e561cb437186930aca14cc824508f8e3a263c3908d070cf2423a914d047199948468048789199a1c84066867923cd38262cb92cc939722743ad87a08e531c5416783d4858f1cd41638e5d07ba100c3f187890e522f4c6d0932f180e470c59b4729858e39741ee84030fc6402409c87290fce382472e83dd08061f84802824d267a2db23f3c3ed23864bf480f85970e3e1b2c66e932707824842394c2c71cba0f7420187e30f121f8480287290dbe48a2394c115058e39741ee84030fc61e243948179204a272a394c3dd08061f8c8048d430fc2228493c87e70ef61e2439489cba67a2caa394d32f0e422fbc33c81d10b0a086438680890dc6) (ReplayFast.packedGroup 6 0x1e1c3f0932f052e2d22248c197248a4bf20fdc1fb072a1244190839f1cde35845af8395177649b463b4d6186422f945b683dd24da0ff2248c39b03f5087e2489271216107ee190821f05e207ec5b68b8b1ac22af20fdc321043e0bc481f8e8b244e07ec190922707c2030474583ed25da06e485b8795200a1e6c80487e1115642c4395872d0d264f8c7a882971e3a0e0c6138f450b7e0a6c8428feca7c7402485883e1067e309c39086792653136435752ed95ee4f8c7a8829724bb31ac3f041fb87c24f9c9bd93d503721cc40608735216e1e543cb879b100a402422488ab25661c2438886e30ad61cbc34986ad0d6219e4177817903f6022492e82bd0b02216c78e42ef9a7e0fb411f82ef06e549760a284d925da309a745d22724ba4ca47a893e3067e3a2c85b532998d61e1c99792f71691497692e93e69ac30cfc6b0525da16e1cd4745522797ca426456c93e107ba37ea8c1d007216d40fe19082f11cde087c768cf5119674ca45dd42f181820f94871421f864240fc9f780bd17160304178821f06a20f040cb80bd05e24a7c4fd89ff06422f9497e80c11da2341c91382ee843f065c94f8be52386309c3418b8b07c227ec4ff83ed19ba0dbc36586d50e4622548028d07043d0bc68e180bd184e0c845f281971cde460c0da8fe90f2a1edc80482f124ba32ca9f7d03f07da438c06051838b26085a81fc321230640fc060832107e2460e05e8be51716460c5a441558b42096a0a6c155097205329f6c44508cd4fae25c872ca7d30b440759128a7cf1cd457b53e5995e129a9f1caf7067e2b629f0c73517c939be7378bbaa7bf06fc0dc8b94a7bb15ec27993db886241da3dcc34f04d62f944ff8f270d2e309c3dc8cb29da30d3c1a883c9069209ac1ae86cb04460f844ff86db1a0e0ccc087824d0f2a40243b58cb30e46309c17082e305ba1a5c4158ed0a7b32f9484c93d787ba1cd48a8c7e70e59244e8a8861705a627ec489833f072e377a9eac73513fd4dee39a89fa843f09347f4810f036a07249bd8331185a0abc10f53d384d2099c19753d187da37140d29244a79f0dbc80a828ca79b0a7419853cb8b26119a9e4c6eb0e5d454638a9150a78f13cc2bd93c58b7610c42945183a3064cba9e1c8a125be088c80288a1049a0e2c08787d505820cca9e0c4cb0d5d4efe154808106594ace36586db0daa4acc39153bd8d264d129ddc5bb20150e2e395838b1fd1387e3898e1ea773013c028837485530aa41994c07a22a040c00e82d1268a0aa6154832c880b004c09840c1980e1014060839f0e6a2eea9dbce23008e00740814c078736030234bc5bf07da1a5a202c4050642030499e840d072a2f941ee8bd3a6ba0ff2202c321018210341ca8bd318021cd41f08da1080a301c3f087e3114240243908679276b13649d9d2df0d5d4ec633c90b2a62713ec2d9516987da06848b45099a1322f9296ec38503f5446e1ec84029cf711240fe47ed8a8a0fb411485bf23861fb46768e7b1a29030606092dd22364c4a504ca09141a00ba9b2c6dd0b7a4ec2922d015248a0dba989d2dd06420304398873d081a48345f252dd8642030439e840d180202f46b08ae4a02b0dbc31b83729cbb1b8c2b440c1818239741908411081a4d9480a520da6ba428a80ac321082210345f282c3022a405437187089a7f0fb40d0837500a208fa3dfc08303bd030672e80c10642104420693b30d96483436582c31a7e4b742a286cb07da2bdc6138c2b0b7e04547f68179262640543df86e3103e4cac0c28c2ca7671b2c5f2930b8e6a4b2e1ee92cb214539761908411081a4c2c600440d9cba1034600520d81820c8405e8c0117ca10341618d3f24194ec60d2900aa75f0dc4319909a85e3036434182f0a60733741e09302a6c70adc15f8077210d0b5616a83d48fbf1f7c246440d867a0cec5f240c1881a03045a48b3706422cac96ec7352679489e0cd9166881b03041f28b3706422cac91383f322361032913c0c1166e0c8459582c306762c4436f87990f824c4a060c0c1244e0c8472e83db26c5489e1908e5d07b6489c3c487e3052f1cd42014295852e0a5496e53ad80f60762805c57d20154eae03980b893f3171c12d40c1864244246008be513fa27e40605023a0464682989c11526254ea61f9900ca74f16ec251511b8e624cf269fc3e11966446c69f4fff87e63ffa9d2c75b11551d1e3a38092a403480499753a387e640fa1bec37d0fa94e862d5859d0a554e7e10e82130b0a078a0a8c4cf02a14e7681a840082a304540a8539b87b64e660bf9024a72f01cc03b832ca72b0f241ae83029bc337845dd5393887e48c40298300a6e70fac14192aea6d30fac14193729c7b006c01681aa93970fcc206423581ae08d2305c5a301d2032a10fc5850a66086410f939088130f8c3d043218c164b5c71e83eb08120f049c9827706de0f0c819804f0606335436593690c164b5c4fd89ff13962d240c780e9064200ba9c9c60b25ae2eea9c4c59304394da630592d71c7a182c96b91251775427627c86ed0daa4272204d3890c1627ec4ff840926d22eea92bd2570e594da616583eb04ee0c0c33c805d26d14e462c28564a71f2294395538987364e22908c3e324214e2682084098c164e245dd839f08114dd60669374a71b401485b5389873610220e2c1c506014e1e12b807b2019))))) (q (q (q (ReplayFast.packedGroup 6 0x5060a08eb51d42052c772545b9272174aa2cc1970439515e0128017020d50861329420a3b30fac18191d9060d51562c58466a7734ee48775453818e0f52a28d071057937161f68dc4a36313dc8d846d786a21b5aa27d1bb1fd94e561f582831e464e541b7544d87b608e2a10c26906052d66a108b58852f0f7414b5421a84228faa25c6330d2151265118573150d511e33c805ca3c713ec8f154458cb61a2a76bc2e905ce3b5aa21d0b1148150467218cb118de39b4a088e6aa88351045798571185151062b9856d15e94e561f59394a87f25c419f897ea84f28642b98a4a9c53509c714543d8e020ddaa1dc59307420872a1cc3ed211e0dcc1b88265237550de2df84a2a86b0f7420042b584ca0ad2a19c6790d5d244e489810aa8632d946678b08a85f2dac3418b8ea85b03cc01751b1869e46c2a15c6050c261a42a14c6330f65478e1a791e2a1d732bc2984eb5828204fc0a18eb48daf1b5c8755223816a0592857c04f215d0ad613382b49bcb18c46f24e9f827e04f474f4ec983920bd23c9c7931fd137267ca8ec91f22488c7ac41419dc205047ab42f585ea3fa21b0c3611b915076a0a941ca84f509c76381451d69509e0a4814b1d3d50961e483bb06ed38a67ab8e291d61508e0e885830ac1508619f8b52a83f29cc19c8a66a0bf40ec82f83d49e970c5c1898f4aa83b2d945b8833b148d506e03d80730431506651f8b59067a2d523d8c0f70f61505e2698b66a82b50545b0833d1481505619c833f1485504e2e987930499504601981450ec5503e5ad84d3147d50364b9824c90bf217c5b2540b8b3205daa04c33d157d501e19e833f159944ee00e913aa80b16f44215403803e004c0d84d378da634da978c0b102c93da665792f11ed2129a9dac3e30f1240246668721019a4ed2a00d0430e414f7e2de8244a1bf4f7c86f529f873e4a7a957c279255d4ffe07d8195047d04ee7618eb102763b82202c01508094ff600a8013025d4fee69f87d0a7f3012c05c46c58d8a0d529f0c11527c14fde1d3821aa7eb08841118b10a69b16fc0ca934c90af215c93c53f383a601cc10d514b8b8e452a79bc3ef1e6d3b461f383f11da1324e2de83ef01f6324a7e2c5c7226d0c6e18d8fc4a7e30154180534d81fa090242ed34d10b94fbe1ee8720a7c71bb49f153e78dda1bbc96d53e38dde1a2a361c6570d853cf61f48f3c9b531a3c6d453e18d3649ba307c6090c1d4f661d382bca7ab009c010812ca77b009400f8130a76b19e41825367809e06a2994ce7f0fc51b1e36384fb06a913f627e86c886171c3c1858710a5ef1c4c1a983d4a5db009400b8104a11b4014450908c9a3f19e468f523787b648da7b5d025234205e47b552b384f202ac15f527184ca099c15b526f88d6133c262522784f203fc18251ef808e04128b5c3f321330f9c2075085816e086283bc7310bd93dae365900a9e6b19e43564e7b9cf61e2a78ac6d321d53b461658e7f114a1e548464ec589b245aa745d3db0b5242e273fc3e30f12402466690450e4139be3c490249c8b01648ea4d6180e604c269fc017003e02e269bc6d90c2d301e183830300a247ba4d8c027003204124c8c0552179244e028804f06dd1ee62d1900c828305047584327a17a4f3a190c37300aa0dc2178c333065e01f487341fb803a004c083414d98d61e1a060c43d034e41da05ec9130f720c9c1f0832105e202f41cf8e6f052e1f84450873503f649e406085c7178d030619080bd073e1cd40fd80c10c6a39144c6814c922702f41cf82f117751ee617880bd073e2eec19082f1017a0e7c737832707c20a5c3f18789265e2c72193c321017a0e7c5cf42f1873602f2177c3f51d1508de2dd84ab0b5214c20a6c98f0fd902f617881fb01820c8405e814d046e26441778327025626c2193c2f10f723d4419f8881064d1ee61f680c103f60fd41158881064e0cfc6b1903b072e245c3f68afc864f27fc4fd87ed184d0bbe1f683f504561cc49bd93d50e6a0bbc34f89b1064e1ee41958e1f1a6e244a4d8c3ed07ea403412985970b8e3fb4117818f057a0a6c0ef42ef87c20fd473f86ad0d621fb433c84cb184e0364235926f0d960bbc69f8711031e16040ef8f2704a5264617880bd0182053419081fb046e264417889b105e203040fd83f5064204e47a8833f1692035499792011d8a1e1c36593b91142040c88a93bd0e5926c61f0888113620cfc14b8f1525ed26c65a48c27265e3f043c3867911424ed24d5c6932651264619080c103f60bc405e814d046e4dec9ea80c105e21cc41f0873516924cbc3c3878d0f222284404889f1b724acc61387090dc61cbc34984d90d6108de1fa89b1135e26ac4d68be521324f849ec83dd08021a5434c87e111423dac93c872b17de1b9c2e3900d04ae04a49a4803104fa3cd404586211321053605e82f1064239bc76840bd85e203040fd8321027202f40a68c07046e2d22603c0c105e20c8405e8be507c207ec1fa933f185a27ec4ff932f0f0e1e44450889f24f21cc495992a4829b0bc405e80c103f60fd4190814d2042165c80687b907da12423dcc9fb13fe0d3c3dc8f270d9634fa0a6c0bd064239bc06081fb07ea4cfc61686eb17ca04e45a48d6101aa4cbc450878d0e5e1dec404814d1b7202246138ec309b2301c029903f8b2611a2745d367025601d41294d6187c2) (ReplayFast.packedGroup 6 0x37a6a4d92509aa3187c38983670c6e1b8427f842f209a4942256cd6300c6361432294b7111e37a42568e63029635441b383651d26349c30e80351aaf198c887947c9aa3018c44790bb19ee18e420f87150b5e0f4c2d2859d04ca428474b86c31c9e46cc8b98095197a0a447468cfb10c6431c44481bf1aa201ec6ab50a180c6223c85d8cf729561b8c1c6865d1aa201fc6ab8cbd236645ca6abc0630522030c746909f19f605bc4358d270eca00d404844ad9b0a199c6c294b700c642ec6f494ab0ca248142ba830d2366355c1c6917310c6431c44484ad0a6a0e7c6c294b7282249a464390a1293950466a390a1191d49a603685a5078e01ec8a6915724d204e46f68e28a4d3024401a94bb1a3a428614894c29aaf018c8b98cfd1cce33140a58091012a00d40f28d2b06ca0a447d28cfb10c6431c4448535037e355c03d90a0a40b52ac32886532176338c72b8e3f071a052c6a091b300f6018c8b98091195200d406192691a2d37a6031888f1b0a42eca558575061a1914a57886310d61d948b9915d0ca619449028ce31cae32a41c68159018637a46a05205a956361432290bb00c6223ca57886310d61d948b9915d0ca2194c86394b700da1a942568457217639dca088ceb071a056406192051a8d12b644485350c8a3b7425688591aae34ac67e807b22ad45768638cf7197a115c2258159018639c472790731dba01ec6a850ff9b96018c6f98e81111e1ebc3b29173196a01443ff864b04ca107c22b844b1cd6391c25f8edd19de352c8ae807b006600d465a90ff1a41531638a83d1078e0cb467786a1096e194c723515d9b96018c6f983d1078e0cbc740888f097e1ebc677876500f645cc048915d1969530e38286b298770b5ca5580631be6194c740844b1cbe052c0c347bf82de0cd43868551040e1efa113c1e52219089611282271876097c3a654c182de081c0ef54bf83f207cc68e54bb806600d464554b780da0af2a54c64500c6218c43590c70eca110c0df9224a94319148c854779cd6418c8a752558c3e4952974c73528ed330e6db8e17297e223a3e2c6ef0abd172e1a187c50f9240644338cc30cc218746eb406d80da4ba42e58e46a5d301b4a589019055e372c6f990c700e2330c444888f061a52dc29a913f1d01172e15782b300da10847088dcb0702352c38a85af07a616942ce82650b96114c97483830d863a1a974c6330d5d172e21592e880db52c4863901905661c546b1866710ca418c2e594c10c8a528403687130b4a16ac69c8d470706355ca548d410ac201c4378888f0ca23542a54c7150b5e0f4c2d2859d04ca108432b86c3295618cc31b8d3d1a9a3554a5484531a895286a508d3929760e0c6ab54bb88aa35040388cc31112223c1868535227e3542a50c6450e2a01b60368381071a0a644478e171c360c34a5645cb855e199c4329063297618f432285cb294152eea588d630e2652eca6094b72986195c2ae86f0a987431c80c888f05320c3438994c30de219446c654c38e2a14d422194c2a96f0acca5b54c1855e35722e5c2af0842012c38a87130b3a16ac13294ab0c2e36ec31b827f1bae18a4685822f040605bc2a885caa97752ec21594c0a98752b472754c1855e35cc0388d5ca97f382c0388db6a97b370c0388e3ea9770abc15994b9a96e3572974c2b308aa108438a871304ca194c9748616a96f359c1c18d94a96b194c35054b384064432a58c863295f199c6c254ad8ca21a82a55c7150e26099420f86390c2d52a6311850d090210a2a53c30d0d4140be21087150e26099481786170c7a194c86090a91c65529674691771c5d40be3198637294619148178dd6a94745048c88e8ea943190c3228dbea93f406485d8dd3097e36fa668cd5d1ac642ec668549d9b8e37bc85d8ceaa937187c30e8e34902b1204312881509a95266038811ca18b0ba4862406980d20c4c08e54978e6e1caa7dbc73d07363edaa4ac3e9047d524e32a82b89e7716ec79d8530823b191408e54918e6e523e62f9079080139ee0bf8e7b273152361f38e7ea917044c2689412a9131f8c3f494878f124024405948583664682a41c17f190a4174a3d548180721894217512f8072190c89790c0a8ff03dc2535173806645caa3ec063012122263278888a8f715b42e854798eb63faaa3bcff5052d51d62da8528a8e70fa49ef54718b52166c294532b8b7614a2981d32b254b462c2e7514b87e6452a90fc1b905e9454e64291531fd144961ee85d31092212c42a88a120121fac395871f08021b8c36583950e1936b61cc930299db0e9c9524cbf873e44924e5c5bd1b591f0e1148cec89fb0fa44e543cf831a487a158c04105610d4e1a984fc8107020c65f43bd879e017433c83bd060d0b6603882d88ea71f0c3a947f980e21fe28efc64523bd46be03d91ae90574f4c415535781564d5aa37c3ed2376423c1bb546187b6518297bc22d25ed1e163c285d0a88b10841339444a8db0f8438f546b87be08e2a34d3a51fd5519e90c90b0a8cb42c45914dab87ba36aa956c3a12559518e00e8013021551869ce8238a3c7454c7f550478316478a800d047216132366468ccd07924002a2fd0b114c951769bf8bfe9d83212c2e947938f26174a750c65b0c2d3a7e3c38789200a212c12681430ba504ee09d8e9f1d4205147604de5893e379275ad19f0abd)) (q (ReplayFast.packedGroup 6 0x206c3538d8c903701b474c8ddd08ba228c7018c8319fe206c01c866898771cc403683bf078e13844a5c7350816220a43cc06d077e0f1c70388791c76102c6f183fb87f61384441c733177521e67158e27187e1934265841900da1cc435486a70bc638bc719861b228221941e586ff1c690f2e33586b50fea098413183cb131520c60258e270c3e19342ce85ab082614a4739865f10ca218c83190c70c5201bc68e8d4706ca52ca40dc06500d633ac22e8c4a8e33015490543cb8e320f2c2e647f19d2648e469347719a4648e474747439c7639e48a78e9a895b0f441df84ac8bdf01b42d7859d094a369c25144ad82ba0c1a236c4b519ed0a7e132863918ae372c0368c3b195d0a0644188870e861dc400780e0844f21e435a8d32811b14cc6dd406d99b612b414f8227103611b41328c570c6618dc13d8281011a01b228cc06103da4892046cd85027200e42d7859d011a051409f8519094632b48808ce68a3311446c780390cce219483190c3229e11e4658910119d502366fe8deb08a2199c6f787f110c901b6132846d18ae09fc1408637095a0a7c113881b055a16742d5806d1be6377c6f5883108a214a42f7406d84ca11b462b827f050209ec31b80850cb612b414f881b055a01b40468d85106234e403085190ccd20c6333886b0eca31fc698408d811a337a28fd04d0c5102362ce85ab08a214a42f780391c223a0c735851f011a159a2f7c0390bde386470791b90acd17be917851f83ca4434a5f44ad9ada0a7e14f846d04ca12b2113c81b053e11b41568265044e18dc62b8e0b1c8e379c0a585ef1c42147c33345ef84ca11b4113863718ae0a7c2f78e4b1c8e206c38a883108f2120c34882ff195120c630f8039237210b22f7c46d04ca089c31b8c57099601b4231881b08da0a7c13282270c6e315c6f3814b1c8e0ab470594ab0c7a450428fc86b0eca31fc04a8d4103ca07e40f98e431a2e147c4184227903611b4156806d04ca17bc1138cdb0cb6315ca5586191a8a252c331886510d6418c3b288591c0e378c69e814b18fd252e6f98e2b1a96052c01c848100c2252a6a2c0850cb6490c265846899bf490c2344cdb853e35ca42cc03921ad089e14f846d04ca089c256c63918ae35ca113c8590bde206c23682ad095a18cc140827f1c2638bc6fb8e8f2946052c432886b20c61d94337862918fe025427f8d23044e3532256c8590bde206c14f846d0e2a099462b8e531c42464401c8fb510ca32a483190c308f212b47254c578e2a1c4c2108ea090b30a7c23687150e2609947238e7d0842196c62b45ef90360a7c23682ad0e2a1c4c132863d295617bc42c8e471cfa108462bc6330c2d216623682ad053e206c31e94ab00da09942f7885909961c54389864118ae052c66586330c2e10842314ccb9c263e94747866710ca21ac8318765229e31fc73685231a99315e14f87150b5e0f4c2d2859d04ca379c7008df7084218cc36145ef8bde21667038e2b1bc63884320814b1c72199c435876518fe34f42ae8cde8bdf18f42f78039090210b43fb90630ece21943338e111be6391c0a58085012a07e40f68e6b2486352a40dc06d18ad0a7e036829f18ad154e34d8bfe8a47154c66f42e58cf6000c3fa429f9b0a199c291846d05ca52ac32c829f053a1c543898639083e43846b1864310c6431c624853510d61d94665881b10b23652665c4b51b19206e0328cdb006a332c40d809503ca077c0b794bf08ae346a40dc139027e206c6bf8457040e346a665cccb00de39dc22b8e6699b7024c04881e503e607b409c813f1036332e6a384571a89206e89d81df026205bc665452388da0b94a5586590e2a1c4c31c841f21c20ab470b8e1b0cce218c8638859096a383c22b8e0c85cb019423682ad10360b946ef8e071c32148c13e82771132146601c886510d6418c3b290c3012211e409c8145027e32848808cda85cb206c32182e500721d246b38c4124aa07cc28c4d678c3e00e4291836d22621d2401c864303e630d428cc89910ca218c83190c70cde430c62484eb0a3211ac8f845238c6e1c4c37084ff1132413433742e5903638d417281e503f207cc0f68e271a2634f4291883085cb206c71a864300ca359c1728c489acf20043ff876710d6024c66c9141006a32947178d1318730db414842e58a6a206c71a846d00ca30e469e8cdf1c7221647138d67194a199c4358765012600d4689836d05c9359e8d98cd899bf1c4c32c86f0987314ec0378e270dea38e240dcd6d08da0ab466f864300ca106401c87490cde430c283917110c621ac8638765189248940488fb91ace11b41568d63091b07b40a2813f187211ac30e86cb10361f6c3eb875710062124407871d091a173c93786e30d6a19ac38487430e7602f44ef4cdf8c3a45ba430c055243911b66ae806d18ae11b480c94b08cdf187c8ac44ad85fe1a42236cd85296e11b4256866f10c112b601c8d5088db36142568de90cde11b46c7466f80c652dc6c284ad1ac621ac3b2917310c6431c44790bb0aea0c347198cdf194a030c337838d1a7a01ec3ef8e21111241cc29a813922ae024401a8d128fbf1c54a5a466f9c661c54a568e3888db36142568de910ca418ca4d864504be105c8ac8d491b0a12b46b18de910d61d9401c947d029621948318063218645cc2ba830f111e19ec23687df0cdd) (q (ReplayFast.packedGroup 6 0x1bac444420d853208340218179044a17bc036859d0b560fec31b85310a3e190c3f7915f1cc91fbe86b904d1131147e72f8e830902144c5de43fb8532189433c820d008608941fd86430cc64354432850f0a26418c35990d71cb61bfc73243fb8532189433c820d008608942f7844100da1c541e88713077e397c2408983085a118c3f787f3009621dc14682d722c23a048708307298a47dc6e54299841a089403683bf078e0a6472f864321aa143c2898e5b1cca1c0c37f881a879739b46d389a485330a6410682250bde16241e583fb0a3e39f4441c06d1b4e32d228fc06d09062ef42898e8287f708341e58e491132147c43c43cb80da0efc1e387030dfe0f2c724888307f63a42441c06d077e0f1c6d383fb198d0f2e03683bf078e0fec744420d80da0f2c91c85ab0b3a08342c4852890f301b47478da7198120c633d8ffa841b08341128d78905300fc678481b9cd20fee20582898b1e18a2106c3cb041a206a108c4b51d19083e25a8cbc841b1204241820d00da0154112844108be118c1078211051242f40d58d3f105232846478381096a0fec64c88a3197920a60368da702ae12dc6794289890612040368055051202e403983fb1b4e36221fdc4b7190d0a26036923900aa16741fd860310860a32108c05500da167414481ad035e210c69f420d80da0894220871906ca18cc1448cb908be118c108820d01ea06b240dc3cb044a17bc220806d0b3a2ef414c881b06ca08442318289035a210c106481b87960a6411285ef00da48e402a8441175a16042c78593177e2f04562873329062c64231858f1782260c1fd84d114b10fee1df859d013a50e407182448533089414c43cb844a17bc220806d1a36206c1fd83cb177a20a468e84610a1a104c694482980da2eb4382858f073618a469643fb844a346c27f83fb1a41206e0368481090612b66918da719150fee32183fb1f6a322a1fdc61f00da369c6918481235a45021e5c2250bde346c1fd83cb1a3a01b425686ff1a4239246458da70d6512b6112844100da0efc1e68373051e012c23143fb80da0efc1e68633202a348c2408bac879708942b582998882117a112c06d0e2608942b58d850c860f2c31b923927421b841b38d6d0c3e43048c788631a1e40648638edd1a060fec695919f1a1601c414c8889061a14d489f869b1a4d0fee2b5844108321c5438985a50b561b8c29c83830abe26244c38d0b21c2349c34a901e8797361432182250ad611042ce85ab0a52526c1fd8e350cca218c80c90c71dba34f41e585111a2612b423243cb8ad616ac2ce852900da0efc1e68465009612b440d83d1078e0f2c8e5815b19a10fee112856b0b5616742948d850c861104036882908ca012c1fd883122e22194431918f20c6431c2b38edd007e340c645815d239520c632188309053361411287490ad616ac2ce85290c8620a4286850f18fa34a425690c11aaa218c8638edc90533614a4d82250ad616ac2ce8529088201b41df83cd08ca20a4256881a9063463c69448298c8615ac22085a50b5615845e185390a7614dc6aa8c372322219438890630e6210a423587d7271d206e1b98bae8deb0d9c9d086e0895b01d4025806d077e167410193f9217a057412243fb80da1c641b2820d0c6612b414443cb80ee472c0ad82a91ba90b960f891cc844b35fc2c786f507960fec36587091b0a1874172806d077e0f1c40d82251296387240dc58f0dea11741e5806d077e0f1c4a58c828c531cd444142258c86199443190c710ca418c435806d077e0f1c112894b1c7508960328765083214643148039186e148c11246f588ba0fec6c2861d07960b9437c8c431c72386c64088990a7f2194431886b20c6431c3b2862887f70f2c17283fb0a7e363a314c6430072456428c8c49085a13ac23588288a7f0b9429f461980ca00d40f980928a7f1bd46ca43fb80da0efc1e38e0f1cee39cc3798e791bde102c1fd43cb85ca365437e84411cd6190c7138e6b0c3e01b42ce85ab09ca119420985291ce6083440d8d1c841b012c1b2820d1a7e06ba172c44107960b94735883108c90b961e5864d083201b4381845d10f214fc6388c7d0c3e197c432886320c6431c314806f189e314438c821110c213fc172453f879621e4326806d0a7e1c6410886191b0a197c432886320c6431c8ac806f09fe2184698453f879621e438184e10a7e3a0c8e78d208f03005c00981de8a7f00e40328703072a1934265806d0c3e197c432886310d6418c8638765085a01bc624846b0a7e48940488c3b0c5230d43ed878103f930ee62087db1092173c4bec0bd176521e63818e350e0a38ec38b8e2f0d4a1c94719481ba09e18a2172c61f00da17f4319923b05ca31f47478dd722b2413467d42e58c3e1ad432f886520c619bc217842905ca31d2246c7171d110f2e6bf8d8510f2187c32684cb083201b4860886510c6418c86383cb187a117463280391892430c29f846b0fb621242e786e51876387435486a70bc6384c70b898b0cd61fd21e5c64d21820e0c435876510361c946cd864d218221ac3b2838310361c9422e84cb083201b435485e3091a4304432861f00da30cc63a83cb0dfe31f2246c64d218221ac3b28863218e2194831861f0832019401c912f189219bc861809103e614fc37286950fea1cf44c5897d26061234448481b9876) (ReplayFast.packedGroup 6 0xa2413287130e2a056c210808d1d1a194c30b86371d1e083471780391cfa001c03688a31bee33cc0a5805f01221d843b2906310d6453c6728e6d1f4a1bf4665408d811a0a26144815b0842083400384cb0bde01b438982651b4e18cc14c92db18ae194c1e58483196a32f464e8c990c3e19221e5c26502b618cc62b820d1c560f2c6f18dbb00c621ba144c15b000e132c2f7806d07a20f1c13282891c5e0f2c319869318ae378c19783fb1b750a260ad8421041a001c26585ef0e26099401c82891cfa18cc14c92db1106315c6f9863d0ca6372c740840b862a1dc2144c20d007202240ad8007099611a430f90c30fee418c3b38865051245d424642898c3e0a249288dce8513056c106826518ae18dc7478ce51f4a1bf429187f11c2508360ad800700da0834205828918ea31a46d3848d188e18fc7da428985120f2c6c4848d8842001c03687150e2609946d386330c2e18f43298fb519790f2e21087150e2609947178e330c66194c30b4289800e132c2f7806d04ca0a247178da70c660a646528c571bc60b5c6dd8149062a4362144c63f000e01b430f84550cbe21948319061079620d41448879247212b21e5c06d0b5e16942ce85ab07950a2631f80070c3e197c432906320c201e40258421099617bc03682650ace00041448da70c66315c64e91a919310a261df859d19720a2425c8cf2881708342108007099617bc036871507a21c4c1e382651cfa38ac6d38633196a315c30b8df30906372c3298e81065e0fee18a8ba4841b08346c28d6d00da14cc00384810cf2108426585ef00da1c54389859d0b56099435786530c2e18dc1fd8dd708aa371c294850d17790fee32286530c361c54331886520c6435c00094a702390836106800700da31c463c8c690c360fec8a0886520c6435c000853318ba047418687de87f731c4322864118ba320404290888513055c06190ef017200bc0c48fec841b19e4046c6932782001e1068d79011a001c3f98e46800f02341068e47011a001c71580391af201b414485331c2237cc7408dcb0c960c54449845103f239aa144cd79011a37cc0038e811c560fec37a8e831b96018c44787ad08a251da003c08d1af2001c21087150e26099432986170c6e1a9c2468e82811b35e4003820d0e2a186c04682891c4238cc229865318d21a8418685190dea36ea144c08d1af20a24205447b80ea3a52205c20d1ae601b438a871304ca10842298c790ca6185c31b84e10d4e320c2288c7d0b3a16ac294872518dd0a260468d79000e083423d8e4f05120fec72987170d4e3962144c20d01121194727806d077e0f1c353840b0512396223dc08d1af2001c30d806d08f60fec3a18e930a66374c322855908a239c23a1c7150ca61a8418686f51aba1466031811c88f735e4228808d1af201b43a186450c8246dc831866710d61d9423d8e0f1b8e39dc28c919f1a8d1d0e003874320c621948a047438842001c30d806d0e2a1c4c1df83c704ca198c435876508f639c432986170c6e1a9c270894b0e8511ee01c914f106a11ec639881b1b1d02360468d62903701b413286372472214223dc06d1c0e383c70c88352472343a1fdc06d0e2618dc91c83fa811b35e40ad84531af2056c31f80070c3601b423d8c690cc6218c80c808d062a15d223dc47b22ee219c3e4886520c635e40ad863f000e1a4c30d806d0b3a16ac214948121aa147c627923910361144294481b8cf21a0c22886ad09c20d043989125178911ee8bb886520c635e40ad806d08f6114463788350a1a313c91c8c7c8a3f0c3418a88c718b911ee0368d79000e45dc43387c910ca418c01c90c30a3e04fc23d8679041a206a428cc571a15206e34986ad0e6213842618759109e174c4be451f8d061a6c1a1415b841a35ca003c20d0a3e3884725806d1b4e32a47238de70d4a393c0038c6d28520b5c319804b051e0efc1e3917710ce1f241538ce300e6056c35480b91cb213849808628800f01b46d38ca91c8e379c0a2800722ee1a9472747efa1b651f2003c61f00da369c654803f10ca21ac831876f0eca1fbc2178cd901220b5c27f81e5000e018406f8d41046205fc4c88d168a3f01b438a871304ca108428f8e2b1cfa369c3198cb518ae185c6f9803f1b9618f43298e81062a1dc43f9c45318e11dc60a2806323f9147e210806d0e2a1c4c2ce85ab04ca147c32986170c6618dc3538e2f1d1e3a4422884e11cda14a4392c50d0e662f12381d11d0acd147e3b8851f0e063a3426c82988e0718fc8bb886520c61fbc381803908a631d2381c7ef00da1c9414686371d1e159c38147f18a323532392c04b08a21c923f7c06d25f60a6401888508ee309947178e331bc618cc62b8dbb10de018c2298c688a3f099428f94a50c66315c817451f884201b438a85af07a616942ce82650a3e37dc6d38633193a315c361803f1b6a1aa422887071aa21c3a28fc86520c601b428f8e8d1b4e32f401f84511ce220d42b387f08e4b01b47368c75106a15643b8451f8c7e108438a85af0e260f4c2d2859d04ca147c32b86c325b618dc747845318ea1564381c4511cd9147e43387c910c6406416b86f50a3e376c7d283150d520d0439a8e9c8deb01b4299451f8a3e1aa46e78453062a15d463a451f9aba0c542ba872508a6320a1fdc7030de90a6638a944a841b08346b64225a18e)))) (q (q (ReplayFast.packedGroup 6 0x397c005808d041e38340ad8e5b000e52ac03681872472346c0fb82891cc6194c32a86511c7e52f43a58e668513002c0368187000e391465786930dba41ac91841878016023400394ab0c7a39948c8808d0016001ca55815b1cb6399430e81871cc6219444286d10d6a399c32b86591c7e370c9b68dea841f056c046800b1cb601b40038e45295618e4657859d0b560d9c38c8e650a5a346c91885111cbe187483581878ca619543288e3f297a061c733400b80da001c722800b0dba083a005c06d000e056c00586390e3216742d5852d041d002e003800b041f1364918400b82b6001ca5584ff08b2112c0058c651c22383c70c8e0b0c3a01940c38e1b0ca2196470b8db710de377a005c0072956083c32c865108b2002c87f8c708017001c22c94ab041e1964328844b00da39141df83cd06e6067c144866710c640640058dbf1c9e1eac6f3400b87a20f1c1978d63000e52ac31e886300ca21ac3b2901902b601b4a4f800b1ba645cc8ae400b911e371c0fc800a851331b46308c7918ba01c4437420f800e01b472290a502b7056c0468d7882b7115c00341478a6a04e48d7408d800e051c22d820f02b6023403680071c8a0a2436e87110b56167449294ab0cb2194432b84cb195e199c43190191ac6330c835873d0e7632cc2668bb5072e2b12144c20f011a0fec003422587c640dc528420f811a051c003863900da16742d58413079502360368007195e18e420f87150e2648c4046820da1c24782046c007246201b465791e1000e48c40a3845b011a01b4657820d0d1e39b2106c0070c72051c22d94ab0ca248c4046806d195e0834107822524721c64386420d800e051c227845b29561944918815b011a18f40368caf07a20efc10684130e1e4a4c39d8a5b09a22f12107c007028e48c4046806d195e144410784130d1e384c6e783831f4908963478d22841b0834107c68f1d1d083630e865f0d1e218c7258dcf1f4a431c0389148830f1ad48a490e90da1056e0a3808d000e01b431c8caf0b3a16ac22d8e7d02b6104c38c852d0d1e48c20adc147000e18dc72394ab0c72107c38a87131c22061c6e590e102b5061e1c184b51d0e19447404147800e0834112820f044a01b40038639030e1c647228367041a0234a55863d195e0b5c20f87150e260a247258e531a2e369c30e80351952051c6f382990cc236fc43390e10f92393c1a182a7061a4bfc671428984ca001c31c8c571aba001c11282650c72315c0a385a5083e167438a85af07a61b0c046806308da48b2112c06d000e08340468caf05ae52ac63a8c6d1b4e194c6238c6118e231e40a4851f21b1061e10680070c72107c38a85af07a616942ce8265030e31b46328c570d8631741c18c80830f083400394ab030e196c6b94187841a001c0c3820f853e391a0c3c147041a023400394ab0c7a01b41078da7030e32a46f38e0b1b7e00cc3b88383062a395c3288e4e830f051c00394ab0c7a01b465782d70c72107c38a85af07a616942ce82650d86194c2468225030e377c70b840b1b6d061e0c38db50cce219c43587c90eca0d1c1cb8cd8830f018c1c18e01030e3a5a107c06d000e32bc16b94ab1c9637dc6e7865300c6061c746420d841e051c0328007041a1c5420f87130c724384046806d02b612d47468da7246a32f2108cde50d5d083e38a8007083e1c4c31c8559041b001c1068441011a132c0368caf1cfa1a3c144420d841a12b4046806d00ca46cc0a380910066083c6d38210828f0234036814b028e37dc6d38c9c841b023400394ab00da194410680650a46373c6da8da7029608949164523800e52ac328808d08da358c0a591b328f911b6003863900da00d41128da71f4a348c1c187191c250896003863900da00cca5d87190919083600394ab0ca21a4c20c808d0c7a01b47228caf05ae18e463a8c3318c231746408da704be311c1c1814918ca0d9c38c8c7d189e1ad4672861d0b96219418788850fea1b4428584af10822062046c4cb000e52ac33c820d08da02346368007295608342368c710c3618f422085ef18ba148c32886631902089443145ef841a11b40038639083e1c543898559a1c212b2236c06d000e32bc33c83d1077e0c1ca55863708da19542ac85ef19c6391c6f38dbf0c3601a22f7c46d00da001c657867907a20efc18385592956194432a863d096e335c67e8cef00e2186c33188632032431c22d9149293911b60368007195e19e41e883bf060e17bc236855980da001c7228059083e0f342d582650ab117be31b85ef1c9d18de22780068bdf19e40368007195e0f441df8307000e113c0368e4500b2107c1e685ab04ca12e4671855980e6055c06190e70172427c8ce90af02ed11b625b846c8a4731b4256c4b518f10fee03690a51c89083633c820d07f5123664c8cc5070632821fdc4cb000e52ac04680890996119a1e5c7190a59083600394ab041a194432a86790b1248c4859870529710a263ba9230841b132ca19415b896a3a02046c6530d5d001e00384cb041a02240ad808d0cb6021483a858108d10236046815b041a001c144861b0796378c6dd80630a3221c418687df1c650f2e003808d041a0a2442c906310ca33ec6ae42899c5637cc6e580390c4a12040a587ef085902361068007051238bc73e80390c3e02346e78df7053319140a58d56811b) (q (ReplayFast.packedGroup 6 0x140628f8558884b16fc08084aa829f17844f287390842107c22f806d8996449200dc01b07961774491401b874214040168023032e085c0f185010742109462d85250bc61b2c66e85e70112006c99386030bba0a3462281971e6e0f041f692fd1fda03342cb900d021e01b4427877b13062304269814e80db107c2e885d300da1e8c2698a028bcf065ca1d45258bc214942ac45e38a024bac44e880b0bba2624a3d89848a0314041e585e1128627942ac83a10a4b02cca2c45018a0217744bd450187ba0f2c1d0850125d61b2c29284010a731f844508ff9292d14961ee83cb0a024bac36585dd0742180c00d8923032e4c9c95c828d12923cdc6228c6b13062304424852389a6174a280c895113e1fac20088a10842109463594970dc6157c893859720422472243c1b503ce096c087814e8467121c2898232882b14942e640298a7217844ff8523126a16fc4f588d109a616f44f88597083e11ac20a8501047a00a42e78f0b1ee635ec2848848805323442f089ff0842008c20f8425005215cc2b6806d121227dca11855f12ba04bc37981130e663bb220ac5e113fe148c49a85bd13e2165c2108425082a15cc2b6890913ee508c2b0855f12ba06d437187330495105629189350b7a16fc4f585e113fe11ac4f888af0b9e212c402881f2012178c20a84870e661c6a20ac421082a107c7ea84890a2a3f44321867f0cf613b474245e38bc227fc29189350b9e212c40288490b7e27ac23585bd13e222bc2108415083e1b3c36685e31faa12247e886431062197a2f1c5071af61f6a280c41f19221084280808908c9140629189350b7e27ac23585e113fe134c2de89f10bc6053c3bb87790ef61f6c402884f091614042e745e38b2e043c08a8113137a138c4ae45238bc227fc39985228bc31cec27085ea8bbf1b8438845db87e649022ecc3f1112d175e31390c48b970ba424d45a587ea4cfa2c3c5971fd9147e210841f0b2602cc23244e387ea403226bc4b51f4d12b68008cce891b0984131876a88db0f947db43cda58629421e5c46d0796148c256848d14260f342ac84e309ae284c1188421005a006c20f84610166245c0d5817f1e31138e2568523091a11b411884d709c63c242c98e3c89c7284c0bf8593122d135e29185cb091b11b426b848d1aee35e42ec8f8e89af135c210841f09c6117a26bc4d7095a0f2c2368231003600a4082851f0b0e0f342d245879f1217847cd451f803608c401484d7020a0f2c23685d70a3e0f343ca85870bb6235c6bf8d7d205a17146d189608bb70f2c110848708fa294444a889d0eb63214284c5090fb5175e00d82310052135c08284ad08da169650188db01ae13847634587884610944d28ed50bb63b62256c5a50b0e12b22d2c5230ab2162429cc421083e139422f452388da174c29c8523083e212c3c49009199a2944066867909b2129a29cc3cb0a72212c3c49009199a121c528453988da174a291c46d0ba60f2c20f884b0a3e14e450143cb8b4a11b41e583e3005a008c00d841f0052175c29185391096174c2728a0911d211ac3d080d724e9148e2eb85230b4a11b41e583e31426280c2e9884b09ca1e243d088da8bbb108420f80b708c9175e26c85a48a47169426c84ff0bba11b41e582310442107c2e085d70ba6212442587892012321466691a114a2142c28887db08fe148c7138e25205917762d2846d0442108c20f85970bae174c424884b0f1240246428ccd2342294406686790956177428585110fb611fc2918421083e3f647e884bb0d4e3f5a2eec423083e11b42cb85d70ba6212c8048a510cf21e2466680cd095614e42d28a0301ae139446d45d78b4a11b41e585cb89ca156229cc5890a7114b6210841f27150f2e29683cb083e176c2f08d6d1ad640b22d2c46d0a5b107c7b844d789ae1692236c3e30a5a11b42e5856b0b02163c2c98589142e245c50984eb0bad17662ef85d92059175e9cc817f0f16208428b45cb8a5a15ac2e5853f2195172e296856b2196132c20f8789199a03348048a510cf2129c29685230bb916d61f2840e8a4732242c9890c88db14b429184cb0b6a172c23685d710964024528841f0f1233340668679094e17762c48a028baf15ac2e845cb8a5a132c2c385a5140511b65098a0d0b7611b22dac5230a5a15ac26583e30462180c210802d0036107c27f851f109616d42c985d1035628342ac891702724e640bf8791113e294433c91e5102a011423180b5051a3c022dac58f0a5916962db846c8ab323a405e89e48a7f0f8c3c4900926aa333229cc789201236bc642452d89963852291c48309020f4a28fc7892012321428991a0895b107c21285b5095a14ac287c6cb02f2481a256c41f084a51d2246c5e31b32178c2eb85dd1b3640b2236c423083e4d0c252840b8cf20fee06683d3a45229421e6c50d0a1e481a1e5c41f1ef90e0e2d493a686cf011c73042a78c3e14fa14fc641231d0a2686391aa841f0fa493d420d8b8a179a0c3cf591d6e04fc773415b8c4a20a2046c08d1e4214f47c2408d8a7614e4794406d80da3c1c2868f0e80db14442878f78801712dc775400784ca1c4c38a806d000e107c657863929560234005820f1c1a056c27f92311bd6397c106841f0e2a16bc1e985a50b3a370c0c386c30706399a0c3cdc3297a0e0c4378e670ca2398a0adc00b011a) (ReplayFast.packedGroup 6 0x185437081af13b2180c4ea843f0d221a0c2898f0c99e70e9c9384c81874e320215ac0b1056933be9da922a99d749c44bc46f58ade1bd2673c17f1259338e17389968577099c13282bb123d337e47f8397139d336e00c802b04d609941b8836f0dba06aa0a1cf451dbe050c7a3413592ea04e49ea81351289335e66b8f3f05ce3d7266bc2ed05d63cca668c33318660cb2665c4cd1491331e05e8a5e998b0ccc9e98c4099870074009810492e725cc7f44cb9855e4daa3d0c01d002632e20a7c14f0f4104f61ed88a5115622b43c4879b0fd608e4126813d080506ee0dd857105e933061fa812704a532f639c8da099731714625812304a932d68069387186d32c627d81d50ac532b6012801f18c132a62b885d0994b12bc25a87d7114a1c9a650c3dd258e100a64ec3db01aa494ca354c998e6e253a64bc3a1042d179e1ed85e7219132463c490091ed5323e0bc87891909322e34d905092f71cd44bd4c87867e0a5a641c78920123214814871e990302c410e42f985f20bf41ea4c7f815a0284017404f8186013c00d4c7da01a31e61db8244932b0b2c4ca904898eb19c4348466980be19a235fc6710ca6185a28ec6bf0a3a1b82639c4a719563ce2638c8a511561e243cd824d002332140088ccc98df13ac2a44c6d82b2440200dc01b202131a600d914a98cb006ca274c61803650e262ec01b28dd315e00d908e98ab006c82f4c51803642ba627c01b2375313600d8d369897006c8ce4c4780364f8a621c01b27cd1fb600d87ec9883006c7934c3f80364152169c01b05a530f600d90ec9877006c9244c378036325a415c01b105530d600d8c549867006c6fa479f80361e7a5e2c01b25b52ebe00d8d06958f006c6924a1780364d22509c01b20f91a2e00d868a941b006c83f4a0980364b3a501c01b1a0127fe00d90e48c2f006c30b402f803600ba4fbc621006e47ac928428185021b424f8c14b245d27ae9ac889493cb0e5c6fd49d394c2044c5b046258c8646f2174c625008a0ba48eb49a1808a471a4c7c4d10ba525ee6e090070dbd257600d83070606030c840493587920eec1b7490980b232bc8f391d491ef006c073942c91e7006c077901c91a33c7c75981e71e0922ce45988d1178a15c45e148d18ae615bc5e348b3958e2b2c2b68ac8912f51046158c2d0ade2bda289cf750a263e8a420c19725a1206e0bc8fea902b4a2480190b48a5b12f47d9442590aa1fac211c3dd18d6100220fc33f2235008e41088068037006c01143cb8ada2692036d1031091016e49c85cc8053174c93388488047008c890852c8047225c01180290ad601b4420402980460f2c4bd8909126a15c42b989f713e24d944e9402392f622cc2e888491142008c014858112f6016a011c97b1166174442488a10046016e93c89f6804725ec2e8884b201220144249005079624d401188d10846107c479805b1342206c4a5867913d61364a1b405b845240b44bd83ef084a27ac02d8815019a263a479c97b0b8e368c4ae48b3804623cc01688b291e723cc47b8903867e1eb247bc02d11ed23ce62f88550fd6240c2f188f29207212c804878b07ba4bac39086cb0cf21ff448149bd98be41e486449239f86212a48ec12711830fd483d488389721e12428c69b0f0910861fa927683b7171c271402d8f16317a011c89712f6108420f891d00461394231802d0d3623044de402d90a2108420f8f831eee3e2c7ce89231c923b2a011c4e5110625ec4ae890910a21084016802303b627dc0dd8c4c9183049c46049a58dd6253a48ec733123a212c804885107ba1c8433c84e50d5d247639985d30ba2132c42048c1923a21444604991896a3e324c3c10f130d263e33c8ce086373bcc18d8fcc93130fc482449879e9638b2296c7330a59261607a830093071394358497b8e7a17b439e897b082125f60dc879292f70e6c4bd4961a012252e39990b092930f7c9cc49438e7a1c3a27ec73d09f9248e0ab891c918323047c584bf1dc9247642888c1096a12dc77449178eaa1c82486c2ed05ce3f22474c73d1e79236e23588d78d36045494348c78e7a1ab240ac3d11029230642884211efe3b8c25c8f8280b7008c02d902d077e0f44457c007060117862c885e090a3214444bd1210a59224e39e820e911f02c49ec48598e6e4142428c73310b22142441c5811c2921e60d7824690df1cc435948598e66132c349905084eb0ba413a48518d2621043c244e3824e138a420c56b1c2920d639890b290631c8495d88949037206c390482991424b7a40dc3dd07c2268240cc78928d5205600383028fef05fc11a47f387be0bac11c47f1800e0f441df83028fdf0f0415447df83e63bfa3d6c3dd215519061f786408f573ebc2e747a3895e1f5a3c5c8550fd6178a3bbc73925d5141e28387da8e9713342e9474389ca02cc0b247258b2e14c238bd0051b051bd60df8e7a8d8742d4235811b099a405a330c1d90ac9192e36e858d1ac9192607a81628c8303d481c44258846107c34784248c6f1cc4940455987ca0e6c9b7452d8ab21394296898e8c4f16fc07b82468c0716fc988401b8b26006a2f7c0b30439179e81a90248bc70f748f645dd899a4a52292c3f325e5147e13b83748a0341742ea414fa4de41943c3401b829e0f2c00d92a10052274c8108934829f17843998500803717840a7801b0e72))) (q (ReplayFast.packedGroup 6 0x149239fc22b1a1918ae30d91608c27018c8b9447b809211ea24ec5c719610f4600b8cac875708144304237878608da14ac3e31ed5097e12f829486c322e461a43418fd21d4a18bc3ab09390c4e0cd939485770fb4632403d807a4992158c58d124909ae0038360846f0f4461e41c583323cda0a7c2cb1b51050e9568caf0c95040639f8f3c804f03e494240218562053c01083e7284209a41328301020203d496b89b504ce009c1f993d502861a8c4c389d482873d3c1898eec820304041f392a10736336a080c26904ca0f9c18080cd284219e41e9892c80430ac41348265004250847fe83ef11d500860a782b1004219e413482650202261415d83d3019a0c041f588ea820319e40a183dd0e4204044ba4143867a22f41ee8721020349c444f83951b61008633c814f0562071406683d3020224c44f380f50041009e33c805d2076099c6ae8d9b062a1a8c1354021804223344dc80270262099c11b89fb09c2050c18983151dda1a8c774423789a6414418a831706361aa477741c5856209a413282368203033408083d31261053e0a782b104ce09a413281c5068226244d683e70bb21fc418086a313b10d061328269130a340c498895904ce099415ad3b5114a1e5469241c5829e0ac41348265038a08c467b82b50f22227c52886791ffa273a15ac26904ca33340668237a062273a0e2c2b104ce09a40108265038a26244d683e70bb21fc418090e719ee1a8c79e41c5829e0c34158826704d200841328027119a24c41f79421060204044f383410f92219c11b81c50d460cc419783f5025d08de1338269004224fc35290e707ea0cba0e2c26704ca133c7f18fc724b63ce20a7c2b104d209940a782b50c26071415d83ef28420c0433c80cd02024fbc44d88090cf20e5493888bd1b6626020e2c2b5003209a41328027046208dc1f581c51ff9184e3158231056a00641348265004e23241db8612919318ac11882b5061a099c134832f119209943478305019a5182464c26513620c1435186a51f423d0c7678f8f029231ea315c2bb07de508433c83dd26a50ad61348265130a0aec469826504d226141fc8cdf072a0fac66d414f8562053c31588d3072a0ad446448d387b60994677462b84ca09a44c2862a829f234c13382652242053c34789950d2633cc45e898d09a221620a7c2650c560f6c133826913620c141808679076e0cbc1968693021e053c671c3950449053e93888bd029e2602469c3dd07de508433c88d324324fba469c8d30cf24d4a469c67911a636ac45248d3872a099c134872d0d260cbc1fa88d2930b0fbc4c242b1856225c23d2c7a5080126761338269065e409c19642b1825a0ac44ce4cd7849a0c5c39649d984ce3d3c1328f4302b2055c7c78ebb1f4200dc310829893ab3ba418a8ede935b0fc467e49a187b6491a4cbc737215924fe352833091d708dc4e748e58e6649e2469d271128908de469912105762784472873907b634a4200822528c21b2c3f18679019a1e247f5817911d62754218823691d70f6c13284ad19de265a469c8d30576344c47589d891ff1f8c2f148eb87b6522420088e5872a33aa469c7391a2509ae134826b1b1636341ea48c992f225c41f588c384d609941b8850f06dd0b7e11087e10fc61f543c482df28d50aee31588eb0576448449f8739116b0e5c2f18cf90fc219e4450872d09ca19b23d2c7e1200a228469242bb8c5622d41ee82bb072a448449f86158e72185215dc01900420aec93880b88f1f343c201462b99e6247a302c3dd206e1c7a289c67927dd0e3633c9420856333cc00c802705ce18149388103073e144c1c682b1132e0cfc464451384ca3d0c7b28ce31d9d0ac61588f60871b1c0493842b185ce00ac00c81a91e06339c27f899704ca3ccc6af8d1d0c560ac447f892d0f4a21fc368934b0d723d7466b82e10f1e3332173c2e7073e49c2173c267004200ac1328d1d22420b9c28985bd0c0a49c44618f651e8a3d8479986fb0c563d8c7ad8ce510ca26847a9838d27023c743fc8f54918749c41ca89ad1186239467c86790d06346c46949ad867e26b430acd0f08011816133826526f1144e89092710c0a1c1428988ff132e27844ec833f0ae63d62302cf65132e0cfc289c51311910b9e93886050c2a1b8427f801904ca009c3808cf51a56041c1734d2b89fe10c413382651e863d3c7d091df1ef933d61338265057233d40ae80f728561aca67ac6050c2a1b8427f826505cf458c2938f431d9e3d947be82e719e934a681184009a4f0f6c9ce939a9a4b40ac1264d23880251843f087e9019a4014405824d0ba6043c690c4cb02c1340e133826907ea340a68ec3d9132d346e6858589086251c268bc5730ba1343e3f4880b131d339e47f8ce713b104b696b812c92a71ccca3648fb8d36046c97a412d92a61cf46898d070e6604b494d83f107e6008401581d911f60cee0dc8f2a825b344c3998d0f0e5a1a4c096431b8d260c6c18b83151de104b639e8d0707e20fcc1338021004e265c4c188c9025a0cec18d4d0f92a61cf4455879b1a1d254e68383f312a5344e89089e09a1f4a6c85b88fe9a1713646e84d078e7a4a5c20883e5074625e2681c1270659340626f816699ff0e8c9384cfd84d209ac1f39421288e0f5267bc3e7003209a413280270c270714a104513932e184c30280190056) (q (ReplayFast.packedGroup 6 0x126424a888d2179020e03d80350c720d947b186131d9a020c21884991a0a3e340f2926a8107099401a807b06ca0a447d2861b1ec601a4775804f1e5233ec43190c70c8a48c42908f99136a3b74174407b9ec63db4044803501063b3403d8f4d057a19144fb86131e821d9491c808a80f700cc0388f8500ca497c7a0805900fa02047758f2903da01ea041c035027e020c038c08500e104fe0448f6d1e9a0af44fb8f4104ca48e47d4861d070201a4794804f1dd5020e7c28f6d0106016403e80811dd63ca409f81ed03ce081c7cc40839f0a3db413380831f4e022415f88a31dd604fc25b81e71f1a115c7cc40599ec601c47c280650c86099c01a8639011a3db402c8ecd006605143b180911f4a1d9443591911f520a2c347833480b33e14321808900b23ca40f682071f32119c24c82e509fe48c2103c643006a115c4c48f8d1f4a18449354059806a015c0b7804f005e3bac09f81e71f32148410380592461079e7c28643011200d42b581f908ce025424c87650516022e43591911f51020e321803501163e640fc90a910c621ac86387651dba12fc66c8f2901063baa046c2ad0e31022e22b899080e301c47b14083809e3b32038c44b1f1a01c42268f990cb627c4133803500ae07e40f78f6d1e5205bc65d802f0556421c620934480e3112c7c6844d1f32196c01a80711eda3d8c4f881ef1e5232ec04182ab24c24032038c44b1f1a11347cc81f913e23d8a02fc03d1e8101663e190bc806b3d8c7cf805f1dd601c47a0803501163e1402c853508b23e340f3808d1e9a228c26b41e7855e3d34046d13d1111016601a845b01163e1401a80711e8218e402c805f1dd63e7c0f39231011a0acc1578f6d1e9a0e043338f2905b2218a046cf9f1f0a3e643218f11061e3ca40468edd03d61ffc43591911f52104c10b8ac8861f0a3c14680731b26365418791cb07d6099438686d506ba47843478baf1bf204c41289452861f3e6405989b11165079e7cf803508b23e340458f851f32190c02f8eeb00e23d0431c805909fe079c1598413051a3ea416b861d0cbe21944318867110a431c3e486d11dba1ae435b8f29239604e46c890d9068e0c341ee8dd51e9a0c3c257919883cf13fc7cf8f990c863db417286671e52218c0f382d9816a0abc05b91af1e99079e852828e8117113c01acf111d7200d404581e71f0a112c75c8f4d00c60b647cf41e79d72022c7a680631f3e3c4401a81e705b33e340a5922c83cf079c78880351f3e115c6a98f9883cf3e7c02f8eeb00e23d04788803501163d340f38fa70c361a947d241e78c8a018c02c831510e21dc430d8ecd1f4a127c17f8c6c81173e7c788803503ce3e9430d82d91f4e18fc0458f850ec60194331814b10d63e343b2845722fe3e62045cf9f05b23e9c31f81e71f4a186c0388f411e22112c3318f8d10d61d9404542d983ce3e947cf80711e82017c7758f1111460ab47b681f305d2190c308861883cf01c47a0805f1dd63e7c78881e71f4e228c1568f6d03e61a9416c41e79f3e46cc0388f411e22022c7c6844b08ae3e147cc806522fd022e0a584b5012a3e140f9921b1ed901c602f8eeb1f3e3c4402080370c423d340388eb90bae3e9431881e710ca4254919808b1d9a0b5c029849f18da31d47c689d51f4d079e01b8f4d03ce3e7a2ebc0371e9a3e7c02085d7212a21940f3d1bd0c7e49847d340719f3e01c484a8865089e18947c24071a466022c2eb8ecd05ae3e9424f912c80bf079c0388f411f3e3c44020805f0cd2497c31687610eca3b347d2909510d618c424f808b05ae31d49108fa68c5b01c47a08f110082175c3d387650cd101c67888071006a079a038c07103cf3ae42278f85096e11647c640719f3e3c4409f807b03e6079c7b68f2900e23d3485d87af0eca51f2038c2ad243602043a78f850caa01c203dc07b05d33e1422582d993e23e3203dc13f0ec612fc25b807a851321dc4434071897e3e9a01ecf63006f00dc75c803d1f0a01c42278f7a80e30a240388f8c85130a2477580371d7231647cf91db1d990a267968f9e80e300dc75c803d08a63e1201bcf9f00e23dec316803700c619141748871053201ee7d28fa70d4a3e32038c037007a3e147cf862108960a647c6403d80e23e7c31082891d7200dc14c803d00f63e32144cf9f0c9e27647c688131f3e01ee76686210c9e01c46c889fb1d7200dc5d29019108e15d4775830d02b2030c098807b1e520a2416c8092974b18848a249fb8c4246d44f3d01923ee42ec77549d98c9e12dc7758f9f0c424464409886323ee3b324eac63f04ce052c25a92170cc63e14030886b1e521d9402780951e2207d48c385511f3126e63218899231e218c78890c708f63b7479449b583ea07bc788804f1e51087e341821e93631374889499584aa094c2cb8c78931314846f24987845a28241de4959860a24fe72284a6926305e4a3c889c90fb1ce44988ac526fe2efc49f887d16320f6c90c858d27de19e44ac840118d62eb43c3864b255a08e465780cd23ce20545d2495989e61f843f18ca70b2e324249fc6dd175924c690f81bb177e2eb49b28b19125b0f6c492840103e207dc8f18fe8924b0f6c3f087e3200a1e247f481eb2049243680492ea91a73c5c0f38ebe919b243476948c989be51fa430c5bb1a151d4e2b68c6e85f3001c17c452587ca) (ReplayFast.packedGroup 6 0xf7420187e104ca3ccc7b28d5f00820064134802b011a1f5416182e112ea3d741fa86a31989023603d88bd04ce01c44bf808b00c23d147b2838906f6000437d8f5080f7022c038897f008209a4132808d123e26144b8807b22361f8c80490b113021ec41f68978811b022c038897f008209948908083131a25c403d911b1e6601143f182ed1031022e038897f0e7244844c6407180820fcc6834061867e0082020c94504d20994890898d008225fc096807105ae0f9c06683030cf2018401083d31ac6247c4d680f5026a22f2020c22304ce09941ee8739010625c4020891f01163ccc7a28ca108060b843f087e30ed640141c38fe881171ce41ee833f067222f44ba899d076e1ec44c092191295010639c808312e20f741338041067225d43d2899d072a0edc461897880831ce41ee82651e664b2c20190ab248e0b7ca448925008205ac3bf408387ba099416b80211942100c33c87e328424ed41f7891e80f725c44bf943f067222f4681897480e309a41329165025901a61f687b080cb1ccc9bd406389a6265a030c7331319017e06a8ece80b3171426e85e4808b1ce4650403d84f6342201cc3dd13c900de2998eb4806b1ac433886b280170a0c62b400382d2019c3a040019ec6000c7a680011d7200d47bd8039001621ac3b286691dd601f401e8f8d08c611a40a5865b006d00f60018f4d00023ae401a8f7b0072002c43587650cd23bac03e8f9f10ca418c8618479212a099c6c98d95007a056c2e58ecd1e82030c0ac90e700a204c41fa8c4121de041c19283ef07aa05cc0b880438b0e095a01ec4cb00063d340008eb9006a3dec01c800b10d61d943348eeb00fa3e7c4329063218619bc43190c704ce187c6c88fa509ca1a947d3863f007a3e142288f99229e334c7d48f110c5e010c0a28ecd21ce013c3a240438016219483180351ef63e7c30f8cd31e22000475c803910d61d943348eeb212a000c7a68267012a484c4da8f6d1d9a02348f98f40807b00e40328c49012212ec2758145241d00de048806120ea1544794400b8cce3e7a001c0351ef63e7c30f925100023ae401a8f7b00723e7c30f82991f1a000c7c284511f3200dc7a0826500c6218c43590190eca42ec91286131dd626d4766400380023ae40318f9f0c8a00d47bd80391b2211043a484650006218c43594a9054e406486387651e523db485d8c490122082c0a38eea800701647cf40019f3e00d47bd80031e9a493c0008f8d08a63e147cf80031e9a19147b180351ef6218c00589e7007e3b32000c0011f4a3d8c0018f4d006e3d0402582651f3e191401a8f7b1f6a017c7968ecd1f0a3bac0ab80c305220bfc03c912d222a128415d40019f3e000c7a686451ec600d47bd861f0cc601a443288631dd6418c039815b1d9a47dc0ab80c31f0a114c7c690d70002456c08e40039ec63e7c01a8f7b00ee000c31e86431f0a114c7c6803d1f4a120413a8f41055e1d3a01ecf9f0006190c7c284531f1a11547cc863f1f4e00d47bd86710cce2194831909520c23b3401e8f41008a332424d856708f20b5c7d4862f0d2100f61578da68007000c01a8f7b1f3e187c33191f908f2002c7c684811f6a3e94766803d08aa3e1425b8eeb237e44b417f8f40807b00d47bd8f9f0006187c331800b1f1a219483190951f321c0c7d4803d04e63d02005c0351ef63e7c30f886520c610bc27f8863218e11742298f991f0a1c0c6698edd1f523c4479482030a9e05bc3d48f4080073e7c01a8f7b007e01147668f41055e369c7d2800309023e3422e845302ba3e644dc8f84800700d47bd8f9f0c3e00fc76680451e820abc6d38fa50cc6219483180431e2248e47d48003082e10a42868d491f3219ac22a845d1f4e3e147c688a30015017e7cf8645006a3dec30f911910c63ed44f38ecc80b300d49278f7a807b00d47bd842d19a612042418f111f4a30e476640359f3e01c47a080591d7211647c6845b1f32017c7c28643006a01ec43190c71dba12dc7948eeb007a3d34133804f1ec6204c766407b80e23d04310805f22323e12038c0591d7200d40388fa90a4e0a2c19a836d24723fcc05b81ac80e3017c7c2864300b23ae422d8f9900e23ca476e87ff10d64642038c0591d7211647c6805f1f0a01d40388f4d055e1d3c32a84d680e3016475c803502de080c0388fa90c3a01d402f87f91f0901c629387a880bf01642278eb880b33e7c01a805f1e9a01c47c2864300f60a2c7d4808308ae3e6402c8f410b4e45c40fc81ef10c63db479490c7010223848ab4059806a01ec04184571f32017c7a680711f0a190c31c8059011a48c40408f6d09fe0b94794408380f6017c7a68071011200d47c68467010614849188f4080f7017c7a680711f0a01ec7c680831e82016403e800a8107017c7a680711f0a268c7b1407b806a115c24c84971f323b347d2807b1e8218340f281ef01163ca203dc4950932115c219843100be3d34044803500ae0164046801f0102086c44681aa80bf00d4322807b00be1d843af9095218e020c218813f08ae112c24c84971f323e147668fa51dba09c479483ab1e8104fe041843100be1d7c80c8575061a01ec044803500ae04fc7a0836519563d8c7f992c1217606c4a0191931dd504fe02f876510d6496a041c05f0eca21ac01a828b29423ea202fc08300bd022e0b780570862)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1d7a011c417083a106c0bc8199032e198c32a83fd019a08f401187ab1402134c2458803100a1f6c42582230b9a1d244b247ab80460fe43f64023a242284450584cf0045198e0cb912113c606640cb89d702f2105c20e841908361eac4f787390cc63eca3d5c417083a145c40f884b0e66173426988ca87fb065c32a83fd13ad19560cb88ca87fb065c89089e320ae165c0cc841d0836134c1fe86550f4b088c3d546558caa25921fec3f304ae08149264259838a113412c859f2106090c99183b9076e03bc07187a5019a448420b841d08360ff4505896d135e088c34187db1006123a1fec0cd083a106c3d782230b9e1f6c40183fc8f4b0f3c3bf820b04a5096622681c504b21e940c4819502f2105c20e841b0ff2145c40e8823104a202440c80cd01ea20344af87451299203607a80e3019a44843bf820b234a1ebc1fe880d141520660cb912113c6065c0c4819508321d4c0da895510271dfc4ca47f9a242284439987628f4b44843fc8a0b12da204c07780e3101a1e944fe4813a2424bf44f1480da242105c20d80cd01de038c07a820b135e330434189c9091e34d499047f98ff2107420c87af25fa08fc1f7880d104e15240da806512a9203680489d713a2266439c90b08f5f033407780e301ea149c1058cc10f5e27a43ffc7390ec71bac3b147af882e1ebc4cf89930e72211493f92888f5f105c20d87ae8a4f105c20d895b129a257c39c85268ff3105c20d9495019a03bc07180f50f4a25344af87af8d06123c404889b12951e96105806087fb105c20d899f0e8a27a20e2c44d224216fc0e292ef01ee4084301934d03121afc4f183fd12a91afe12283b70efe094c63e81cf0d7e082a3bfc123023e00ba1fec5cf13a1071622687a70f5e0ff40e245cf8e721dfa1fec223083610743eb884b0b9e132c1fe41c58f5e07142cf87a70ffe1e944ad894d07ba1fe23d2c1990f491ffe0cc88bb0f4b090c9a687a48f5f1ebc8e188ca8f5f1ebc8e189da8ff31ce419f90aa8f5f1e9c2df8ff323861ebc3f6c417083a27448d381790a2e134495247af8e72317c42a89990fd6107a12cc41d083209623d4c33f24da446a3d3d1212386278a3d2d323077203ac1e7820b005e0edc2c689c104a51e861fa817104a516de81089e28a9f105c20e841b0b6d11362a788ed2242245420e8419083611343718547104e1f5c11188f10f421cc439c8f3d120d1e863ab884d2242174448a444d883210743758547104e105c20d87d71caa38dc2268e748eff107420d877184463eca2a7c1bf0a9d1d8e20e84190a8e1d5c98a476187ba523a3afc06112c91d263988f3c8a9f105c20c86630a9d1d16341848e8d7f168c1c445d78246175a155c3e907e60aaa345c66f11cd19c61f689e28cdf448405e89e28cd319a420e841b0e663eca334c4170832198e6bd8d6f089a35a2030c3f300c2469a32fc7370801195620b841d292a05e4399851723161732327c4190836134408a85cf101a130a011c417083a106c01145b1836a043c2d84645883a106c3ed420d8e76083231cc7d70f2a360a316c1b909b9008e24580230a2d189639686198972093230bc41708364b0c85846138b724c3a308c0cd091518364af8c9f1215153e20e84190a9d17968e18545121d175e08f81070c0509660e48d8304b215222e5c4dd0a7b14f43954567883a106c2b34501822614022dbd1f10a2d169e98c94348b0f107420d927d24f115d63c4911e875710c41d586cb1ae251c433c83fb2171159e93e92888a9f101c41385488a4f42c4341852191362024247450d8d961c8433c8d7080b316dc02c45018832106c845824c89bb088c20e841b0b2a1e747f444d7867a48da25fc937278a24ea257c0b30431128605a877c8937171c953427b84f60afa24bccc714ae0cdc5d14495a0b61dda241c17104b5120619b8adc85ef37140d283ed27a20bdc1b74457a00a228466b445184ee4af2216c7330a45104e84e86dd028e1ff2203c41b083a1f5a1fec4310b1616ec0cc89cb226a13dc07582d908d10eae2dd9207234205e444e937522690e3626c846887130a647dd80ca870f3b5c466438183120a621b0c739240d0d1e17182dd233608e219bc4d119150cd664485730a010c563479052861f0f644cb42f985a2032a0d4c02f035206bc07493de85db0fbc12242e987820cda173c12706610b963758c98841b164410642e182ae388a00cc019130d013e00c804e85bf00643d042d9803231fa15dc0190d7d0aae00c8cb4854f00644ae4299803223ca145c01911ed006e00c801a84eb0064634427380320aea138c01918b909a600c8c5084cf0064627426580323132105c0191895081e00c8c4683cf006462141ad80321fb20b8c0191881057600c8c3a82b7006461b415980320d820a3c0191789051600c8bae827f006456341358032285a096c0191425047600c868a820f0064506409180322822046c0190c2d00be00c802e81170be414640838cf219b203dc19f0b1601c643085a927b5019611f8241076e01862cb82568043460c1fe40198032008493883a719fe4484032839f072a273c17389e119f20fbc1c640218032099c1328061025a0b5c83b80211eca341c20382b680c30064938839f11d5010605a816680574ed44254019811601c44bf8019010625c200cc07112fe022c03d88bd00c2) (ReplayFast.packedGroup 6 0x122c4cf43bf8ae2242c2b887330ad60efc483844b899a44921dfc73d1b2e161a10fc00d0ae215b41df85270bca105c10f8d690862276a10fc21f11950efe399800d0aa215c420b844b077e03dc21888bb1ad2087a2a8c41d0836088c93e85ca8a4f1ec41db80f70332243c2eb84db0f7242e20ccc60301ee16fc0cc444b877e4c8c4784199a69a062435f408f882e107420d84891012226c2f48720801b1ccc20e841b001a27d404788df0896066482c84171ad21264293444b801a27d404788df082e107420c841b140e134c21688490fb635bc6b4844b1ae9023e399841908364bbc50384cd0e96212442588a120ca402494484c30982252c4e2810f0d2643ec4d4400d8aa200342b98a0f0a8a2772006c91111be1ccc059800d07ba107420d87db0fae225445287210e5a1394041400d801a00142f985f118a6023c4368d808aa3105c20c821f1ade35a4225852789a235d228cc4d322490efe4b4856d12c9087e399841d083606663ed8849131d003e0078733004615ac10f81d1267e4d0403283b707ea14841df807f0262030c1228599224e1b8c39588ab101606621dfc733083a106420d85650dc61cac4528d6f0fad0e6606182151382011c017421f83ca1ccc2b58551077e065c82391c325fa033428c8399042e08740da81d3008e00bc07484dd082e22ec306894d09a6087a28cd0210b2e166482385190e66107420d82230fae22943ca8c9a8a334bf406691c3032e149c1d080e905b208721dfc51907d21ccc1df8849033306642e945518ad614749508518877f107420d88a10fb6088c1df45198a321ccc20e841b0fb61f5c44a88a513a2255497594970a2e1b2c295c6e3072a425a28ec197208e4bf414c81d30132085228cc22312a901960329341032a06243bf40c98d364542007c0230ad6003c2b980c90a3218b44b245198ae6146447489ee8a331ccc20b841d0be2106420d83970bc61f8445087cf0fb60ecc6b78d69089e360462992890a3207bc1c740c98e66107420d80c904461f6c3eb8849114a1e5428dc6250ba50efe94489510e7a49ea064c54512aa03162e3854509e616f411480c920163fb429582410db20edc1df84390a3a095c06281348193171c279819103460f1c0648135005e111c24d43c78b8e13cc2de822904aa403463e8135078e45ea007c7330046169c48585b1001e23d4245c6830c2d003e01185b10b4e242c2a888b10e66105c0078005083a17cc20c841b05ae0fbca0280f5047e243c0bc85cf10062074245851b01be1dbc43284e52322059c7e9844f1fb5173e20e841b11421f6c11188f103b64a2447e45b18b4e133448545a78aa222c43d883ed120115462b58733083a106c26885d310921f6c6cb873d224a241a011c669004513f61f792a280cb074499f934100ca0f041db81231fda502c14c43fd8b021c3212cc4df02c1066626888ca80470964011819883fb448406680f50aa20ff20ccd121142a06640fe84fd12da4a8431689148a9f1cf483744fd872a13f20fed121142a06644fe81fd12da278c1cb8521122907f68908a15033207f444a83dd0e6a088c890841d102a27242a78a0b125642c4390879d135e19e46d1864111cd153e89087a7072e24520fec73518d5066689081fd13fa06644b685178446107420d87350b4d07f6890819912da088c20b841d083607f44f180bd11ce4bbca4a8a0b019a03d43ed89af10061d120fed121033225b40bc81fd142209d60d289e283fb088c2a74199a242171c13a8179033227f464f83f30556245412b8a11036a145c3c181fc833309d40bc85c722421cd41ee84010fc21f8c3f288a1103e112428b8a11033224540fe81b50afa49cc89b4517882e107428b4275a24209d44fe873507ba10044f187e307da02f468a9009047e239c2df872101ea282c2a8c683135d09d62e384170832176c1f994950186095c13a80531ee615447b744c9809e095a203c407101e13222a4c73927dd14860e88585032e325a28ac4fb03aa063c8d1444d8e7224ca12cd12112821ccc8908941004624f420e841b04b2113428a87711235145645b89330832106c2e383f3201a076c08781c51251113612c893322422504011841d08363ecc2e883af1092212c3c2894f20ca1f3c80486930dc61c7c365844d0c9e24a2226c93d0446246c1d983f30b8e44844a084d100c2043c12d8331036a0a4c1c783950e7a1c2212cd1211282173c48d8023127a107420d8c991f661d8412c839711d909660e883851a5d071634d928910221322030c4190836130a011c763004644843998940804711340e28259004601842678521119e235439c84cd082e106c2e69295109614544624521882e106c3ff89e909a61ccc2e692951096267c28ac80507de4c2424544cfa2421a2a1fec417083614849f740618046448420b841b292a033403088e714160ff4267848a87fb44842cf8a11082e107440188071142208428a86cb13c636b4398927880c3008ca4a80cd0b3e105c20d83fd00c22354266848b100a4652030c54909a2107420d80610f4a257a030d1a70b2e106420d806107e616c48064549a92a033420b841d0832106c269848b1006201c40288250fb620844258753044614542e681b50d961cc40308dad12a90ff60668417083a106420d88d91402134c2458803104a1f6c2a48223036a)) (q (ReplayFast.packedGroup 6 0x1064540438b9476137454483db0446133c80288a124320e2c52883470fa9106620c8a5c89bb28ec1f883e31da229ac9e184cf8f0e2254264c7f314a106460c893da8837106c54044af8e7a3d9220dc41b095e2a5c98b8a2708da00e454444af88da2a2444882970fc2126e80288a10c49106e51d841b14d6126c2368a8889370f7c111911b19421f841a3848ba00a22841c587d4889b1cf4544441d87562a4a20dc3eb08da2a241ed9329080510661f582cb04ee40cc2058d08829b51840a6944c882f0fbc13b8d0905964dcc8198197073a0dd41b783c1069e0d443179371186620aa203c5bb051610f489a428190921d2a11dc7871092225466693550ba5087e13b92e683fb1cf48b5416f81620582011c58b095d003636e93c6800b107420d800d268e22940b7872b0dc608843ec889d25b20012007c84b0e950016011800d083a106c0b782211f6600142b5873d0e0d0016011816f001a107420d93471096174c1108fb3001e0014483821f195227d44e886dd278e13344f44005804605bc006841d08364d1c42585d304421f6444e81fd0f221f8c2fc85f7000a17cc2f885f507b65134201814923421c849aa81b30fe60a02007c02302de003420e841b268e212c2e981fd0f221f8c11d840707b65134201800f0292105c45d400f8046107420d800d268e2294a4b816f07b6003a20bc41d0836008c0069347114a05bc3f183db0806525c110840103fa1e44a26837f128e25543ee92e705b609dc4a64407804605bc006841d08364d1c42585d30f2a2294312895a8477008c0b7800d083a106c9a3884b04423ecc2b581fd0f221f8c11d898f119e0f6c2008feb0b0e0e540bc88df117e0744842423b82de003411085670b0e08ec4dd81db13e908ee006802302de088420e841b1f6615ac0fe8791268e1f8c1ed84011fd60e540bc85ee83fb0034110841d083616520b7c7330045023e37786ed0119008e890816f001a088420e841b0fb222ac39680230d362722011d12103fa25b420d841d001a08843ed8787011e282c01189fd07b608e406689e3017a239c09384df02c507f6890802313fa05bc0068221083610743ec88ab0e5616543ce87db0fc2071686483851fd1023e0b79121001a008c4fe83db0442107420d87db0f0e225439090b10cf226bc0e2896d011e08e44e480cd23ce278a0e2d121004627f4006841b083a08843ed8787219e239c44a816f216226bc3ec88ab0e5a1a4c2b3891d139105be89080230915023e0069121004627f41ed8221083a106c3ed87d90b2a1f84455879d19ae100a011d121011e44840b78a1522420034110841d083616543ce897712da0fcc89089e3001a08841f28023081d05be89084cf001a088420e841b0b2a05bc3ce90b712d905be890800d0442106420d85db03b6043c4e4869b080d023e950891480471cc42c3400d88361074890800d011e25b411180230c722852011c00d2242008c0fe891502de023c4b681c50e7a27f20fed121001a278c890800d1282008c2b5851d017a239a0b7d121001a07f448a9121001a023c4b68223004615ac20e841b02de1f5c44a88a5253627f41ee87350e3e1cac4f186cb0dc60e8438541fd801a4484047896d0046278c0e2928113f9071620d841d04461f5c3ca8fe903e2145a0b7c2230c89023e890800d128207f40478671047d023e890800d02de27f44a081fd011e284401181c5076e0f0c12285970b361cd44f18197031e068448a844d0ade094450a80cb02690716890800d128207f44f183ed031e06841228597201a08ec3bf88e682df0034890894103fa0fcca4a90570b2e403412b816f0e924484006894113c606840e241fda24200340478a111282008c20b823d03fa27f42478a150ade16dc48a448f87e6171c26485da83fb0034890894104761cd447380f703fa282a226c1c504a9105e890800d1282105c50585bf0899105e00691211282033420b89af01ea08ec4734417a242105c20d8683091e202444d90b10e62278c292848b8e6a27f2226cd1513c5023e890800d128216f404791a713fa08ec47382410c06282c39a81fc84eb136c745423b801a19ba0e2d1210832106c0878171038a27220d1c23b03460f1c027815b00fe126a047d121001a09d44a040618b8e04d412d400d801a018422680610e624a6c04742078dba14ba030c00d00c2133449b808f09a222dc05980230ad60e3421984cb08ce122c49e84dd0d96248405983a7212e4f6410386ed20e2051435744dd801a01842668937011e134445b80b3004615ac2658467254224cc245893d12424f6483883dd25d648642d2891a897f1c3c10390b289170034011856b0ada24ec086c4310719018600683bf127a174c424906500c2043c450808f001a107420d92890fb624a4111810d12350efe03685d2811f003447680230ae224f42b983bf116e122c2668733001a023c33c84e50d661abc39e869310b224ca245c93b09e6008c2b584bf0dba24ba1dfc00d004623b42b8893d077e246c2e387330836134446b892907ea122c42490651b4a0182245c733131d0efe2688500843f27bc2b9890681fb03ac07e802e801f107420d82230fb613743f0838508010036011800f001a15b410f83bf140215144eb43bf8e66003410f83bf0ada15ac26692a1224a122a293c4e502cd122e4f789e92106) (q (ReplayFast.packedGroup 6 0x163118004885b102482e842c8a571ccc4c788491096215445090090fd61ddc36594970a56197a305c3f505960fbc3e680430f4205c4105860b2019010e0e5818900850e4e1c988a68fbb19e493147cd87de4ffa002c00522c11ebe39c83dd0f1d1d161f487448ebf0f9c3a2c3a521c518e63a2875282bb30b431c868b00e20574399875f29162e223afc73309a21ebc5f193370ebd1ebe36c8c1282bb18e40ae868a8f57174c82d90b082bb30b40388c2502ba2e2426987330ba62124933807082bb1ccc291884b0f12402420490b1168e2f8c0ae8c128f4f162c1d547a58f1232323c1d2a10d151d7e5a391c318250b26164875e8c731a2c950863918591d2631186d18da221fc3a447718d0a001643b875e80070014001476f800a31c2008c00500211d1e002874684bf001412f4763800a407a3a8c0050ea11d0600287408ebf001441d4753800a20fa3a6c0050fe91d26002883c8e8b00143a6470b8e6a1912376d28917a11b661fa822b0d1e0fac16588b923ce387c3f880ff028a482466246bf83723b6a345d121044d19c622f86571bb1195680486cb0e35089e0388227095d193ea198daa8c4b10c42c4838c867716246b842278c4a0cec03882270c9e2bd42e78ae309a219541878ad68cab17ec576464f8caa1ce432780708cab089c312833b00e218e432a8be30bf6304a326c6990e4e193426045fb85960fbc1fa822b1172387c9b981450666331409581290bf64822337c0cd1d8919a60b893e88cab1ccc1f0898f1096402439086791102309426889ab20a118e63348070861f0cfc18745fb8b3a09ca113c62500e2089c57a8aa90e72327456b85fb15c6263c4258e7f07d62bb22fdc73907ba0cf426b8dc10f5a265c57d87e3291215ac26590090a1a2bfa113c62500e218e43998655044e193c399898f0bf6212a113c73305ae19a433783e326161eb414b9247008a48dc2b987e103ee188c450915122c2089ca4b466f867a2e9c5fb8277276a22943f1884b292e432462f8d170dc60e542b590a5181119a6399833717fd198e265850c8cab1ccc3278b468c731ccc31c93390e662f8c327c78b131d18e63998b4716520f7419f8e41061e4b2c8558ca11696132c365856b0ae619e46b88b4e8c4b189431c4645a7c220449444639895e01c2312c625067623a403884d10e6611b42e9884b0c724cdca468bda8c7311b459f462f8e4218b633c873d2165189619d80710ab22fdc30bc733066d0cee038833b095d183639a89e48bf7484460945f9a71a212228bc78b0ba50a268b082890da10cee038833b0a2e17d6399948a8a1b143438f45178e662e2455d85f516ba145c5878ff3171e17de3c5842c8a2f0f745c082770a2d17d65b585e5867e134418745cf8e72343c6e0433b80e20cec257c0bd18410cee2f280710b9e0cec2578893155112be3998ed115ae4cbc74f84ae8be71cf495445e580e217942e745f19cfe212a2f2c73d2552083c55d8b0f16d61ccc99d933724023f042b5857309961b2c33c942f1ae22e4a2e7c5cf0bca2b8c2f4c733102917962e7833b8e661cf40ee833a8b9f1cf420883a316b9172e45092728b6f1a6c266928a80e3448403845b1899a11ac85a811b0d36405a038ca970e6601c22b7c3a1247d15462dc820c8a2f0e5c67745119cfe23fa226c69b072e4542038c07122422a5a178c17305e110761ec928906723fda038c00500e2237420e8a6b089a2a241ee851114ee053c547874b099a21244258859132e228480486950d321cac3bb93ef0d6a188c2fd87cd068514462ca8516889b107453580711fe62a3c3a5884911424a242a88a76883b140454780710a2229dc1f085511512107433c856f0996169c2b586af0d3e3764218844c883b01c49f7841d113d169e48b80830f0915be03885d310aa10763f585e30839154644980708a230f84944869b114a41443c29009099613342b589530e422a3c36586791ae211365498573083b2a048e18a2685e302040ef407180e229ac51d82f1151e169c3a542f180e229ac51d83e305e22934115868f083a29dc1fa87f1089a174c265906b0d3e1a7454088b9187d11362a8884a80e328ec2568a8f07c61444110844d09961cf45448071099e2284395872d0d261abc33c83d3044a132616d837f0fa911362888a3b0992113229fc14506651446288853f0b61154673f83eb150114fe2a88a89147615bc547853f114a1f8c425872b2192174437183950ad61c3a2d8ca3b0ba6169e4258a5d276a09dc5404595899a161e34d88588adf14442b3c68f2165154628882f122d62932288ca6b147612b454783df083a29dc2a88a890992132c2b3807194764c2c4d080450f5a14440bc86790ad601c45494567899e20a435844c987be265c2e9884b0f124024264455188da2a02297c4cb0a4b15ac1d5441d94764a2434d88a5115641443c287892012202c265856b234206cc20e45179fe62a3a280d0b120b61d2a26ecf350e41122e19c913285e30bc440a8a768837088c24544178e7a250c359903d0d6219440a342f18836105c53582f115011066371838b8d961c32178c38b14ba11b454483ed07c209241cf89e52432289c8589317032e2a3c54b929f0b7e1ddc12386cb19ba0f041e48351028a0bc220bc41b150211b454483dd07162794513841714b90e2e51d838b14d6) (ReplayFast.packedGroup 6 0x30442418da316f5120e4448063167213442e9884910961e244028235181e402419b8bf10b8e32245288c85199a2b9c33c8179019a074426c90390fb20ee49828482846b088406b846b046a1424422488989a22222458d3c70a1e4f72444c58122490a562e9884b291640243c48b09085a0a542dd8b84887715f47e2857d0dde10ea403c5c704aa40340ea81d7076e0f0c807860e8ff318242fe86ef0dc21c1a3f6cc23085a2d123ecc0ff244e25623c1c22d2625183e45d80ed005d15be1ce8d1087330fbc2fb89ff032a091a02ac307060a01544ff435986b21c321aac60f06aa1a821adc2771ff90c6640a8a748593212442a8c6b0fd6197a0d1cc5f0346523a128c5f7060d06a62f18a20834731ac42440bf98be21543f5884b20120f7497593ef08021b2c33c87fd04a1018e1f781a30486018c7f982d703520e6453d87830b0215bc52283dd06b648641c286e70dd21ddc9f7865f22a2188c3f0866b200a106c1268261063202fc16447838dc615be4a794971156202c2e988a520121ddc5228223251a12cc3ec850314fd0e660d1858100c63fcc1cc856f25061e0c46681b506b70d6c2258a488adf065c2b783a10b021b8c0479497059e22948049047032e0fbc3bb93ef0d9619e4791830701d220f416c82188733068c2c080631fe61fb437192830f0623340da88b08353068c03183990ff229520d1c1a326ca324c2de858100c63fcc1f7888921ea3fb40d48447100e15940da88b106b6286452488c38bc641e43a548b1948e2a14446c4cd0f25201e37188069113068c2c080c490f32a145388871899a322a403c7ed292e22ac456880b0fd6174c2f1838a8fdb2a1449c874a834716040318ff303465124892838b0ae6158e2668a8c87171334512435f8972174a1adc3dd1fd225cc3ca8309872a40241c5877684a30e5c50d41af915a1fac452900907ba1ddc20086cb072a1c420d1c063034617444248855200a1fac2c081af061229ea0d7c581129e1b8c0d781b51fd228642f18a46835f15944668447100e0bb20d1c1a30b02018c4a785d10dc6212c80481af04a222c453d93ef0cf2222452a430987ba449426585a684a312742e383ef04b6159446685630786111c2fb887927e2091a0d7c581035e09441e1880d270a04d2128c581035e223424e85c707de0d6c12385990b36157c1af8283116e0c220d7c49d0b8e0fbc12d8565266223341e184470bee091c0658266834709442c083ef129e1b8c24e88cf111a08fc0d781a30fd9094612886e3129d094628a85c70b020fbc9c28871119e223412888c3047d233e2b288cd00fe17dc176478387de065c8238782919b16648f448bb917600ba465c475020d2316722846486ef0ddc37b836e91870fbc1148301117f001c9be48bd9272263a184c28307de427422287070db602341678689061122de18083c9287a24d21afc1d7026a27fc065435b8a2a075c44683ef0452068413389ff019616bc1b183d506b60d7c18481e70e19223607488b690f3166427d887889070fd4241435586aa1ca23f6c7ed277a223221dc4f304ca023c21d932a917727fc89448b183ae07544ff88b0916f03ec09a48b183aa0fbc09a81af01d2091c451c59b0195221e1658886911b46340d7488981f609e4182488787de4aba423c0e9107b074c41e4783848e17de074878280c7522c03145198ba61096212884889db00f40a2406389da211c0318ff30bee15142be85188bef3fcc44385f711122e323ffc5730ffd17de7f985f7110f2adc291884b20124fbc3bb8aad0cf21b2c3fe8ab289db211c03184ed0a8a2dea276cff3170a148c42584d312ae2ad45c385730b023e6c7c48d7b1f221a9c3548f951f261a5434c867f19d211ac43287d709da1d3243bc5731f351ffe1cb948e8347015444540638ffe068c7f983ef10ee03ec9c2823f00aa222c031487790ee1ffa031c88711122fd40318c16910f2ba40318ada90ef068c43088771a1e178c19b8ae090ef3fcc430888710ee22263c58d16910f148c42a87eb10c2178c42a87eb1096402444383dd0e3e1c8414b86cb0cf21ff4a0448879b822b6a43bc33715bd1ffe7f983ef10ee03ec9c2823f00aa222c3ff488580e6095243bc8611fe6068c2e387ff0a2a1204438887710ff0cdc5fe487789a215cc436c58110da3e6a438c3c3270e27fa436c5c90b023e243548ffd04ee125a430c5c707ea403412b81d502e1160e2c1928287334d040e885c70f9a1454810819725fa16640748399005e15ac03f8e5d129d211e42388190b0a3fcc5bd85198a322df2031c3dd067a018a423c8190c161fe419b8ba0908313cc2dd82b0907f00bc2c292830df6207241ec1cd005d14a622c852888c3111c230483b823616da411c1cd0312085a40cd385103120762c1881c904327fc1ea481d805e0b6498d4819832e411c97e80e9005e074c408c585192d068e1f785bd0afa0bb40d18fec901b03a4065859b05d9201e0748272900716143e6934103a24e4424e912700fe166401780c305d91ffe607864517e11fe62c281d1074e1fd605b821a8ebb0fbc42046df8eba1b7a3f6c01f002606ba178c2f106591e0e07d802e8e8f00243a3419189ee064209ec735027a1caa295c29b013e4f62257c3a725650576890878300e212bc038815d07ba14ac34547e5828e1ab228fc1970a3d)))) (q (q (ReplayFast.packedGroup 6 0xb3423b435586aa1ab227cc68903ce099438344978e7a007214ac5ad052912560e9821889131e54802878920122124a42422d845a424a240c27721ba40ca18dd07121fa159205cc01d0e7a4aa400e873d0b0202e41cd84171286132c0f386ad0d260c6639990508173007439e8411003a23a4099873d0b024a6c1d182a308ca16f464980b908e2132c18c8733063625f45aa44718eea111422840b989e616048e580b900f215940f386f70a521aca232c581054604cc3fc845109961194399831b12fa2dba232c73306362b6a228c6b1006a1a8218cc73306310c6e18d905086d340f42ef4319957e1b7c556429f860e18cc18042958b561b1c1ea4285805e17dc0654235859a2032070c4f90d8e1ca404640bf8d1e20d2031c44708cd0076399801c80ab11ac422904509110076031801d017e015451a88b100aa007454280e100c628d41f183eb0e96212442588a10f1240249448ccd0e424114538405580aa038405f86dd0afa104c38340bf80aa038484e80bf117205148ff909d1172051416583eb27261ab42c08f7d03ce3e6c7d0870700021c3c14f83691e2502fe00e8063017e28d45388a8703b34a24098c3e3050902fe02a801d017e16040708055003a21fc09881d9082621ea098c877090102fe09981311dd9015602a80e1117202fc279909d0dba15f40a286cf01c202fc02a801d07d6018c11a8295146a2a14007ce7f001d0a562688294846b15f428440bf80aa038445c801d017e018c51a83eb213a051473f884b0ba61d2c265906b150902fe0708055017e22e484e814523c102fe02a82cb01c222e41f5939300c6007484e814509a2160405f91e706b64764661833306620fd43a785330dde15942e981b51092212c3c488050f262c245c38235170902fe3549335028d015600e80e1017e015418c884110f10c6605f80e100aa1b741d084d1212e03fe371945a80ab02fc00e80e10b0a076407f8a71102a015452340ff81c202fc0ec80ff0632104e37188bc86331614823887b250604cc3074285914a521c45541d9803a21e4031801d09a2174c424884b0f12201419b81d8817f0a1407080bf003a003443c4285803a038405f84d10b92174c42488a10afa1cac37188b7092d02fe00e80bf14e251244284209a6b221220eccbfd165e08d45fd40bf8b92007407081d90d1e136426880be8357345c82e8c88817f06ac2e380bf092d07662688063003a08242ea8849109640143c4828503b204c4126428581c200742e3886d078637c2104c7ed0ae612020d5c133035507665c38b09156a1fdc5c241ab9dca04c6089811516e103b62659412803b03b400e8889061a3d9416b90d91f4103b600e80e11172018c444909d028a03b434786d923ce033483584cb0ba6212c3c4944d145604161ee82c881db1604070909d003a22e416583eb01da0e8408281e70d52051c8528130820b03841d0801d117242740a282cb00c6479c1ad91d919860cc43a786ef0d5e1c3426586cb092a174a076c0ed003a038445c909d028a0b2c031810503ce1aa40a381ab214a11142b28467041219720d5c3eb02634e4c99a4105917242740a282cb07d6479c1ad830323b2330c1418331020a1d3c29980250dde1982076c06301c2007445c909d028a0b2c1f585c707ea2184806904905064da48ec83010d52051c029865b08c502fe955835b078637b200ec58103561a3c85980e1035602fc02a904701fe04cc307801d107d015634783a1208e0fac0e8934110224fcc0cd802f01da015205fc1ab01c2003409880e1111206ac34780bf03b20a1436585730ffa286a098c0e103561a3c859868f213a0fac26c8319110a0e342338433088e111404682cf060e04c44034319873e32fc3be8fbf23c10a1618c942683b3509c9758895113e40143f58fe9049a50d40f891c4835706ac070856f1112233a0d7c2850c7506ae0d581af0e0e1c3c36583950c0906be37181ae8357222407081d90dde104c0ec86fb08e2038444483eb00c6114446a8465117634fc009807503563c9450f88151431076644480e103b2233c45bc39f21490766031847101c20fac46a856508ca44ac03a90bd03b222ec1cf92d288e311c437188b7035f06bca4b48b788e2222407086fb08a2233a442c5c71176075c442447180c6222407088b70e0e1c3c36e8470916f171c0708889116e13cc2af84450827104c46748b7893a171c07083eb00c623542b281d708ca22ec1cf8277015e06ac97088b688cb119c23286a924620c1402990f291ab03844449071197e233e52c859514a511c61ca847091770fac05c8e2327f2012445b447188e20f74892822528c243242429489151921ee1d0870f03a24cc4466868f208e03fc26c9283095204c430740ff87d60a0c07f819b116d1f6605b8772826303b409847c587d636723b9c65708cd1b3e347932b23ce1264357450990c210e621c91dc898711143e24483826a4c12070c48301c229ea225c46b099a130a070c48300c628cc070857b1162112c53e44719462165451b40e18906018c519822114fe0b5c284884b0f124024a268feb25d64fbc0c186cf0a161f5c235846f08e203843b9887b0d0914261ed874b0ba629f4265906b0d261cb44528789201206cc9754483911213440318b390ba6212c3c48483116210246074483911213442e98849200a) (q (ReplayFast.packedGroup 6 0x195635383308a47333c5b14281a11a0a0211dc3e304751056399801d001e17cc1a685011605003e23684ad001e2d8c1a6c5f90e95003e1f3800e8697058c0b2804702150c7e08785b685571054393425f8e621bdc361405f89a60e2a00ec7330a46097c32a805f14e6014400e82ab29162dca02fc01d0e7a148c32a805104be2f34539810900be2cc212fc5230caa1e9440a878300a20074155833707c20b0c51b92890d36088445288a911421dac3c490090f82133c1a6834b28d640944a98721063e00ec06886230cfa097a3d2c337035d1e0e19b8a488ebb06e492b86f78d26260a32ac01d0e7a16044c184e50c1e114434986790dde1cb438386551149148e266801d0eba014464587ad0a46212c8048849200a1e94155894b0ded0aae1f483f30b8e4ea4155840522021e0a3d6c7ab14c11e96440842d163d1e0e2ac8257221a08fa3bed05d0e951d7600e84e50eb91db614886ae8ebb1cf47c747538d1a37fa394c3e3160d1bde4e9824d16c11b7e0f4892288e31344238428593fe0a12367c73728b518ce39c92ca811718cc045436b86d622fa363c3eb25a51b161ce875c8d330e9c833451f873a147a17bc3c905ed1986028815c85c301cc170425d8272097231cc3e31921179e39c912486830f641a045df87b634a202dc56d00b511361f19488838b0fd466240db8e66245a062c7390f59007606d873901b6007401c80c4835f014453340c5803a07140d7401d803a036c06281c509a2332c5b983dd0d3610748a88b67072a2d6c2508b7c835f205456f40c581b61ce40e280c501b6007402885de818b071406d801d0e72160436281af0baa031431c41af87ba06bc598869b083a454459283951632128459d41af899614d411081ab089a26fc5f98c03035e2f341cb85e30c0a518467c91510bce1f843f1862305c619f4258869902f61f543eb834d0cc11b162c084cb15be0f7434d9151072a2b1405a82bd20e2119a2efc4d10bbe29ca33ac4d1144918e660b8bf30b4f15cc428457587ba169a28cc3972191036e00e80db099a2fec28bc5e91709036e00e84d108e2036c2ea83a5899a303a06dc01d01b6134423884cb099a2fec3998b4304420f8c34d9289114a22a4098878920121f046119025199a46843908c0f02fa05ec31181af17be0b0c06882eb063b19f43b5831f069a097a0d7c581213a0fac18e8445028e06bc357808d0d2619d439683070aea229218ec4f30b8e4a9c2af81d503ae079c04883a48633097c18f84b906390716266801c81b71334578401d8e660c6464580db038a145c4be8b730ba61eac4258b612012007407a93ef0cf22dbc9558b548a2f146455841c58a2e2ac454f945b0ba6212442a90050fd6071206dcc8b06322b744be8b7081a7468435a8ccd14a2036c069867b0cfe18e2352c5d31092401485b85868cbb42dc57840df8eda037a2c3caf10f562b4219ac5d310961e2419a8b230f562d0a19ac3350cba308a18cc3190e720c6435285870a2e2b7a352c3190d4a165446187ab15991b0619c8cbc8d4b0c64352801d0baa165428b8ada8d6f15cca4845b38f6a16ca352c5350b2a230c54f88f9044211ac42c945b0e961a5434c884910961f6c3c490090d763fac9f792eb02da19fc28586608ce70fac20b465b872a105a2efc41d066e299a24bc33922350c6624b831917f5125e33985df0e66125c3d58a648bbf1ccc2ef865a8ce7196c00e85d5181e1ccc2ef465b8cb60c6429a8bfb136e2cbc23582210e661d2c19a88491096228483287db0f1240243268c85234229440bd86b70c4619ec330c7b50ea519761f18ccf27322f8232dcadd06331a6c18c460f89ca1aca2ffc6790d961ff455645bd826a095a1e3c5bd0b8e0f1c0778c7c8bbf17545f885c70b6e043c12a81d503ae0a6427281628bab171c28a85d501de038c3bf813504a917562e385150342204c09a877f077916ce33f87528b5b105494441a187da068411f4497866e2f2c3d58bfa88e3133454243bda01a0f0c4518c7c8547427436d808c81ff1bec382856480a300740288497255102e602e84710779014600e92a1003a4b5c2d68497017200741f3857d01fe0a8c02840ff803a02e42be83a30e6603fa2d6c49722d600722b3c84b082f40242b340ff882e250c26580fe817302e424b929b003902e600e92d7003a125c84c83f30e66125c05c8a6f0b5a17444248a4508ae16047e545ad81722054a1342b784ee1df42d682b700ee318407484808b5b012449a9368854715f415145ab809a10fa2b3d2b10f49142622285088a531b1441045098dde197227ccb9705960ab414d888b1a1217dc97b814689874444422447785960f9c87d85d90d460ab4181425d80ba0974238c679194511962cb914288230f240bb89fe874b0c1c35782cf29590d5693082bc854f1154a284087888e021a147c9ff054d038615c9493210d02e600e84972552160400e84970822125c00e83e707360e8c1d282a301720384028c40f0786014437784450e0e159432e8c0727061a94238405189f21ab418383030d4201442ff828e81c313cc1f3822b0b8e0fcc07084c309f20d52070c025002e4ef403040b9892e00742b383a507460e6c1f380b90b921fe423285c10456171c1f980e10fe21ab41aa86a10ce61e0a070c6890d1a079c0a380e10e0e1c4c36085b307aa) (ReplayFast.packedGroup 6 0x34e37b878480ab020432a8164801f007402a800f01a62d1c19a85710ba22124425900928ca228409383f525be41ea069c01d01a5037e89d84e50695034e0c085f3068d003e00780d303022f8c3be8cce81a7037c09383f520f61a4c06985710f09034e4f9823b08d613343a588a120ca193426084c510961c9c03587892012034c0bd8c8481bf037c0de8ca91092212c802878912ee50c20dec4ad17c5037e06f81bd1951003e1f8873d001e049c66085ed24f60eec9df435d9c3e0512143ccc1024e0fd48b590410bb241ec23b80810d3e1d3a02ac01d00aa0a1c1ae8b47165e108e2b8885086bb1cf48b58181068f14045944335968e06ec584428783022c3c2d88b3480ab060400e8055050e1cf48b5874b1092212c4508789199e1bb2143c87117fd015602a818180da32a202ac05501bf2e249c6823a80ab1cf411d88291305007602a805f01be2bc439b805500be037c578818101be015402f8af107ba00740ed8ab7059248642e993ef099619e4574909d0d5e1a4c0a29151072a2b1405a8d5a836f06bc1ee921908360d1c52841af8fc2133c88d418180a22894569833f0cea224206fc733050e017c0d7847100be015400e81af036e01445ef81810ba641444258693201251b43658c0f0a2a037c094812b02e2099c5da839f22cd037e06f8bb4836f015402f81b7170906be02f8055003a06bc02a805f036f060432e90051092345c6119365181d06be0ed8b8483030cd439b8335036e01540d78a3700a22c9419f81810f1d06be19a8737036e007402a833503fe0d74430820f18be174c68b856b035e327453e84390ac506be4c781ae86bb0144524933916cd0cd602f81b700a201545428bdf0e664ce45a141b78e6606da0ffc3db125a1744a4786df05e906de00e805500be06dc0ff828787ba0a062f183970fd2454467c880b0d2619e49e085d2841f21543f5851883ff0fd409389f903ae2d0c0d58c230afa07fc2e984cb181e427410786ef0aba1dd422f80b5086e08dc154420fa13a1b742be84f307ea049c4fc81d70b8e22dc2af8707006e0aa422282e705a208dc3518061050e18ea0ffc57d09e6049c1fa89f90b8e2124450872d0e561a4c3718c0f05ce22dc01b41b7916a06dc02a805f16862e1432e86a50f2a06e4265900924ae020c52841b7803a017c0de805f00aa00740db83dd18be07fc4f28b0a83ff24b45be83eb0a2106f62fc854e836f2d0c5c2865d0f2a39fc1f58c0e83030f641ed8b2480bf015400e805f08da2ba202fc05f1126007202fc01d0302076c236805f00aa134453e41818e7a0074236805f00aa060402881090e663b3c7b2814914f90606399801d0e7a11b402a875d16f901be44183ac80bf1ccc00e846d00aa2ba4236873d00be076c02885d3109640245eb90510d260f8426e405f8ba6212480290b716f90156399806f041e017c02a40df873e0a0202ac0550b02179a02ac05500de083c02887ab15a223a43a5884b0f1228742048a9c80df230c03740cf87b2298a037c4cd041e015400e80df0f5601444748a650ba62124427884d20ca1dec22490510d26516c19a8be117aa14541f6806f072a2e6c140817104fa02bc15f406fa13a15cc371899b07ea08ac037808917360e7c2c0935121a60afc707870d06ba0b4a037c5730b8e0fd40ff8201036a06dc0de84870302096c0678751021e2004037844a866b23a4279857d18b62f52140c3f506664d141e4916900c1037e107805101be1eac00e820f08da01442e9884b0f12298c2048b20841f01542e384e3003907061cb86b682db4ccc42a40df8a6a0cd427f846b0e961eac424884b13362c8c45090650f1240249a3905107c61cac3268c850e421aec34a816d0b65015602a80df03822ad439b805501be070455a820f00a228647208aae80831394020420f80aa037c0e0801d041e1404557420f956a133416b83dd027223bc18686cf10b222442e986471096402438f87210d6a19fc33d874d0f8e0d0a0e0c733003a015406f85f3155e1a0c858889b10121cf41078a9901ba338206fc73300aa0a0406f805100be174c212858681bf0a0402a84cd003a174c42488550fd6037c211858681bf174c828945b282621248028fe900ce1e9411888550fd6212c40282d70c8219e42118067027224140e080de8f4b21248028fe9109640243c48647084a2a8c48281c101a51e2e26987aa8503015400e83f10e7a41bc140850107e22a741f193c304750a061f882cb0501148e34f93cc80ab1ccc02a834d0a461fb42e94523869a148c02a8051003a212c80487f90f4a42c43c58b648f4b0fc41f490f109a61e923fcc84b0fef4024a21426d914240147f48d25036a09b23f6c4d319951e963d58b528a0f1a7c35840558e6601543a542a185420cc220ac3ef059603d414f43af8596261202ac78b0e9610541a687a5003a212c80490b116ca0fbc07a90390cf21c8438d83af16f64d945c384cd10962014424846b0a0e01523a0c121024a00ba06fc11719c24afc01f874101bd1ed605a82bc8f5b13342f34555a0d215523d2c7330a4710543d2834d0f5a1d2c424884b11421e2480494970dc6148c8588b028a474e6c667852316d215f445b8b528f5b2d942568b088f4b007420a834d0e96153e425878b161248445bd4415803a0fc42a784148d870fa4a3990f50531))) (q (ReplayFast.packedGroup 6 0xa260989278835306a414484e90b9e2f243308a6f035209543198b2d1fe62fcc26986cf8b26179a319ca6f0cc21ce40a4d2790dd6229436787890292513212ac73904a9173e14481a909d2179453744e98e7213a41d080fb0cc20e842b783eb162649e420b88a489d31ce42e78a6109d2057447288a5114240240d7894b1462470c53944e994c216142908a31044206bc450872d292e1b8c89384e90fb612c42f345cf862205743d7833f24f21bac45286cf129e4024269856d0eee2f348fa8bce8623161426885e6851306a418886610512173c39c86610c660f2c53f463394aa01442c685e7099602dca2a918527b1173e39c833d05ae09561ee88912156134c2b682548513173c18887330cc20f2c0d483a101f60a24319856f14b518ce33092ad04ee29645168485a4f2228411d428983520e8434782890626296c13b835b0f8a4a740c589fe85131a3c03d425587ba100c96580450fc2228414440fb832e4bf468a80fb01d2165c10582551ac2084a144c62325d21cb437282888623173c188880d14c50c462e7873903520c4429083ed02ba090c1ee848506720f2c53444858806440c3f0431183520f749068339145e0884319941f04762284396949706221f5493c837f02ba33e4a308585090a179a319d2890262081c53446158b023d6215bc6dd27750a061cf86cb056d06a60d48281143e18541ee87391092215445087eb11ca100c33094068c2b287c39c898e8a730f7430a428187ba1ce414041a9902620841ca81a9105a18cc06286cb0ad620a429c482d867a474a0d4c7390cc249e437588a5115a4ba480487eb067a06a450d45398e72287429c8dc090530e5439c8539092d20861ee873919f2100433c87e10fd22284405872d138e174a409c7390bc61f8445088128c7316ec31c48138e724a22406c7390839201e26f80f90d1e24fc013410b82ca057c26f810a9003137c07b81628fff137c07b93248ff3139481f47ed89ca4f2a069c3f30e7a103c1dd80d28fcf137c7b4476984461cb441888a505ba1daa2ebc6790ed10f1e2df88428773175c1e34017877205da009c0170026078a3e3c0a9013a00ba3d5c54b105a4f223d2c0f11b991046328808c85070c14183828307860b34105825704a61684091867508211dd69a090470efd09a610585990b2e095c12a83c102461dfc13481768ebb518c085812d1a851d3609093448e7f32ac15f471d86722ea2383c4db2445096605a82588def1874a4c46efa51e22a2376c0b324051b7e09682148cf70b2c33d46d181ea1dfc40981cf050909060ca82408b970744901426d8b9609b233dccc107ea049c0e581cf01a6024433d46c38b1a17ba35bc0b30b265162352c58d074219fe059901a8cf702c40af46758316066c0174263836a4dda130c26104c61f5232ec3e307c22a7217cc68305f242c232dc809257d195688290b085f3367c44d423d8b3608f4133812105f116f62e385bc8c9b043c0b2450fa65250d226ec4dd1b05102e287840b06b517e61f18c828abf49e40ae41a987ba1c8438f86790d961ff40d4450fa556120433c8ce2890309dc81984810a1e24d222bc7870f12115c925418f87da34540c7829904890536890814d25ae2bba0a6caf70bf2157c165814d157a08ac1fa8aef11720fac05e8e1f1452051448e414d8e6a0f7490c93ef0cf22bbc05e91e71452033407a814d1555157e2fc830d15ee2bf456c864d15de02f451487352162157c44a464d95b22bdc57e8abd0c770f6439a94668bf32bdc57e8ae507ba17e431d8ad90e6a2bbc1f580bd145207742ec8aaa83bb17540ee463b8e6a161a2fccaf715ca17e456c8aef017a28a456584a1873e12822fccabd044642d408dc11b0f360d022f9c7351029157e450855e8bdb1f9c39545d98d364a242d9d1510cb622921e2d2f70389006600c801305960f1400c8c95256d05a60899016802305a400845b1872a50d22c3c3391b41157e0ed927916023fbc5714425a4f206fc212416d8e66157c0b6800f003a161c21b83dd0a8a1ffc6174587886e00740078c188ac7229c3ab871c8abf157c007801d03024b5c612455f801e00740c08c1887374a245fd416d87361ce41cd800f003a05b421b8b4a82db0f740b68a0503560e5c2f1860522a208943f086230cd62284a4b85538dce1ba4368454f98be036c42587890fe50e6e399818107350f96168802e87370e6c007801d184a0074007855918310e6e3998181003a003c5a58c250e6600740078b8f0e7a30641f2839b0b6a0f048e490b68a33099c12343d18b2e146468a43bd87da0c841e88c6105321dfc12285970779152e0df86eb0e391466117851189ca05920eec3ef01ea077226ec79b11564f22007c733001d07769c28843047e165c0c7877f03b905b60b68ca8898b0fac16588af0e7d11de2698476890f0f241dd837288ef057421cc6eb0d9d003e461800e886f15c417244258dd6152a007c00f003a0d360c0815c868f4b5493c4335855a34220eec255045e057a02ac3e921c649ec09384e31982165c8d3822f00aa455a069c127277e3302007c01d001e034c0c08893069a2e242718597099a210c3d58be281a7003c00e80d3030207742808be283bb5014a2085530f0906f604e816081a7007439e8f3d03ba3cac0df873d01a61cf42f6857303de3aec04e86c31785) (q (ReplayFast.packedGroup 6 0xf8407c8b22884b01a45a3857105a90c8e0b680692512229480487bd1646254c3658b170b020e7c05a870d0e0e1fec15e42d589d6109202fc05f0b7e469c247824481a31ccc0ba803b01a2156434d9289114a22a4455875910160b5400e8af115ea133423585cd063b4d1c183c53709810b5601d817501a215641f19289114a402438f86cb0e4219e416a8ad10ffa2b0a16ad28911521f0434d82c315860e7c05a8707057a043c1498322838316bc16a40d1844217240b685590d364a243c29051114a22a4450856b0ae6132c3c490090f820eac44b83e3199a3214390871f02fa05ec33c8623060e2f8416184cf01a20c720d4d0090dc905d601d873302ea05b419b81a882eb0cdc94488ab101605d40d4c559144505d62e48ca91a2e089c2ac800d150d00162e8884b20121e1411083e301b61c7c246800480cb188c3b8403b807605d425a8bf3038206a42418b2d00ca0f3c5fb8bc91296149444a4483807605d42418bf70e6e00ec0ba84b5090a2fca25ac03b02ea120c5fb8737035207040cc8b2d02ee12d45e4452591422392241c03b02ea06a40e081d10b0a4d04091831b111e2e820e0c175007606a456d816d09062cb439c84df03822fdc2b88574838305d401d81a907f23fcc0f083b903822fd2241c1a902ea00ec56d816d09be1cdc0d58bf5090615d227ec1ab11622fd21e7c4fd10861f340c4859b0da105d60d4803b02ea0f3c29285950d362eb442c80b1111e132c8c293ca8a4b06a401d81d12682048c2c2831b111e16545d643cf8e7206a40ba8199007605dc1e78b2106720b0c34d9013021e1dd458a43cf807606a40ba817709be0f3c19c8b990a0b02c4973877527b24c94203d2610ed90f3e1ed936082ef137c07c9325100d04b6091811f079e04b4203877e82eb00ec0d4817502ee05b45508ae90e6e16dc944810f114a40248588acf09ca19221a3c961114905de39c8175007606a40bb841d251222ac456880b0fd614141fc83471fe607848f64347967e15c462f417782ee107494488ab10160d1c68b850595423fcc5674347967a3fcc5ec417787720f7434d9151072e2a820bac03b02ea05b42ca8ae882eb1ce401d81750d361e14297885882eb0f6c944869b0c6604c457540838f1240242e7403b807606a4041817502ee09a43528505166a2cc4599856d0e6e0d1a282c7390a0a0e8428686730d4a14343c483db0472402411093ef0a4a12b411d847f263e2f3a292c2891805143645292788a0b30142568bd1043e2e9a0bbc17502ee05b454f8adf0a8a1cdc04b81dd0bba2b320bbc17502da2b7c39b848515c505d62c3801c810700ec0d480830b0e05d40348b350e6e49e4453875700d21bac2b484df0cfe2ccc2b684eb0a8e110405993ca82eb161c1d083db0ad2137c33f873902ea1744425878904723fac0668179264a058c0b3811f024602940178c5704164f3c0bb83b7217d05d639c81750ada2f3c25ac8e5096322840d741758ad630240989497016617bc5d386e30436119c3df92e6810706a4034803b01062a7c0348737072e137c2f183dd0ec21f8c2b58573201214345994083807606a404181748907136c292417589be1ce40ba8575012f025c2b88573181105d639c85250ae903ce8d8819302ea45b204bcae10ada2b8a041c1a90f7a1ce40d4803b09be088404185d101e6194c2e98179012e07dc15b8acd15c206bc28281310fb612c439640978106174c329817907b6100424181f50ae61f8445082b713864544a4b85df19f21a5425c84b50dce188c04b87631dea3a8c2278ef68107212442588a12012020a079c4df0ca605e40794483856e113457040f38246047c35080f30516315c24146a1823e137c2e387a504ae0f0498286a08f4b047c26f81d50d431f1c0b346539fd61e1c3c888a1113e020e9f780830e59194613b80268bb3136c1d5403b8e7200ec0d485d907d60e84428856b0ca20a0c33c89eb27dd194607280f10416085c10d80990ce915a607c83eb0d1e0a0a183d09d01f20fac9498753059e0b34047808d0f8a194c2e383eb060e1e941e18061026a15a427d877e8bb300ec0d485d903ba0c240b6859515490c261ee83eb25260b3c3e286930d421cb43c291510ca222942b583088b670f6c1f587c50d2616cc39647c589be41aa2ecc3db00760fac2ec47bd87d61a3c94987a507860b342de4319823e048c33a837506320a2c0ab81cb04251dd626f92f08dcb1624286403b8e7200ea33fc3a10c964ab42c6901b016232ba2c3c58502d500ee0d4803b0b0e09a681092fd01de038c1344587835200ec2c3841d0cfd1ae60bc86988cff0f7433f8595164919fe428856b25121a6c2ca813122a22f9c1ca867e8b0f06a401d84df07424a2434d88a50f0a40242b587770d96161a0b5c775033605aa2c3c0b32796425c215821a8633137c99293e482d71dd40e880a5042900ee0d4803b07da1ec40b5403b835200ec18c841d153a1a6c3c285710ae62ca40068b26863305b45528587153900ee1ee803b02d705b420e859515a500ee26f803b02d64a2434d81310f0a149456a416b8d3618ca01dc3390586125c4d087e102d6125c19c89a10fc61e24a2680d100761f843de82c304424b2c65087d50c461ae433e8319215918ce3c291510e5a07dca34416b844205ac3ea45cf8fe64fba274c7371939) (ReplayFast.packedGroup 6 0x1b1204bc73316e2025c5fe89270b1a51749b2884109e62cbc5fd8ca70475025e16d8c45165e04c439683eb0742105c3ca884b012d0b6e028945c844f0fac2b38c5e8367016c11381b30b1a192c9568caf116e1b8c12581b5016e4d6a0ddc58d033e0e847f341b3844e016c1838311036606ec9bf8c088377088c16d81bb17a10b6e02d83a105b6068c2b580b328b206dc59a41b38b0a14740d98bcf036e2cca0d9c3dd063e2c7c1649219089a43243bb8c6b0f0e06ca18fc1b7063b02cc3f69071111e2c4a188c05b044e0c1c111831d062205740ddc56d03750c765e785e514e90c46183831d0622298218ec5850bca179c18e8a31026206bc39690050c310c760d183dd07420b2490c85d30eee4fbc26586cb0a0619e466e8349063a19b43b4431d84460a5c3f0900511421f6c12684bd0e59068e1ee81a2860f0c1c05987ed20e2223c5d1431b81b61744424884b08361e241718ccc860f522c53842278076016c5b88b61060e089c5ba8319a55a16343258caf061322dc44780b123024d6a113c03b00b6089c5bb856d05c9089e1ee85850a3a2c141108131089a06bca4b90c922360dfc113430796e2290ca0e87ae85b715b476442278faa0b7416d83d2837713ac1d6852d0f0904b62c2851c80cf0934008c0670022409202dc73300b62b6c01d8b6f025a06ec5fb412d80b604b456d816d044e4bbc27e8b2c844f016c01d81c196de522c537412d80b62fc439c803b00b62dbc5f8803915b50346343808c80b74b5c02d409786be093202dc7330076016c56e8ab1012e2a7c09680d1003a2b7c571823b200a228429e8fe881a32ac4a458a1f0b6606dc56640978076016c55880d115ba04b42a280971562522c50f830907da189c07b84d90b7e15ac1ee822907ee48649f787770cf21b2c46484a9086611cc0e0808f06b104b61ee81a31561034600e937f15c5016e01d80d10072016c0b640d181a205b45b88b05025a15c42b98b7711622dd2096c397137903460b680d10072016e90f81bb0ae6016a068cb71086e178c5bb87e910164d9468b8b7480b72ffc0068bfc80af10c47628d1f1e7500ee01d805701a204b409a92a10e66161c5ff8269165e1bac1d09279114e1d5c02d8bfd0333067c361412d8076015c068812d026b4a845f8412d8ab204b45388bfb074204d407d8198826b29c40968bfb179604d40ccc42d165d04d6538812d17f6134c1f682430a422ff40ae87330ada4a52096c559238629c459783e30e664ce45e586610dd649e4a2d88a50262132c80486e517f90346068855900ae442c5d040d181a2015c01d8bf10e662b740b6812d03022ffa096c73300d22cbc0d588b117f9034602b80d10ab22b6c399812d165a04d40c08bf6826b015c537805126722f22096c0570e662b6c1f4805f0699034602b803b17e22b742e4873301a2060411340d194e201445e5873309a2263ca2d884b0dc640244a986cb17460e7c1fe40578e660c6402b80d1007604b40bb83cf2542303c0cc8b38825b015c950805701a200ec5ea80d100760c6409a8b39025a303c0ccc19918264a2434d846b099a229445493470b5a1d641834199863e4d02096c0d100760c640cc8c13026a2ce41ef82c30442137c34d872d114a1dac1a488a70eae1bac02d8bab18221dd42c6812c833307442c2934102460c6c4478baa826b066460783472511015e399831900ae034439e910b026a2ec494488ab101632a45604135803a137c1f9840f07ae171c2ed8257270e047c0ea81350516059c02684a70cf25004944405781a200ec573816d00ae1ccc34d87850ae2304c7f98b39251206ac45286391821015e399831901a200ec573816d15ce4a2402b88ab1826202c6544057a5121a6c452878920122f5426f8ae703c2254c39086cb0cf2015c59c939928d61e146428c11019a15ac0bc92c480af1ec430188c907721f0c1db80570b790c6601d80d10632120c39983a30639120e068803b22120c62212c581097d0c7619b8a548633185c53d42ab98ae4f3a119cccd14a203343ee4175945a520c52d40d1807603440ba93a304650a0e93086ae84671ccc1198483050615a435282aa85070e8433f9289114e1d5c452900905050aae34d9289114a229c45487570eb21bac02d8c23099a11ac18e82aa85071bac02d8bb717c229448d0894b0cf21b2c18c8c2280b70884275856d084a016a119c7330b0e120c94488a50f12201480483e314a2468433c86cb091e0fac2b486a5184a0a0c61484cd08d608cc308448f8b0e0e845f1894b1772309418cc3190ee9120e39982690b0e2d1c34d93c9114a402437583a1090615a45a186a5099a016c5a2448384d22c8c1f0895312962c5c39086cb16861dd433c8318884b32942a341758ab2034401d81750e6610940ae8483066e4a24452900914a2468433c86cb0ffa295a241c3372512229445590091016517c5288a850cf251ec03d8a86884b0e8419b8a57064702dc2e541758ab21ccc0ba420780da17320bac175146a0c8c0288b4724f222a43ac820727c22d0a103c6eb09a2016c1038b4486474cf45914175832e34542cb83ed074203ec8fd83c10d321242068c03b01a205d42ac873306462a8c2a2806915e217242ea889703ba177456843238e6605b403484df064610945a286dd0b764a24452900908621b942c49471094a))))) (q (q (q (ReplayFast.packedGroup 6 0x119a000c313009a070c05181ad000101263aa871a8003013418981c3015e028c26c839f08f221840ae80010846141c6cb8fa11f1e1b5481e90750cce3eac2b5845b1f0e219430e85d11efa418c425842909d61e8a000c313009a17240e180af08da21840ae84d9073e1b64024814b222a05c4000829d26be32e419586af0cf2047436a835306ea1b8c42d8f1b1b92225c9f79043292d000602685c90626070c05784d908da1b64024886102ba0e7c18680010e1a1b8c338844f03ae225c2b68571292e2b542588aa683af3e447c08f490dee3e5a000c6f30001052e430839f0db20fd42918253201a44ec2cb85a3020612a4351811d06660cc436a8cb921b9012605780a309b21b6422a845b0df21bfc024911502e2129c1a986a3269e0472024c861073e0fd412980490295070e1cf83f504560af46ad841d057e0a6c003827d03860fb419293e918ae318436a82d283871364145839f057a4d7c23382bf04fa0a6c20e8d5b03ae070c82541d78db21be437f814b02e20cac1a98175823a1aba0a5c3f504a6403489d846503be040c1dd835319a23822026c04d06261b640a58423213a0b84163414b83ae01341898ebb1eca13642118fa11f1e42744f8814b02ea05720ebc313079e075a170c3ed05dd00063758000858f0fd469f93b727f6136412b87a10b2e168c207404d809a075e0ae81358b9222cc4d2404d86260fd42e3900d10c24274163870503ae0b8402684d9266a04d2163c3130b8e18d41fa825710c24274163832708f6012c02684d90b021b6c49a9335028a3942163c313051721840ebc581086907561fa93bf04a5018609383f513f2075c0ea806105160ff2053c0a7058d12261af909b07920d4468c833285570fb4094812b04ce0aaa241d09d0a120232193d3f921ed01261cf929f1ab6012485e432186420c9a240c4db016a150412c446585e253041b9443788ca096a1aec3f504560b2c45c83eb06ba2472211c4d90a0e047485943e587ca0aa2150c69f05410e2e268838a883b0a7415e42f187920bc2192c12b02520fd411582bf057a0c9413e8c54882f3be47ee84b71fc1103e02684a487fb0b4489440c189e603021e7c3f50a2a1a5c0b893e900c10ee66c3929086bf180469d4359a6fe2ae21aad0eb06e90d362d081a7087a14c21a3c7df1d5d0c4e96b83470e7200ac40a802b068e0c4c007803b069a2ae436e83550ad6179c2658359155e151454c83ab156e135c50c84a115590d661ee84970d821f8c0d48ab686ab0f7406280db067219e455687fd155d0d36a3d884b10aa40243f58497155e4fbc2ff92ea868f1ccc189803b156a0c7e9bf800e863b4e940084313801e0c4c015431b82f2353a189c73308450ade6c18ab484bf2d945c389491611067e166816d095a2b5a04cd047032e4bf407180ef053220f404c8212826b0474253400fa5ae003a033c179056d003e015803b026a067c0ae825f00ce003c39c883a801f003c3608b6b043e2d72007c00f1575019e01d802b026a067c12f815d171e281416681e506262d2c0338be9043e2efa033c73907b6125c0d787e3089a40143c480671fd10c4e1668c4517d21ce4245425f971230940ae825f10750b6e1d086b702b90b360b68afa833f04d4015803b033e165416d419f8e660b6c41d801d059a04b40cf8b09060f2e1c11084cd08d64a242d688a520121f5c28191a085b7145c39c881505b5067e1d086dd033e02cc2728023212e1574a2a42db803a145c1d082db161610749448b670ce6229216dc01d025a1e0a166c05110be291a113cb4f0ae62aa20ecc3e30635071e1f18488826b1ccc09a41c386aa1ac209ac02b102a04d20e0c815005504d6399802b007604d40ae8b890382483209ac00d007600ac0e181c7044e214409a904707424d74166849725122c0c0988b68826b137c01d8135005600ec20e81d8859b0fac347929301f21d4c18989ff059e023c2c1413587d64a4c07c8134844f0144a0a920c83b32abc2b98b68838f01a434b85bf07da070c028941521461fa440581c7208e0e842c28197048e03ac07e883d014208620e3c5d1131e509a0e1cb870386071c0ec8b08838f04b42d38ab483870cdc52341c186722d743288b6a826b0b340b1929902cd03b60b68aba80b7225444e90050eb63fa41318c848057016c04b81350e72016c04b81350076025c5b7802b038203b459681c317e61c5c11d41c3812e070411380ed165a00ac01d8b6f1366016c0f284df20d61a4c92b872d038e070c098876e838300ec04b81c0805700ec04b8b6f044e26cc02d81e50cc203b459683db02ee2fcc11d90051fd20934015877d002100ae04b82270cc203b459684ff012e016c113817717e602cc3fc923100561d2a076c2270076025c5b7805b01ea280c0af8167021e03b2113c097044e2fc4950805a844f00ec04b8b6f1792089c0db8b2c844f025c113850117e5089e04b805b044e29bc3ff8ba0844f00ec04b948b16dd06ce0598d00812f016c950803b00b61ccc0d98097044e0b6c1d0830707d6105c45287950fc60c467f48c6328690c1e622831c85b74dfc33042278076016c39981b3012e089c5ba92ad04ee2d52113c73307420b6c6228b05044e04c42b6949716ee1b8c8238583012212045aa42db87ba1ccc1d08a430cc215b43d7822701b65064582867910a6) (ReplayFast.packedGroup 6 0xc4c23680e70b9201dc44b800100c60344090814b8ada0d62090caa9036e2b5a068cab90ada2aea03bc0e70ad60c4c03b80d08147321c92e853880ef1a5c2df83ed213a1364122801b088e117c23384331bca01d40518077028a159414684830d561bcc37d90dd0ced0346068831300c611b4073909d024215ac0aa814b15a905560a581b7154d052e26c909d0626108c0a586af0cf204749f7935104da22520a5d09d06261a4c34f869d0d46051439682a31ab204c413f8a9a824315ac5798aa309b204c40e3872b0e5a3fa412686e30d2606d408785650662511435740d1a13a039c2b5831308da018c0008aaf15722ad41f084d90bce134450c80c115321134098865f292e1cb41ca86e30d262ab486986af26a20342073c73301cd041608280f281cf018c189846d0002039c09085d1109640241d688490f0a041456883e10836522c25c872105ba0b8c51184df01ee3b4a090caaf156a0f8406280db067e19e43c28a190d26137c35740e781ce068c56881d91545039e32e8aaf156a2a642a780c48183022c8e080f704ce049406040638e66018c07381210a8a00e42b9800112c60f740a5412181ce018c1ee89e5000215c42b9812102970e5c2f1860519f245443f086230cd622842a9872a8243259c4b188b11231039e03185730ae2001c00080e7024215145f084d9037242dc92b879507c21a4c8048135a8661c82090c00700c615c42b9800101ce15ac0dc90b70f26495c3ca84cb0d26402409083ab001a2d1a090cb4528662942073cb87001a2e22031d21f000e04d42e888550fd6178c00091c102f21744426844901ce253c09080890a8a006c26c858100c504d600385d110961e24000802d04be2c2436e831b1909048696e8200820700749bf82cc81e74dfc57a40e783022e22065cab721622aba060c4db0379022e168812108ea039c065406189b642e2024c6590ac9006e2df87c304e5001e236831280031ccc1898001003601841ae801d04560fac16586dd07ea0124094812b000e09ac180808b192609c2045d0ef034e1e0402982570b421c92003c12b0252001c6498c60800f0fac16593b9196e001a024c049073e089a024c01d0dba0122030c3130db2006a003c3eb05960fd41158049025204ac0b88c552362001c98e404985960fd412981d505e2335200dc049073e000400d831307ea075c0938545033e0aa41df84cb05a21514093834a8093006c0b6801d0626012409382c702b9012600d800100920074030858909ca02d415e918508cd018600d8001009215140cf83130dba0fd415483bb05c101260eb801b8626000436e83f500360e7c024812700c2137c0aa808b23620f9415080f308620302079c7050dfa1acc36b811c811708ac1fa86dd073e049c030815509be022c2a293bf22765094117810a818316ec99594710182128a024c01b073e000418986dd07ea012407993ab0c4903ce2dd843d034e41b42988781217d012618983f504a60c4c00086dd00360e7c02491cb0c4901262dd843d034e41b4024401b8626000436e801b06f203cc0b881931a9d03ce18983f504a60c4c00086dd003600341fa900d0b4204d4079916d0fa2216c15e401b8626000436e83f50036049c081825b0b424f1409ac5890001040e189800100360fd436e812700c2137c17893bf07764ebc19d40c189ea047200dc5bb0dba0fd400d81a50d2e0bdc1558375277e32bc0a5401b8b761b741fa80c1003646c412b834d0f41006e2dd83f50f0244ec09a810307920eec86e93cf275e32bc00d87b9095503062be80c110c1077e737884a835b10c426d845e811716ec1ab8365011632bc1c1853082ab16ec21e81a70f02052e0aa853080c315f40608060826b07540b884f703260d52000c31303be0d740938001003a0fd40d68421065a1a4c34f9185029604d41cf829b05161b8c68c832106a20ef4192819e85171c2435380b505150c960b6947b15f22a9c2568ad486432124450872685530aa48cb83bf28c634820d6c31303be049c000801d07ea0f241dd8135073e148c0a58373035a094c1de822f05360af20d6c31303be04d41cf81270a46052c1e483bb06e6029c0d641358626077c09383f5026a094c2718597031e01d4288413580020c4c00e81df06ba04d40cf42ef8df61aca170c01d06260fd4244870d0ad626920cfc16d003a067c55442d399720582163c38b077d0a2e15f923108c5089e16581d483af05b41c581d683bf00040b6838b0002075e00e81c3877e0572024c3f50f02094a000c3130002049c024839f014e018405441ada17a33020a5c6db0daa08dc0a2842081530e7c05384df04b202d40738d5b057a052c14d935f005e119c24086b30d5e1be41a981448093070c00084df0626049c1fa80a9013a018402481d7232e0f940d681df06621abc8c2845f093e058a0efc31303ae06b42e4869f1f62445c11b83530df622cc20b41ad8e0a1bf41a9842280930c4c00081c300d2137c09386d907ea06b41898001038602a4030806909be1b6423685c90d961b6c36a828d028a108435789350cf205e40ef8049112e15b42b88361154d077e2e48049112e0d8411341ad835a465a0ebc6db0daa1c040a286b083870c4c000812709be05920d6c3c90776437419093af195e10da0a5c4df0db61b5421181450dfe0cc4026c6af288a)) (q (ReplayFast.packedGroup 6 0x124000800307421614054800516b20214201898f0fc61fdc52440058002001c0018049074202040528585015200144c78ccb0bcd02a61fc884b10aa40243f5841f2236510c5ac80051491029604080070092000c5b48a41014a0f2c0ae40a580020e842c28b53000a505c2f34081800e0124000800325422d94523878b23862e12024c00100060124096937f05b60002024c0810002000c05480a5009202162c283a1208e065c1f68084809302ac02480a90006029431d8a588157000c02480a90002065c20f87e1200a3fa40da8810814b00040cb8585213a4a7c0a280a50f2a401480488490ba6132c28986ae814b00041d0819707da3fa4052824c8153000482380490006065c1f683a12542522c2c28501150a16fc12380fd01d60b6424a40a5821e06d4026821880930124040d37f02b901260008003032e411c1d0858507da012404080858d2e16fc9e7824707820f2407580fd107a4e5c10c408181021d2c5ce408184da2122024c003213a00042c281972542012494f81450102043ca09824d0996193c3ca40818002000c0cb929f07420fb4291804d046e086429f81b507823fa466e87950d962432026d29f0a4608dc0a2853f06620f0465c836e8093522c5324005a08e065c1f686970b7e091c07580fd107a027c10c4003800e0294024800316d22c0c52081310e5a1cac32380050ad615b4008884b0e960212002cb0302621cb41f185d101b6212c33587892012409411c80810a161b349a3847f0009000e02480a50002000c5178b2725f22c8c1ee82c918be174ca3d856b09962ca482380b32796111c065874b1649000e024800103ca0f8c001856b017601344d380ab0dc60e84060404d814a0124054804c81770294024804d14d202a609881c7089a0c42026c001009a4be45f08131038e1cac37183a11b062f8c2c280c0809b11b4532401187c61e248048e052049000e1f182230ba20eb417a884b0f12402424690250472004438f8721030602ec311850b00061f5c439846f08d61a12024c04900021744425900928da1b2c1d08c0d129d01260528007000215ac024804d161a28ac2b68b0f208e02cc3f6844701961404585404d809202940038001095a01345258b8d25f22e1c0d788a10e5a1cac34986e30742137c059909727961abc36a811d088a1bac5c9404d895a15ac2b6804d010b00041d080b309ca4f2c054808516b902a600080b309ca11a49e583a1208e111c0659231057e2d6a026c56d095a15ac0008a4900e20e8426c909d02621cb451f8693016e013415e4049814a01240688a3908da2d149bf80a881a3012405280d0815300041d0856b0166139423480e7015248c415f8b1a81531394059846707c20e8490c946d0d96425c3b9917901522c6a073c4e5016611a423383a1208e111c0659231057e18ec58c40d18ad615b406883e100020e8411185e7243251b43658503212e1b8c946872b096649f2068c46d000228d45a3904701661fb422380cb0a022d0a024c0a500910216295841d20e901262368049010a06dc236800107420f7c2b581e513da02ac37180c18166425c02d92d88157092c946831d0e5502160db8a86809312b400083a107be088c2b5856d0262071c22680c1009206bc7f4911b080202ac059805a809311b41d080b30fda01246128fe91a4a022c0da80850cea0862024c0b30fda1fe41d09047088e032c9188fe91a4a0afc0da80488197022c21a802e818311340e38131095a11b400083a107be088c06081af1fd2446c20081b5015624c410b40c1950a1364395872d1fd209341c284b91ecd02ae1ef8a5105ba0df2052d48b027202ac23680a4815711b400393390bca2c22052c00700020e845b48b0316ca0f8c098844d292e100c3718b59212e1a6405b836d057d02068d0946d1605012629980490e9d004e00993cf07820d3c00981e3279e506c04090d080974bf48e1945703f6078a006ccc1039e072c09383f5014a02c41f2400787ea00041d0800d0096030410b81cb000e02ac105817105a202b694f832d0a7e0abc36a8374800f000400680c100960fd499f83a1015a001a060c18b0336032a056c001001a02b4060818b0197080c3d040c180020e84006804b0db61ecc05686d5028a085c49a81cb0389003600083f5074208ac006804b043a086c0cd820b05a20dac15f404b8b260002006c00107ea0e842c9821d0436062c0cd81cf02e20f92003c37500960a341af870c80031ccc05f8077001a0fac18982cb0002001c949801d018215143208679019603cc67c83dd0e4231ac44a40cb803a03b455a80d105c9030605f800d0626000416583eb252600740038077018203cc9bf80cb08162aa2065d37f1591030600e8ab701da121454c40bf8e660004189800d08da198403b80bf0a8a0d642b6947b1092401417282b6817f01dc006831300020b5c33083eb08da02fc9bf8a191532052412a40bf856e2a8c73f879480ef05b400680bf001a0c4c165816d07d64a4c031c1810cc10036399831308da00340b6801d0002018c2b580770182040c3d680f2818344140654077803a03b457d8af50c762b5a031c31308da003400e800102da17444259009020a032a006c73300c6039c03b80010a8a00342b584d907562aa49bf8a98801b003403bc3130242030407380770002018c0a5815c8243) (q (ReplayFast.packedGroup 6 0x1a4c260880f100a455442241038d1e03e426f8103111e0a0c0b740e587d622e49c940a9812e1b3c26680110cf62df410f8b5a812f004407283eb012e4a4c16780b30fda52d48f04097802202a41d0821f012e00540cc8105060e2e12082c59516b503960088177022e03945b88b850b6e03c6087874281cb004405987f90b2613940b380e501e2041208bc11f022e00aa08fc0a9002103960b28167023e048c078820b0dbd009601280e48233201c41d8bac8027004c13182f4822f16545be410d897a046408b87db0ea2150c35d84f0802b004400a8a0301ea149a072c39d0cea1b1a00ac011002a02cc3fc87430b2613943f6816700fe03e407880e5012204dc0e58215031a041621f8de5220d005600880b30ff21d0c27287ed084e043c0b380cd01f2041410f8014820b110458c84c30895040e3478027020603e48f340058dd6001207dcc4501f5006e2a2801a80bf0fa402f4103900e1f9a079c02b17f103b616b801080ef079403b40eb83ca05b2073c3db1a45032e019874681770fbc27c40a98cf600ea051c4cb0ba6212c3c49009046617e2027d325009e4bc2008d2a1002102160568c81036a05e48a94081961e15b4586401383be1742008c01300062f5428080030026004460740138026020404280030209021600980030166139481f8cab25ce2e62040c10d00271404001801100262df404080a314f90206008800301661fe465592e717590046008898f0109004604080110026000c424900516f6368c53d40818152263c0548081002621248028da301e502a604080110175020604087a9010b004400184d914aa0e9c05b873f207d020600880ed067e0f643c74011802203dc0d94011810a0044073800301021e2442583a50ba5021604280110152039a042c0e701d6032c00880e7010a043c00181028197004406541039822071c12640a9800602a2073c01100062ce2056c0b127ed0046042810f020602b41269005035e02b4a4580110177000c53140ad821a00440818013000602b43f18789265e2912056c0130022000c20f8a448023040c042810f000602b4a09824d0f2a40143f08011017613345eb40bb87b6020c2014011821e09343ca87891fd605e41d6944d019a02ec00180e700222f6205dc3db021e093480287e10806020c3ca40ad820602b400980ba821b004c07940ad89be15d42b580ac82070214081810f00062c8412690050fc2446c1ec84010f2a4024111928d06fe1dac16e93ee8207004c0018b06802b223c992832b0029029600180a481db004c081408580261d0c042810d01da522c0018a7a823b1e1c3c4849b1d81043651a948b161102160098743000602140798105a916298a079c00316c5021607981050e86000ca4580850ba6295424d86990f0e206a082c0f32672004c3a1810380062912079c0130e8603cc517948b160503ce3a180f30f521d0c0018a3281e7004c2f28a2a81db2d9499c8a4681d7137c3d340e78b1609d2068d0b50e962fea065c01300062dea05dc00316c612b45be40ad8026000c059838d19564b9c5ab408197aa333c607406da16a00aa00ac76d25cd004e009806d002a05742e381d12272104c0408015000602b42668a7c815b0204009806d002a05742e381d122721b8c2bf84f30ac211049a0810f0b4a1cac4548759098e1a6c2258a728103004c036801502ba074411585bb09e6171c21d868708e62172036c0ab077e01b42668015000629f2036d2a10006004c0f083bf0996020200ac03b015a004c1fa84e31982049c036800d0b42165c0e781cb0b1a05940af875d002a1d341f2869f0d3a1a9c1d382650e2102b6009858d01660432040d27903522292021c8950dc9004e01d801309a202042d281c2802702040218013002e16940ae8a69151a44144a540438076010c04085a502ba15b405685a502ba134410340ad8ada000c53185dd14f9010e009803b002f4d3400b81cb0cd2082a00bc3f50f42095c0c480430b42005a040c013007601b62718cc1024e165c2d181cf03960a641c48241005d004e0368c9f015a004c04080cb000602ea036c0ad0026020499c898f00da2fb2065d33917c102ee2748bd88103004c040800314fd02b60098081164e28e40568c9f168a107c3f4880b131e28e2056c013169e020451c80ab80da263a054ca7b014b4ce45ea408587b60884424884b10aa22843c487eb292e08e486484c92235004e01d80810b4a05742d2808100262692040c03b024e0034288404989a228ca009c56d02b9001e24380ac800b0e4c93c4003800a001c040801300020e84001800f0076025c4d2856b009215b45c3833901090016001803b0026001ca0e80010742003c29a800500da1744a3d85d30ad6132c042814318b613d445b87d90de102162b58b8725d210649654005800600ec00980070102003c04b8001134a15b40028b8714963fc458640818102004c001800f0076025c000808506322da2042c20928f5020600180130076001c5b2941d1482095400740498612050a009c003063d001e95080008007000400180058376050a001c0070002000c1f6819700920e840028603025a020404285d10ad6516410b80b100250216424884b114240248589279171d02065b483cb16d500160038049000a0574036947b0ba613445254005810202941ec83f9000e) (ReplayFast.packedGroup 6 0xa400e807700561ccc01685710ae630740ed803916fd00b601680198052039c00e807701d6015402f802901ce007403b80eb00561ccc2e88849200a00640768b7a80ab00a4073801d00ee03ac07b802b0e6630442b9806117aa078406d867909be00645bd806f00a901861e380ea80bf15c40308c1280530074075807900520074075802b029e01dc02f857314fe17945ec405f805200b600e8733005900a600e80eb00f202a400e8077005215cc4748c108053033c054801d01d600ac0a780770e66040c0ae805f139a2f540f084d101b61a0433e802882071ccc0c0801c819f02a400e807711d229ea054c0a9019e00ac00e80eb029e01dc399810502062dfc5b1857312050416015801d01d6053c03b810316f62dfc5b1857307c218b406d41038bea033e015801d01d6053c03b8733148a040c53d80cf13c9040e00e8077005603ac0a78a630e660fc41f0810314fe4f0c42488950ba6041c2e84103803a1ccc2b9921e805300a44a740eda16e0072054c0d3003900a63b184d90b023f7a00ec02b015203b4000802915ce00740a785e5159d0076076800100522b9c0548139003a11dc574402981521344076800101521ccc01488e9156503b6054810501da040c01587330022182c04b81390872134c5be856f281d040e39980111fe600ac39980110c16025c3af873302062e12082c5f5015300ac0828733001e02a400a800100322aca054c0a90e66041400a800f000203dc015814f07ba068c2b58ac104b202d4087838d281a32ac1ca82be815304140738733001e02a204dc09b02c1041605f802b0e66004404b860b023e3fcc375810528b5047e399803ba6fe025a015c03b0055041e2b58662812f1ccc008800f0cc1017e64f805e80f722c4345402b8056041c399807b001e0c4c04b8729023e048400a4097823e1ccc04b807a82431ccc34d928920a2229426581a8823f047c083873300f6003c18987330b4e2dfa08fc73300f6003c08383130e66003c5594097812e0052030c0f709b6018203dc02b020e1ccc03d8313066e291203dc733066e01ea08cc7331616040e26983be80f7041c0818119023e1ccc008868f00f6291208fc10702061ccc00886611456121452441198e66004430b811881031ccc04089a4823319843998a2b0512292a081c733066e041c08183131489040e083811914961ccc08141198e6600441e58660822f22c40ae41078bd200aa082c4d11995040e841801081db1ccc7f9801080c3018423a80ec803b1ccc00e8051002103b69ee857b086206443e38461020d039e39992ef0029039611183b8817f02fc51040df88461b4c9e340d189b20342069c0eb00f3136431284310b12064422f807901fa42e44658e8a81a3162421886711285030641e9307005d02a60008ae6812f137c07b86250862162485c81ad00f2232c8be4095a012152202ac38718e5004e0c08015001e015497780011542004c0368ab31d9215ac2b685d915d5004e007937f002501b688580d280ab003c000801500da015400c809480db003c000806d012b4dfc559406d801e000400a8ae7154201540118acf00b7440c0d74055801e07040094023824e0fd426f891d059603e4013869f05a60cb200cc127100100560078001002a00740758ae915da07244464015801e00040758ab30046005400c402380aa008c007800101d60064271859710862ba42808ace8047008c02ac00f01d600045594023801e0004075801915ce2a845748023095a2b3a011c91d0d26133442c4019801e03ac0094015801e0a1c00e80551982049c06f4013862600ec559400fa542004400781030026004404b801501661fe491893b5114a1e54425851a802702cc3f687f90022003c00a809700320e841d38e450a660ad2007c0130022136c0074019812e164c00a80c10dc6092c39581b5114a323c01140138166004c04b84e50032016c266839a80b722ac3cd880b01a1006600880150ba64144a09884b0d26043c9da86af05fe0582009c0110026040c00880130596025405987f901ca004400980b3012e164c00a80e7072a01b42e9809509961fb400c87f92462172411885c10182016c32b842b27de02a433c94030fe21abc182855520e901b6424884b200a1e247f48feb036a05e40544013812a025c008801300da132c007c0b301f21a3c3f681610d5e01fc7d88535001e05da036c0150ba621244258855200a1e243f58fe91fd643240da8179072a02a2009c01507b6004403684cb022e02cc2c9801301da0414007856d099a2ef2082c011023200aa076c27b057e11a413c843e80db174c424900500d902a60599258812b041408f80970152132c08b830d0a6a163427f801507b603b40f281390166004c2bb8833107220dc3e4876710d60d0c04a86671d79041608f85350022003c0bb8097016602a426581170fda514408280a8823f004408f8103012e092408f801101f202a426581170b1a005409080b102c2043c12687950f123fac0bc914d04310486265811f002216ec07c868f100e429c2d482b0823f025c05480b30fda46144478104822f00541ed8395281a4cb4a304105899a21f2054c0150ba621244258855200a1e243f58fe91fd643240da8179072a008a04bc011012e19ec00a810301522e1423584cd01661fe43f684e5084e11041e686790d5e)))) (q (q (ReplayFast.packedGroup 6 0x79c81c830301d201141d3804b018204bc3f7404b888e02844624045801e0574411881c8027003c0ae83ef0b0a004c0228189040a233412285830bed01163e683ef1fda08fc42388cc8027003c0ae80110f9a0b2c1f782430b0a208c40e80e905da08fc4668203008640e414f8e290d520da2008c00100221b8c0098551008a0e541d380431bc200b4024c73500550116007815d0022004c0f3933f07864d049de83ef0b0a4fcc128402b87ba3fd41ff4013801e05742c28013003f170c3094013801e057400883f703ce1f341f78585026608d441e8045074e0a9400f802b00263fb410a85970ac2114c177401f801e057400f82d9010d0116000800f02ba20f4411821b005e027c5d94011801e05744018133001e05743e68235107a1614466933107de3fb42c1801080870004541403b83a601fc9c8402d80022eea015c3ef045206540c480110b5e14a2009c3ef0b3213ec1cc8294802306540c48284801f003c00892f90022065c00783a100264bf48e190210b2e00ac1fa900d225a4e22015c01300224bf48e1945703f600741d0800f032e0fb429a804b273e085c8968047009a3eb200ec3a106a225ba009c00100224c5c05e8012802f1cd442b40138002004498b8a8b07ba1cd401486cb0a3e297a008c5e10002003c3a28c150e6a0004007801126fe2e0a008c0011506182c00b8bdd1102306a007c013262e007453780110202167c5b78bf5044613ac0e486eb0226093c00792f48023004c98b801d0b722fc4008820d16dd007695080130b7208340099317003a00ac7f988fb16f61c2c5be402b803a004c98b802b0e6a25ec99e8b6280574c5c2c88bd50f7626c4607401d80264c5c47d8a448027000400980f314f2006600080bc80274a8400c801d0742470c97e80fb204203342cb8023002600ac36592cd19b900ae1ee87350053441438f40138002470c009402380022a2c5488a6d0e6a0be200ec0011506305439a801d267a2f7200ec0011fe6191460d40198002079400c80bd0002079400c8a4f003a29b400082231516046c6c1401d8002293c0e483ed1fe62a441218a9509d6039200cc0011506277c5c18c150392088c088833d049e1e64802879b0f3a1dec3e087e1062e0f741a083b517ba0b041628da9183624ac0a88dbd09de032a00ac3b71c99004e61387bb17c9004639a937e801f1e543cb87d70eae12ec2a64003876e095a000c73300560064008800300020fac165800f002608ac1fa8e1f11721b640a29049066601f48ec81290cf200541fd800b85960fac262800b0601005600a80190022004c015873300061b641658001001e0fd411583eb1c3e22e40a2833323b219e400e84d10ba60254425401d802608ac01583f500221ccc00182cb0db20064000800f07d6387c45c814506664764344815914590056008801300561ccc00186d90002003c04b92f908e20efa009c0110002025c399800300560fac0098e7f0a19004e00987330022000c0008019001e014404b8a2b023202042c6802c80271ccc008803b000100460158011004601b40088733002a007400988b10e66004400a801d00aa06ac1f1802304422dfc08e902502fa05ec39e8029112a4ec452840138e66007402a81ab07c6004400a84df002608845c08c1d023a40940be817b0052010a011c011005601240ed8733003a01140d583e3002200ac00a80490046049c26f801318262f6c60e8633035e1a4c45084210e560f243718f1502ea148c5d84045802200ac02487330026003c02240498e660044009801d002a003c02480550356015c0ff88b116fd015e399801d0022003c02a81ab002a004c02488b11821015600e83e30e66004400a800f09be2acc08e9025199a05e40668163021e504c126849b038e225402b8aea80931ccc5c08aed03fe304a022c1db15d900763998011005600640098b3f003a076c583401d803200ac3998011002a004c59f800f1542007459c873d008a15cc06f8b3c808b00643998011001e487c550401d80321ccc008800f00722a82008c733008a012402f806101d600443168fc08023004402a868b0e66012403081ab01d600744588bd880ab1ccc0248061035603ac02f83e3003a15c4654933b01b6212c02a8bd880c3012402f801d00221ccc99c8ace80bf01240088733017e03ac0d58a7f014a01ea02ac6790f1219bc6664049803a011400880190e662a8459080eb07c201242e980551095012600c8048803b0114008866100c60074030856b0ada02fc575842d00be2ba2022c0110e66011403b808300f201bc051408380ee01140088733017e29ec53180eb035629fc08b87330ae232a40628083109501de33080a900ee1984008873303022b9a054c661014b00443998181017d028e39980a480f32b9c2748ace808b004400c8a3315422ce4075806316420cfc187930b018a011426586cb0ad615cc33c8d711679018e00c801115421ccc031406f841e263a008c06f002101de268843880df1ccc05580968023004404b873300de212411d85d128f629f42b5805f14fd01be2928096802300ac39980110ebe006459c80490d9d018633085710039017e2dd87330862028c1d54055a01218ba016c4310c4a1364050906b1f62117a014c8a1200a09347f4872d0e560984086401d80561ccc1f385f10ba1006600e80d30032) (q (ReplayFast.packedGroup 6 0x3342cc8597225a1a0c0118831026e1a4c01b40458016010c2a2811b025a0f74040801b13ca01140758083073e011c430817700e1011e0d0827d008e0afa095c043001604ac40c800e825704b41ee80430016020400d89e501d617ec0a785e30086002c09683dd0fc64024140871e811b0fb428c400f8016003c03840778b760f8c3c490090bf208e452885a90bad016e976936680530e5c39a83dd00ed009606d817f0129004695a9317002100860a3813e8017008402d81fd011a016c0a1812d07b61cd400583950086020c2578cbf04ee064c94e802513fe0d6c33c81470e420a740c088948017010c046802100b6050c096873507b608ac1f583a1034a0fd416588b90db2169470f814500e241ec014812b02521b2c9dc800a834b04b439a83db026e4a2445288ad20121fac9758a5107fe1b2c33c87fd029d06064509289026d050e02d802103fa023404083e3028604b41cb873500ef177c69391510bda089435a866b0dd21d2202dc0c5011a016c0408181025a0e5c39a8077044a010c175801a83030694010405b80420604950812d0e6a023406280430106069c02d8070834f0fd42c2904703a227e49ab81708303023406283df004208840c081a58ab2010a0c0c137018a0b0c09680450e6a4a2445288ad0ed61fac1ff837f06f61a6c098c6ef0e5d008609892a1004104c609680eb02620484010808d030204dc39a84ad018a010c1d083eb0ce6143c452879518cd0606010808d01d604b41ed873508ae020c35c8fea8263008404680eb026204dc950812d0e6a010c0c081b701890606165868f06b6020a098d2a101d617cc0964021811a0204075802100cf4b5c0214021825a0f8c30640178036077403082310302151403485d50042005c1cb8119112e063416a86930e62260a030c3dd07c202f200bc01b0baa01a40ee823103020084030801701cd018600d85d500d207742a28231030200841f680610e6a06fc08c80bd112e13ac341854b0dd6209c41787b7103e1f4c1c883b107660bcc3eb80cd08fa4b8c11f406190ae195405e40218206041408883dd072e1a0c986401b803204b4040839707ba006c01080ea803700640968081072e0f7439a885707fe05743f087e30b8e22843c49009251204dc1fa88610c6a403400d812121624b240628679270a0b2c8ec401b810204b400d808d00c23214033811a822b01441ed80948227044c08a8130834702dc09d419584d219ec006812703aa05940af83c907760b4426f89128213014419f805481ab045403d40bf82123b0c0ca80d5017d038627280b50082059435886b3024e048c14880e0833f012c4748094809b0a640af4037809a491401b82e8833b04b40cdc01900a103761fa83ef110e0f140a340d9801e14840ae40d581aa048406e808c81ab036406a8096833303cc19e805082ff05fc069419581ae0364050414f829e020a0c0c1810195064e1f583510daa0dc20c8c07b007204c20c6c7ab0231062e39892888307225444e90050eb60934996944c830301a40a641778dd606fc0bb417d893a1dfa0bdc4e30b2e210a0bcc2df0b8a16e41c081950efe31f20bbc5630e55028689080a082eb234475581f31df505be0b7834703f207dc752416f9d5a3cbc0fa8efc818f08a413380c706c505b631886b282c31cd404f41598c420ce413791bc8003000438e414d800205320abc00121bd055600093f482a30004659414f800237820a5c001157905260008ad8828700044714137800229e2098c00116f104be0008ae4825b0004545412180022a4208fc00109a9047600085788237000454a4119800230aa08bc001181504460008bee821b00045ca410780022d42082c0011861040e0008c2c820300044b540fd80022c4207dc001172103b60008b8a81d7000452740e980022bda073c001184d039600089de81bf000460d40db80022bba069c001183d033e0008c208197000455540c5800229b2060c00116d902fe0008bea817b00045f240b18002262a056c001159502ae0008bc6815300045d440a580022e7a051c00116bd02860008b2a813f00045a4409780022d3204ac001168102360008a3c810f000458e408580022f02041c00114bd02060008a2880ff000459b407b8002300203cc0c302ae47ba03bc73528c101be0a282370665018e3898715011901861ed91892735015e1db91d0807b0b2c97b8d09007a0514156832e802704e4009800f073a1b140cb815d069e4bf43e680e90bee20f404f82128093164c272802a807700ec00084e718362ecc26f85048077139c01d805f08f202c497392310ff100ee273803b0092015c02fc0011765015e2c68c81031a06743bf8742809f10648d0404980022e0c000858d010a2eca01dc00109ce2d02015cc81009e02b200fc00f02ba161400f80010056305200ac00f02ba4d0400a933e8057003c0ae8585003e003c0ae85850026015c9a0933f0b4a4ef41db8045009216fc12280fd27e600ec1ca83a70dc618a401540498026003c0ae80570b4a011499f83b7268207442c28e4d119a1b8c0248001072a0c8c5d94057802600045c187350002368c80287e1083e2f7202ac00117b901460008c14808b0114000840c809700045c1404580022a2c536833914f1004e9508011801e05742c2801f001e0574008860b05961f341f785850026) (ReplayFast.packedGroup 6 0x1394270800f000e0fbc26c801300121384272803305960fd400d80bb20920cb4353802e8037138401180451ea1001e01084d900260534004801b05ae008c27284e10016016c7b28f5b1e061a9c35480251ebe3d7427f863f0c361994432887520c618ac0188007010100c626c84e525da008c16583f5118220ac0688031085e3d4a010c4d90026002400d802309ca1384019802101ae0fd45cb82cb07de037481c40338036136427084e50016132c01e80f280270e9c26c84e109ca002c009801b019e066a010c6a71ec9002600d802309ca138400584d90162003c004802103ca004c05b813b1eb6199c97688690b261a6425790911eb206c427f811c8043003c16580451eca3d4435386a906660cc41db833480131394270800f0046006c26c90cd004213949fe801b0046138400584d903ca02dc01b8eb11d863d947ad803300121a9c35480931ebe3d743b2863f0c36451a010d3ad008a3d9478e8f5102ae03fc22980728037136427284e10e6200fc010801b005e003c035402f805e221c25780d680d701ac27084e5007e136405c873100360b2c0108023219a01cc67693d9247a0ca46b183d480e705349d68eb11e3a055c0f7861480d7006c010803f0e62008c27284e1016e02bc0398045005e439c44582b31ea100be16583f502e22e5c97b87e5028e13b200dc021007e138439884d909ca008c9de840500d602dc22e8073003600bc4ff828f01861a3418082b306d2056c06b406b8042139420293bd09c200fc398873500d638c4028406ba4c201f43fd86ad210e00bc4ff868d0c12030c8198301055a0312010c02109ca1384011800b0026006c0354045808a0142035c73500a10086270802309ca008405b801b00d50086270802309ca002c26c8021029a006c03c402189c2008c272800b00423b8439a80d480431cc42918593074e40f413d8020807f008c27284e1001613641f783eb007e01ac04481a305f64b92044c3eb07de002c0a680799d6204ec02d8f03004a07d42c4818680d702dc22c845d08a602bc7a98f591eaa3d6c770806b1132190c431918f218e3c0c22191230a763c7201fc4d909c20fbc1eb802309ca002c265810f01b2022422c845d08a601e47a98f591eaa3b0c0a98f5b007e187c44c86430ef22194381900920c633c439140d987de138439884e509b203641d380d681b30af415f926105fa1ab2062c7090e1e162437040b1801604cc0898ee08103191403f403d91b6037a011c4e109ca002c00780eb067a03cc07584e509c2002c1fc80c507ba003c027804501b208c404084d9029a097408483ef0596221c08587310d52100405887f10fc240143e78da300960fd40e2904907aa08b401e8293055e0d240b9838f004606fc2c0815c82170f7435686790e6a4d4a075c0eb09c21394007910b00bd03ae27084e50339036627284e109b2002c02780d78016003c0a68085800e0252040c4cb09c21364272800b0d260204042910b01ad021605180eb0109020626c84e509c2002c027814d01ae092435383f30b6a020206bc4e509c21364005804f029a036406b40eb88d605a46d140d989c2139400740d78d2601441cb93d6816304240cc809507de3422027d2a10272003c02881390162003c00f81150b261cd409c800f0096025402f813d074e486402740d385220ae2068c053093243ba058d121254202c400c81988163448405840cf8272003c04a8139001e037c06b944d0f0e1e44450889f25d61b2c90a855e816302c4062c139001e017a058c139001e4a842c985a507ea0e9c05885230616042483d86a7016e0502058c3a70b2604a405884af04161fd2058d2a10272003c08440838f2a401433987e10b610206003819e80df1c44387806f0d6101d634d86eb026101c6944811680df1af4208406d8016019e00c8094809b09a406c4047831205e200fc139003d01161cb80da800300040524043832204ba01dc5570ab6124a01bc139029a440400990ee804700dc0118174806f05bc46981eb03de3a9a011c1e903e207b47544007806e001c00c802303fa012a01bc01900be006402a932f0f22227c3c688090f0e2094450800707c600dc39883a31b72037c21280d1019e152c06940378e4219e43968693118d008e0038da30f2a1e6c3c488ab0032008c997805480470064011840901bd008e3478ccd019a0c5402b80f303164262003c019000d00767d886ae801b0d7c869400580da049c3a1800d06ba076c0938cc122761e0400283f5024e33040ed800d07a24032002c10b045e0012006c00d1fde007406d400d9982049c00681cb039e013401d401d9fde014439a8fef03ca00740938fef03b605ec02a8801019e195406f401d812a036c003c05101ca00a2002c12707ea00141cf8523253e01bc36a8006800b33040ed8fef09ca049c1fa900d02ca165c03a818f024e0fd49df83bb003a1e04178913b06ba403408585a1045e13940b1834b00461cc400240238c1e108c6d386d506ee1b22002c127003a44ec1ae84e5069606d40308151004603a4081800524f20a4c45282e720121a4c372818c804702b40588029010d0076093800d1982057c0e581cf053200ec1d08194801f0064005c00b0e6a04b431b80428017019c09580c5025a0f74005804307da01140078197074200742c291c325fa4084408821d0242))) (q (ReplayFast.packedGroup 6 0x1f2c3e4881710ce16049a8866708d2119c213863100c6004c00e8a510022006a00ec8951136007432d4013801e19e402e800701ce047c01d8f308023003c00590b1017a1e7c0284003801e002c002800d000e1a4c00480e9002e00040768003021e093c3ca879b201222ac39586e30b021abc33c8a5100360044073806900a100460048a510036001c00290b10e3602f436580130e19000e007800b000a0034003802f0d260024198816502c64dac29980cd0bfa181c35785810cf2117c1e9849f0006006ca028690801b002400280e9002e000492b80ec8013000400280ed001e002c3988007001a1acc01a86b10d2602d400481030b024fb4234846702ca0104228805302da0aec6f28741011e1b4c1a940098c9a4bd2002c007000a21bc0068023001200141ee8001001e002c008802101ea19049558191008a0322008c023000a001c1ee8011003e42c444a88a1276500460048005000e0f7400880450cda4542011c14d001e002c004806901b50026002800f0016001c000801b0046052c0a68009102a009c8f280f90086242402b8167055e4dc2011c01b07ba2794000810100510016007800b000e0f740008679000a006c0aa873514a222540c182610052052a002c735000a003c005800700024d2c0a5814d0292122c07b85bf0086003404580db011a049404d40218002279406040058cf20004347814d000a1cd49f789eb032100160a680070e6a0f74007800b01ea0fbc4f280051086058c11f81250479007e00089e501f50056003801f0e6a000407680e90e621ac43498015216e13743cd810311561cbc3718184803f0034007800b003e0f7403083e300a21e7c00d401f8002008407480ed0046225400f88ab0f3642da011c0e9002e0004076801d1ead008620187e10fc62284804801f8e5a1a4c09a401da00a22849f5824e802f00040154015801a0e7c00b401387520fb4000800f0016192407a80311086059c11f83f70b3a0274063400d815a18a400080a3007200b2004c00101d2052c0db8148800b012c000c0010b120032000c00f0016004c96b800d0b260054000800900350006003800500d200041cf80a7016a0a9c6ad843f08c50056007800b000e00141ca8151016a01043da82a702ca4984108846280130f8c00685930b02004c96b8015001203a200ac00f00160f8c0028735003d0036009800d0ab20052006c00d0742004a00ac00d002a18a40068015003a0084007800b0002006c006839507c610043f1800704421f841308005003e01dc014814c8043003c0058005251201ea00ec00d002a000400d83e3072a22b43f58401005900561cf8012801b003c0058007000a003400a9071016a119a00ac00d001e1ed4005400d801a003c005800100360f8c0098fff000a02a4016862901910036007800b00263ffc003815102d6003401987310156003c005800100360f8c0098fff000a00b493c86eb114a008c33980208027017c007800b000e005400e816502ce004c15e401d801e002c05a805e802b003c005801500be001c2c080e1016a01041b386fb02fa059200ac05f001e002c003800501c202d40208165024600543828467003a41c40694015816a001c3da8013880e0afa007c0152542003c00a88e9006e044c09c81332542442c009803d000e05049c186be807b005488588e9014500de4498014801f04e400780850025005609c8014802704e40094033806a01ba018c0f507de0ebc20a8719047d00be34d807a805706e407640239fee1caa00fc4010fc222840388d27251204ba00cc3a1188a026402691c300320304086865501f500661ee921926fe4fbc0888683020900560078015002f014402283dd0e6a10043f1900927de454433c8693000e1aba00ac00f0016007c027801b01ca014439a8297246e0062004c1190dea040a001d0f90b550006000800300120046034800e8013017c001c059000323a40008009002217142dc8015008e3f947f680ef01c6082c0014009800223a4004800b04d2017a000d1210056003c0118001002d00ae890805e80030014000802a802f23a400b402b91d200b2011c1dd00bd0086000802c803700ac07e801b013e01b41ee8023014200844f280cb005e041c059803103a6073404885268063006c04f806d07ba00ac07e802113ca032c01781070dda0e8404a402f8036027c03683dd005603f4010802e8057006c0b0806d000a01fc34d801b013e021c01580310046028404a8277073e32fc9b182bf1f7e18f47e781591f7900ae03680230142006c015809e806301b4002807f251222b43f580870036027c1ee802301420ffc015c095072e09dc97380ca8047006c04f803102c2008c07e83d913ca032c2c28067001618ec04b84df0056021a018c02301fa041c033800b0036027c1ec8161005f279493c80cb11561e6c012c0f10499008e033800b0036027c002807f05860ce401183970196021c04a888f0b0e0a4c03a81068047006c04f80670016001403f833907b22f4c010c16100374b5c04a40198fc21f8c450878920121cac39686e70c8e1a548d08a51265e0192009c00f01b5001e27084e5001e017c27284e109b2004c0038023017e002a009c4e109ca003c270910b00a2136427084e50016001c885800900aa002c0228c770fc620146dc80de8013006400f4007a216) (q (ReplayFast.packedGroup 2 0x1cd4000800f0016000c012800f0016000c02480090006003c005805f001a006400d400da00a06bc04180a480030004051800f0016012400140098006003c00580490059000e000800501da0024001937f0205000e004800501d2005c00080ed002a003c005800d0d2600bc34d8007000602d435783450cf2) (ReplayFast.packedGroup 1 0x6001c00285eb000100162c7800080071cec000c00125ae017c00183f9001e002c02480048007442c00440018012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39026 : (runProg 6 (evenMask 217) (s39026,get4 s39026 0) p39026).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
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
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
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
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [24, 12] (by decide))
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
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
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
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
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
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2504 := (m.upC 48 0 [32, 16] (by decide))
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
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4053 := (m.poolC true [11, 14] [16] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4121 := (m.poolC true [13, 14] [16] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [14, 19] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4209 := (m.poolC true [14, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4225 := (m.poolC true [14, 41] [16] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4233 := (m.poolC true [14, 47] [16] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4269 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4289 := (m.poolC true [19, 42] [16] 0 0 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4341 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4385 := (m.poolC true [22, 37] [16] 0 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4393 := (m.poolC true [22, 41] [16] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4425 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [12, 60] 0 1 (by decide))
  have Z5886 := (m.poolC false [9] [12, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [10] [12, 60] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [12, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [12, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [27] [12, 60] 0 1 (by decide))
  have Z5914 := (m.poolC false [33] [12, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [12, 60] 0 1 (by decide))
  have Z5946 := (m.poolC false [58] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5969 := (m.poolC false [3, 15] [12] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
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
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 15] [12] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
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
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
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
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6233 := (m.poolC false [10, 15] [12] 0 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [12] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [12] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 51] [12] 0 0 (by decide))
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
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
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
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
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
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 58] [12] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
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
  have Z6593 := (m.poolC false [34, 58] [12] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6645 := (m.poolC false [43, 58] [12] 0 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  intro h16 h20 h26 h27 h39 h46 h62 h63 h80 h88 h91 h100 h103 h120 h124
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u31 := (R u63 (R u29 (R u27 Z1566 27) 29) 63)
  have u36 := (R u100 Z1818 100)
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u63 (R u45 (R u39 Z2396 39) 45) 63)
  have u49 := Z2488
  have u113 := Z2489
  have u116 := (R u124 (R u120 (R u100 Z2671 100) 120) 124)
  have u56 := (R u120 Z2840 120)
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u126 := (R u62 Z3158 62)
  have u127 := (R u63 Z3211 63)
  have good : Claims4 f s39026 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3651,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z591 u16 16),Z4595,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R (R Z1629 u16 16) u31 31),Z5537,(R (R Z1629 u16 16) u31 31),(R (R Z1629 u16 16) u31 31)⟩,⟨(R u113 Z2508 113),(R Z6488 u88 88),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u65 Z128 65),Z3830,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z925,(R Z4832 u26 26),Z925,Z925⟩,⟨Z1936,Z6024,Z1936,Z1936⟩,⟨(R u62 Z2752 62),(R Z6660 u116 116),(R u62 Z2752 62),(R u62 Z2752 62)⟩⟩,⟨⟨Z293,(R Z4071 u26 26),Z293,Z293⟩,⟨(R Z1142 u88 88),Z5042,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2138,Z6170,Z2138,Z2138⟩,⟨(R u124 Z3091 124),(R (R Z7188 u16 16) u80 80),(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨Z474,(R Z4278 u20 20),Z474,Z474⟩,⟨(R u27 Z1368 27),(R Z5241 u26 26),(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨(R u124 (R u100 Z2276 100) 124),(R (R (R Z6325 u16 16) u80 80) u116 116),(R u124 (R u100 Z2276 100) 124),(R u124 (R u100 Z2276 100) 124)⟩,⟨Z3432,(R (R Z7454 u16 16) u80 80),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3710,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u45 (R u29 Z628 29) 45),(R Z4738 u26 26),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5638 u26 26),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2526 49),Z6536,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u100 Z176 100),Z3880,(R u100 Z176 100),(R u100 Z176 100)⟩,⟨Z981,(R Z4908 u26 26),Z981,Z981⟩,⟨Z1970,Z6060,Z1970,Z1970⟩,⟨(R (R Z2839 u103 103) u127 127),(R (R Z6733 u16 16) u80 80),(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨Z329,(R Z4127 u20 20),Z329,Z329⟩,⟨(R Z1172 u31 31),(R Z5089 u26 26),(R Z1172 u31 31),(R Z1172 u31 31)⟩,⟨Z2177,(R Z6212 u116 116),Z2177,Z2177⟩,⟨(R u62 (R (R Z3182 u46 46) u61 61) 62),(R (R Z7298 u16 16) u80 80),(R u62 (R (R Z3182 u46 46) u61 61) 62),(R u62 (R (R Z3182 u46 46) u61 61) 62)⟩⟩,⟨⟨Z502,Z4328,Z502,Z502⟩,⟨(R u124 Z1455 124),(R (R Z5327 u20 20) u26 26),(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u109 Z2318 109),Z6362,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3489,(R (R (R Z7478 u16 16) u80 80) u116 116),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3738,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z719 u80 80),Z4769,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1765,Z5942,Z1765,Z1765⟩,⟨(R u49 Z2577 49),Z6574,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z218,(R Z3988 u20 20),Z218,Z218⟩,⟨Z1042,(R (R Z4939 u20 20) u26 26),Z1042,Z1042⟩,⟨(R (R u39 Z1998 39) u47 47),Z6092,(R (R u39 Z1998 39) u47 47),(R (R u39 Z1998 39) u47 47)⟩,⟨(R u113 Z2928 113),(R (R Z6886 u16 16) u80 80),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z360,Z4171,Z360,Z360⟩,⟨(R (R Z1223 u20 20) u56 56),(R Z5122 u26 26),(R (R Z1223 u20 20) u56 56),(R (R Z1223 u20 20) u56 56)⟩,⟨Z2204,Z6260,Z2204,Z2204⟩,⟨Z3317,(R (R Z7409 u16 16) u80 80),Z3317,Z3317⟩⟩,⟨⟨(R u27 Z524 27),Z4388,(R u27 Z524 27),(R u27 Z524 27)⟩,⟨(R u93 Z1489 93),(R Z5385 u20 20),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R Z2381 u126 126),Z6418,(R Z2381 u126 126),(R Z2381 u126 126)⟩,⟨Z3540,(R Z7546 u116 116),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3774,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4799,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u100 Z1866 100),(R Z5984 u88 88),(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨(R (R (R Z2650 u20 20) u56 56) u60 60),Z6614,(R (R (R Z2650 u20 20) u56 56) u60 60),(R (R (R Z2650 u20 20) u56 56) u60 60)⟩⟩,⟨⟨Z270,Z4028,Z270,Z270⟩,⟨Z1102,Z4972,Z1102,Z1102⟩,⟨(R u120 (R u100 Z2073 100) 120),Z6134,(R u120 (R u100 Z2073 100) 120),(R u120 (R u100 Z2073 100) 120)⟩,⟨(R Z2997 u126 126),(R (R (R Z7070 u16 16) u80 80) u88 88),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨(R Z402 u88 88),Z4220,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1344,Z5208,Z1344,Z1344⟩,⟨Z2237,(R (R (R Z6302 u16 16) u80 80) u88 88),Z2237,Z2237⟩,⟨Z3352,(R (R (R Z7431 u16 16) u80 80) u88 88),Z3352,Z3352⟩⟩,⟨⟨(R Z563 u91 91),(R Z4450 u26 26),(R Z563 u91 91),(R Z563 u91 91)⟩,⟨(R u62 (R u29 Z1509 29) 62),Z5457,(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨Z2475,(R Z6454 u88 88),Z2475,Z2475⟩,⟨Z3614,Z7802,Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3675,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z599,Z4602,Z599,Z599⟩,⟨(R (R Z1653 u80 80) u88 88),Z5566,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u113 Z2512 113),Z6498,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z141,Z3847,Z141,Z141⟩,⟨Z930,Z4853,Z930,Z930⟩,⟨(R Z1945 u46 46),Z6034,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u120 Z2764 120),(R Z6672 u116 116),(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨Z297,Z4080,Z297,Z297⟩,⟨Z1146,Z5062,Z1146,Z1146⟩,⟨Z2145,Z6182,Z2145,Z2145⟩,⟨(R u124 (R Z3100 u116 116) 124),(R (R Z7194 u16 16) u80 80),(R u124 (R Z3100 u116 116) 124),(R u124 (R Z3100 u116 116) 124)⟩⟩,⟨⟨Z486,(R Z4292 u20 20),Z486,Z486⟩,⟨(R u27 Z1375 27),Z5262,(R u27 Z1375 27),(R u27 Z1375 27)⟩,⟨(R u124 (R u100 Z2282 100) 124),(R (R Z6332 u16 16) u80 80),(R u124 (R u100 Z2282 100) 124),(R u124 (R u100 Z2282 100) 124)⟩,⟨Z3452,(R (R Z7461 u16 16) u80 80),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3719,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u109 (R u93 Z654 93) 109),Z4746,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R Z1733 u36 36),Z5732,(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R u49 Z2530 49),(R Z6546 u116 116),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u100 Z180 100),Z3884,(R u100 Z180 100),(R u100 Z180 100)⟩,⟨(R Z986 u91 91),Z4915,(R Z986 u91 91),(R Z986 u91 91)⟩,⟨Z1974,Z6068,Z1974,Z1974⟩,⟨(R u120 Z2880 120),Z6757,(R u120 Z2880 120),(R u120 Z2880 120)⟩⟩,⟨⟨Z340,Z4135,Z340,Z340⟩,⟨Z1191,Z5096,Z1191,Z1191⟩,⟨Z2183,Z6224,Z2183,Z2183⟩,⟨(R u63 (R (R Z3233 u31 31) u61 61) 63),(R (R Z7305 u16 16) u80 80),(R u63 (R (R Z3233 u31 31) u61 61) 63),(R u63 (R (R Z3233 u31 31) u61 61) 63)⟩⟩,⟨⟨Z506,Z4347,Z506,Z506⟩,⟨(R Z1460 u91 91),(R Z5335 u20 20),(R Z1460 u91 91),(R Z1460 u91 91)⟩,⟨(R u109 Z2322 109),(R Z6378 u116 116),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3496,(R (R Z7486 u16 16) u80 80),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3758,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z724,Z4775,Z724,Z724⟩,⟨(R Z1817 u103 103),Z5958,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2587 49),Z6582,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u65 Z233 65),(R Z3998 u26 26),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1065,(R Z4946 u20 20),Z1065,Z1065⟩,⟨(R (R u39 Z2003 39) u47 47),Z6102,(R (R u39 Z2003 39) u47 47),(R (R u39 Z2003 39) u47 47)⟩,⟨Z2942,(R (R Z6939 u16 16) u80 80),Z2942,Z2942⟩⟩,⟨⟨Z369,(R Z4192 u20 20),Z369,Z369⟩,⟨Z1254,Z5143,Z1254,Z1254⟩,⟨(R Z2211 u47 47),(R Z6270 u116 116),(R Z2211 u47 47),(R Z2211 u47 47)⟩,⟨Z3323,(R (R Z7416 u16 16) u80 80),Z3323,Z3323⟩⟩,⟨⟨(R u27 Z531 27),Z4403,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u93 Z1493 93),(R Z5418 u26 26),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2435,(R Z6426 u116 116),Z2435,Z2435⟩,⟨Z3547,(R Z7662 u88 88),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3797,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4806,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R u100 Z1870 100) u116 116),Z5992,(R (R u100 Z1870 100) u116 116),(R (R u100 Z1870 100) u116 116)⟩,⟨(R (R (R (R Z2654 u20 20) u36 36) u56 56) u60 60),Z6628,(R (R (R (R Z2654 u20 20) u36 36) u56 56) u60 60),(R (R (R (R Z2654 u20 20) u36 36) u56 56) u60 60)⟩⟩,⟨⟨Z281,Z4032,Z281,Z281⟩,⟨Z1108,(R Z4982 u26 26),Z1108,Z1108⟩,⟨Z2083,Z6142,Z2083,Z2083⟩,⟨(R u63 (R u27 Z3017 27) 63),(R (R Z7078 u16 16) u80 80),(R u63 (R u27 Z3017 27) 63),(R u63 (R u27 Z3017 27) 63)⟩⟩,⟨⟨(R u1 Z408 1),Z4231,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1349,Z5215,Z1349,Z1349⟩,⟨Z2241,(R (R Z6309 u16 16) u80 80),Z2241,Z2241⟩,⟨Z3361,(R (R Z7437 u16 16) u80 80),Z3361,Z3361⟩⟩,⟨⟨Z568,Z4519,Z568,Z568⟩,⟨(R u93 Z1529 93),Z5475,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R Z2485 u80 80),(R Z6462 u88 88),(R Z2485 u80 80),(R Z2485 u80 80)⟩,Z3618⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3684,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z607,Z4655,Z607,Z607⟩,⟨(R (R Z1657 u80 80) u88 88),(R Z5601 u26 26),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u113 Z2516 113),(R Z6512 u116 116),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R (R Z164 u20 20) u36 36),Z3866,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨Z934,Z4871,Z934,Z934⟩,⟨(R Z1950 u46 46),(R (R Z6041 u16 16) u80 80),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R Z2785 u126 126),Z6688,(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z308,Z4099,Z308,Z308⟩,⟨Z1152,Z5068,Z1152,Z1152⟩,⟨Z2152,Z6194,Z2152,Z2152⟩,⟨(R u124 (R Z3104 u116 116) 124),(R (R Z7200 u16 16) u80 80),(R u124 (R Z3104 u116 116) 124),(R u124 (R Z3104 u116 116) 124)⟩⟩,⟨⟨Z492,Z4314,Z492,Z492⟩,⟨(R (R u27 Z1383 27) u31 31),Z5280,(R (R u27 Z1383 27) u31 31),(R (R u27 Z1383 27) u31 31)⟩,⟨(R u124 Z2287 124),(R (R Z6341 u16 16) u80 80),(R u124 Z2287 124),(R u124 Z2287 124)⟩,⟨Z3458,(R (R (R Z7468 u16 16) u80 80) u116 116),Z3458,Z3458⟩⟩⟩,⟨⟨⟨Z35,Z3726,Z35,Z35⟩,⟨Z671,Z4754,Z671,Z671⟩,⟨(R u100 Z1749 100),Z5802,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R u113 Z2554 113),Z6554,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z184,Z3975,Z184,Z184⟩,⟨Z1023,Z4923,Z1023,Z1023⟩,⟨(R u39 Z1980 39),Z6076,(R u39 Z1980 39),(R u39 Z1980 39)⟩,⟨(R u120 (R (R Z2891 u88 88) u116 116) 120),(R (R (R Z6781 u16 16) u80 80) u88 88),(R u120 (R (R Z2891 u88 88) u116 116) 120),(R u120 (R (R Z2891 u88 88) u116 116) 120)⟩⟩,⟨⟨(R Z349 u103 103),Z4146,(R Z349 u103 103),(R Z349 u103 103)⟩,⟨(R Z1197 u88 88),Z5106,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2187,(R (R Z6236 u16 16) u80 80),Z2187,Z2187⟩,⟨Z3264,(R Z7371 u116 116),Z3264,Z3264⟩⟩,⟨⟨Z510,Z4352,Z510,Z510⟩,⟨(R u29 Z1477 29),(R (R Z5346 u20 20) u26 26),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2326 109),Z6394,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3506,(R Z7502 u88 88),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3762,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z767,(R Z4784 u20 20),Z767,Z767⟩,⟨(R u100 Z1849 100),Z5968,(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨(R u113 Z2612 113),Z6590,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z255,Z4008,Z255,Z255⟩,⟨(R u93 Z1082 93),Z4955,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u39 Z2039 39),(R (R Z6112 u16 16) u80 80),(R u39 Z2039 39),(R u39 Z2039 39)⟩,⟨(R (R Z2970 u26 26) u60 60),(R Z6947 u88 88),(R (R Z2970 u26 26) u60 60),(R (R Z2970 u26 26) u60 60)⟩⟩,⟨⟨(R Z377 u16 16),Z4199,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R u93 Z1287 93),Z5178,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2224,Z6280,Z2224,Z2224⟩,⟨Z3327,(R (R (R Z7423 u16 16) u80 80) u88 88),Z3327,Z3327⟩⟩,⟨⟨Z545,(R Z4427 u26 26),Z545,Z545⟩,⟨(R u93 Z1497 93),Z5425,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R (R (R Z2458 u16 16) u46 46) u47 47),Z6434,(R (R (R Z2458 u16 16) u46 46) u47 47),(R (R (R Z2458 u16 16) u46 46) u47 47)⟩,⟨Z3575,Z7734,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3808,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z906 u20 20),Z4815,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u45 (R u39 Z1886 39) 45),(R Z6008 u116 116),(R u45 (R u39 Z1886 39) 45),(R u45 (R u39 Z1886 39) 45)⟩,⟨(R u113 Z2708 113),Z6640,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z285,Z4055,Z285,Z285⟩,⟨Z1118,Z5003,Z1118,Z1118⟩,⟨Z2107,Z6150,Z2107,Z2107⟩,⟨(R (R Z3051 u91 91) u127 127),Z7106,(R (R Z3051 u91 91) u127 127),(R (R Z3051 u91 91) u127 127)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4254 u20 20),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1355,Z5224,Z1355,Z1355⟩,⟨Z2249,(R (R Z6314 u16 16) u80 80),Z2249,Z2249⟩,⟨Z3375,(R (R Z7445 u16 16) u80 80),Z3375,Z3375⟩⟩,⟨⟨Z575,Z4528,Z575,Z575⟩,⟨(R u93 Z1581 93),(R Z5510 u26 26),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2493 49),(R (R Z6470 u88 88) u116 116),(R u49 Z2493 49),(R u49 Z2493 49)⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3704,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z615,Z4734,Z615,Z615⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5619 u26 26),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2522,Z6524,Z2522,Z2522⟩⟩,⟨⟨Z172,Z3875,Z172,Z172⟩,⟨(R Z959 u20 20),Z4904,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1963,Z6052,Z1963,Z1963⟩,⟨(R u63 (R u39 Z2804 39) 63),Z6700,(R u63 (R u39 Z2804 39) 63),(R u63 (R u39 Z2804 39) 63)⟩⟩,⟨⟨(R u39 Z318 39),Z4121,(R u39 Z318 39),(R u39 Z318 39)⟩,⟨Z1164,(R Z5079 u20 20),Z1164,Z1164⟩,⟨(R Z2159 u46 46),Z6202,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u62 Z3176 62),Z7265,(R u62 Z3176 62),(R u62 Z3176 62)⟩⟩,⟨⟨Z498,(R Z4319 u26 26),Z498,Z498⟩,⟨Z1451,(R (R Z5314 u20 20) u26 26),Z1451,Z1451⟩,⟨(R u109 Z2314 109),(R (R Z6346 u16 16) u80 80),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3464,(R (R Z7472 u16 16) u80 80),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3732,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z695 u16 16) u46 46),Z4761,(R (R Z695 u16 16) u46 46),(R (R Z695 u16 16) u46 46)⟩,⟨(R u100 Z1753 100),(R (R Z5894 u16 16) u80 80),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u113 Z2558 113),Z6564,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z188,Z3980,Z188,Z188⟩,⟨(R (R Z1038 u88 88) u116 116),Z4930,(R (R Z1038 u88 88) u116 116),(R (R Z1038 u88 88) u116 116)⟩,⟨(R u39 Z1987 39),Z6084,(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨(R u49 Z2902 49),(R (R Z6791 u16 16) u80 80),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z353,Z4156,Z353,Z353⟩,⟨Z1203,(R Z5116 u26 26),Z1203,Z1203⟩,⟨Z2197,Z6252,Z2197,Z2197⟩,⟨(R u62 Z3280 62),(R (R Z7403 u16 16) u80 80),(R u62 Z3280 62),(R u62 Z3280 62)⟩⟩,⟨⟨(R u27 Z518 27),Z4378,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u93 Z1485 93),(R Z5367 u20 20),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2359 109),Z6410,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3531,(R Z7510 u88 88),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3767,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z774 u80 80),(R Z4790 u20 20),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u100 Z1857 100),Z5974,(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R u113 Z2616 113),Z6600,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z263,Z4023,Z263,Z263⟩,⟨Z1096,Z4961,Z1096,Z1096⟩,⟨(R u120 (R u100 Z2068 100) 120),(R Z6122 u88 88),(R u120 (R u100 Z2068 100) 120),(R u120 (R u100 Z2068 100) 120)⟩,⟨(R u124 Z2986 124),Z7021,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z383,Z4210,Z383,Z383⟩,⟨Z1336,(R Z5197 u20 20),Z1336,Z1336⟩,⟨Z2232,(R (R Z6294 u16 16) u80 80),Z2232,Z2232⟩,⟨Z3335,(R (R (R Z7427 u16 16) u80 80) u88 88),Z3335,Z3335⟩⟩,⟨⟨(R Z559 u91 91),(R Z4442 u26 26),(R Z559 u91 91),(R Z559 u91 91)⟩,⟨(R u29 Z1502 29),(R Z5436 u26 26),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2467,Z6442,Z2467,Z2467⟩,⟨Z3594,Z7753,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3814,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z921,Z4821,Z921,Z921⟩,⟨Z1924,Z6016,Z1924,Z1924⟩,⟨Z2734,Z6652,Z2734,Z2734⟩⟩,⟨⟨Z289,Z4065,Z289,Z289⟩,⟨Z1128,Z5022,Z1128,Z1128⟩,⟨(R u109 Z2121 109),Z6158,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u124 Z3084 124),Z7157,(R u124 Z3084 124),(R u124 Z3084 124)⟩⟩,⟨⟨Z459,(R (R Z4262 u20 20) u26 26),Z459,Z459⟩,⟨Z1359,Z5230,Z1359,Z1359⟩,⟨(R (R Z2268 u36 36) u60 60),(R (R Z6320 u16 16) u80 80),(R (R Z2268 u36 36) u60 60),(R (R Z2268 u36 36) u60 60)⟩,⟨Z3393,(R (R Z7450 u16 16) u80 80),Z3393,Z3393⟩⟩,⟨⟨Z585,Z4533,Z585,Z585⟩,⟨Z1606,(R Z5516 u26 26),Z1606,Z1606⟩,⟨(R u49 Z2504 49),(R Z6478 u88 88),(R u49 Z2504 49),(R u49 Z2504 49)⟩,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3671,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z593,Z4596,Z593,Z593⟩,⟨(R (R Z1630 u16 16) u31 31),Z5552,(R (R Z1630 u16 16) u31 31),(R (R Z1630 u16 16) u31 31)⟩,⟨(R u113 Z2509 113),(R Z6492 u88 88),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u65 Z129 65),Z3842,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z926,(R Z4833 u26 26),Z926,Z926⟩,⟨Z1937,Z6028,Z1937,Z1937⟩,⟨(R u62 Z2754 62),(R Z6664 u116 116),(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨Z294,(R Z4072 u26 26),Z294,Z294⟩,⟨(R Z1143 u88 88),Z5058,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2139,Z6172,Z2139,Z2139⟩,⟨(R u124 Z3094 124),(R (R (R Z7190 u16 16) u80 80) u88 88),(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨Z477,(R Z4280 u20 20),Z477,Z477⟩,⟨(R u27 Z1369 27),(R Z5242 u26 26),(R u27 Z1369 27),(R u27 Z1369 27)⟩,⟨(R u100 Z2277 100),(R (R (R Z6326 u16 16) u80 80) u116 116),(R u100 Z2277 100),(R u100 Z2277 100)⟩,⟨Z3433,(R (R Z7457 u16 16) u80 80),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3712,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u45 (R u29 Z634 29) 45),Z4740,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5718,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2527 49),Z6538,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u100 Z177 100),Z3881,(R u100 Z177 100),(R u100 Z177 100)⟩,⟨(R Z983 u91 91),Z4910,(R Z983 u91 91),(R Z983 u91 91)⟩,⟨Z1971,Z6062,Z1971,Z1971⟩,⟨(R u120 Z2868 120),(R Z6742 u116 116),(R u120 Z2868 120),(R u120 Z2868 120)⟩⟩,⟨⟨Z331,(R Z4128 u20 20),Z331,Z331⟩,⟨(R Z1174 u31 31),Z5091,(R Z1174 u31 31),(R Z1174 u31 31)⟩,⟨Z2178,Z6216,Z2178,Z2178⟩,⟨(R u62 (R (R Z3183 u46 46) u61 61) 62),(R (R Z7299 u16 16) u80 80),(R u62 (R (R Z3183 u46 46) u61 61) 62),(R u62 (R (R Z3183 u46 46) u61 61) 62)⟩⟩,⟨⟨Z503,Z4334,Z503,Z503⟩,⟨(R u124 Z1457 124),(R Z5329 u20 20),(R u124 Z1457 124),(R u124 Z1457 124)⟩,⟨(R u109 Z2319 109),Z6366,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3491,(R (R Z7480 u16 16) u80 80),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3739,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z720 u80 80),Z4770,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R Z1789 u36 36),Z5946,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u49 Z2578 49),Z6576,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3990,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u29 Z1044 29),(R Z4941 u20 20),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R (R u39 Z1999 39) u47 47),Z6094,(R (R u39 Z1999 39) u47 47),(R (R u39 Z1999 39) u47 47)⟩,⟨(R u113 Z2933 113),(R (R (R Z6934 u16 16) u80 80) u88 88),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z363,Z4172,Z363,Z363⟩,⟨(R (R Z1224 u20 20) u56 56),Z5139,(R (R Z1224 u20 20) u56 56),(R (R Z1224 u20 20) u56 56)⟩,⟨Z2205,Z6262,Z2205,Z2205⟩,⟨Z3318,(R (R Z7410 u16 16) u80 80),Z3318,Z3318⟩⟩,⟨⟨Z525,Z4393,Z525,Z525⟩,⟨(R u93 Z1490 93),(R Z5397 u20 20),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2409 109),Z6420,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3542,Z7562,Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3793,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u49 (R u1 Z850 1) 49),(R Z4800 u26 26),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R (R u100 Z1867 100) u116 116),Z5986,(R (R u100 Z1867 100) u116 116),(R (R u100 Z1867 100) u116 116)⟩,⟨(R (R (R Z2651 u20 20) u36 36) u56 56),Z6616,(R (R (R Z2651 u20 20) u36 36) u56 56),(R (R (R Z2651 u20 20) u36 36) u56 56)⟩⟩,⟨⟨Z275,Z4029,Z275,Z275⟩,⟨Z1105,Z4973,Z1105,Z1105⟩,⟨(R u100 Z2074 100),Z6136,(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨Z2999,(R (R Z7073 u16 16) u80 80),Z2999,Z2999⟩⟩,⟨⟨(R (R Z403 u80 80) u88 88),Z4225,(R (R Z403 u80 80) u88 88),(R (R Z403 u80 80) u88 88)⟩,⟨Z1345,(R Z5209 u26 26),Z1345,Z1345⟩,⟨Z2238,(R (R (R Z6304 u16 16) u80 80) u88 88),Z2238,Z2238⟩,⟨Z3353,(R (R (R Z7432 u16 16) u80 80) u88 88),Z3353,Z3353⟩⟩,⟨⟨(R Z564 u91 91),(R Z4451 u26 26),(R Z564 u91 91),(R Z564 u91 91)⟩,⟨(R u62 (R u29 Z1510 29) 62),Z5458,(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨Z2478,(R Z6456 u88 88),Z2478,Z2478⟩,⟨Z3615,(R Z7807 u116 116),Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3677,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z601,Z4603,Z601,Z601⟩,⟨(R Z1654 u88 88),Z5567,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2513 113),Z6500,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z146,Z3848,Z146,Z146⟩,⟨Z931,Z4854,Z931,Z931⟩,⟨(R Z1946 u46 46),Z6036,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u120 Z2772 120),Z6674,(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨Z298,Z4087,Z298,Z298⟩,⟨(R Z1147 u88 88),Z5064,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2146,Z6184,Z2146,Z2146⟩,⟨(R u124 Z3101 124),(R (R Z7195 u16 16) u80 80),(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩,⟨⟨Z488,(R Z4293 u20 20),Z488,Z488⟩,⟨(R u27 Z1376 27),Z5263,(R u27 Z1376 27),(R u27 Z1376 27)⟩,⟨(R u100 Z2283 100),(R (R Z6334 u16 16) u80 80),(R u100 Z2283 100),(R u100 Z2283 100)⟩,⟨Z3454,(R (R Z7464 u16 16) u80 80),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3721,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u109 (R u93 Z660 93) 109),Z4751,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R Z1734 u36 36),Z5733,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u49 Z2531 49),(R Z6548 u116 116),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z181,Z3885,Z181,Z181⟩,⟨(R Z988 u91 91),Z4916,(R Z988 u91 91),(R Z988 u91 91)⟩,⟨Z1975,Z6070,Z1975,Z1975⟩,⟨(R u120 (R Z2887 u116 116) 120),(R (R Z6764 u16 16) u80 80),(R u120 (R Z2887 u116 116) 120),(R u120 (R Z2887 u116 116) 120)⟩⟩,⟨⟨Z343,Z4136,Z343,Z343⟩,⟨Z1193,Z5097,Z1193,Z1193⟩,⟨Z2184,Z6228,Z2184,Z2184⟩,⟨(R u63 (R (R (R Z3234 u31 31) u47 47) u61 61) 63),(R (R Z7306 u16 16) u80 80),(R u63 (R (R (R Z3234 u31 31) u47 47) u61 61) 63),(R u63 (R (R (R Z3234 u31 31) u47 47) u61 61) 63)⟩⟩,⟨⟨Z507,Z4349,Z507,Z507⟩,⟨(R u29 Z1469 29),(R (R Z5341 u20 20) u26 26),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2323 109),Z6382,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3498,(R (R Z7487 u16 16) u80 80),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3759,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R (R Z747 u16 16) u31 31) u47 47),Z4777,(R (R (R Z747 u16 16) u31 31) u47 47),(R (R (R Z747 u16 16) u31 31) u47 47)⟩,⟨(R u100 Z1845 100),Z5960,(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R u49 Z2588 49),Z6584,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z244,(R Z3999 u26 26),Z244,Z244⟩,⟨(R u93 Z1070 93),(R Z4947 u20 20),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z2030,Z6104,Z2030,Z2030⟩,⟨Z2946,(R (R Z6942 u16 16) u80 80),Z2946,Z2946⟩⟩,⟨⟨Z372,Z4194,Z372,Z372⟩,⟨(R u29 (R u27 Z1266 27) 29),Z5159,(R u29 (R u27 Z1266 27) 29),(R u29 (R u27 Z1266 27) 29)⟩,⟨(R Z2212 u47 47),(R Z6272 u116 116),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z3324,(R (R Z7419 u16 16) u80 80),Z3324,Z3324⟩⟩,⟨⟨Z539,Z4404,Z539,Z539⟩,⟨(R u93 Z1494 93),Z5420,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨Z2452,(R Z6428 u116 116),Z2452,Z2452⟩,⟨Z3550,(R Z7672 u88 88),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3799,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4807,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u45 (R u39 Z1873 39) 45),Z5994,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R u49 Z2682 49),(R Z6632 u116 116),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z282,Z4050,Z282,Z282⟩,⟨Z1111,(R Z4984 u26 26),Z1111,Z1111⟩,⟨(R u45 Z2084 45),Z6144,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u63 (R u27 Z3018 27) 63),(R (R Z7080 u16 16) u80 80),(R u63 (R u27 Z3018 27) 63),(R u63 (R u27 Z3018 27) 63)⟩⟩,⟨⟨(R u1 Z414 1),Z4233,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1350,Z5216,Z1350,Z1350⟩,⟨Z2242,(R (R Z6310 u16 16) u80 80),Z2242,Z2242⟩,⟨Z3366,(R (R (R Z7438 u16 16) u80 80) u116 116),Z3366,Z3366⟩⟩,⟨⟨Z569,Z4520,Z569,Z569⟩,⟨(R u93 Z1531 93),Z5476,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R Z2486 u80 80),(R Z6464 u88 88),(R Z2486 u80 80),(R Z2486 u80 80)⟩,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3688,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z612 u80 80),Z4656,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R (R Z1658 u80 80) u88 88),(R Z5602 u26 26),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u113 Z2517 113),Z6516,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R (R Z165 u20 20) u36 36),Z3868,(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨Z936,Z4883,Z936,Z936⟩,⟨Z1956,(R (R Z6042 u16 16) u80 80),Z1956,Z1956⟩,⟨Z2787,Z6692,Z2787,Z2787⟩⟩,⟨⟨(R u39 Z309 39),Z4102,(R u39 Z309 39),(R u39 Z309 39)⟩,⟨Z1154,(R Z5074 u20 20),Z1154,Z1154⟩,⟨Z2156,Z6196,Z2156,Z2156⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z7201 u16 16) u80 80),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z495,Z4315,Z495,Z495⟩,⟨(R (R u27 Z1385 27) u31 31),Z5292,(R (R u27 Z1385 27) u31 31),(R (R u27 Z1385 27) u31 31)⟩,⟨(R u124 (R u100 Z2288 100) 124),(R (R Z6342 u16 16) u80 80),(R u124 (R u100 Z2288 100) 124),(R u124 (R u100 Z2288 100) 124)⟩,⟨Z3460,(R (R Z7469 u16 16) u80 80),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3727,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z692 u16 16),(R Z4755 u26 26),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u100 Z1750 100),Z5874,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R u113 Z2555 113),Z6556,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u100 Z185 100),Z3976,(R u100 Z185 100),(R u100 Z185 100)⟩,⟨Z1029,(R Z4924 u26 26),Z1029,Z1029⟩,⟨(R u39 Z1981 39),(R Z6078 u116 116),(R u39 Z1981 39),(R u39 Z1981 39)⟩,⟨(R u120 (R (R Z2892 u88 88) u116 116) 120),(R (R Z6782 u16 16) u80 80),(R u120 (R (R Z2892 u88 88) u116 116) 120),(R u120 (R (R Z2892 u88 88) u116 116) 120)⟩⟩,⟨⟨(R Z350 u103 103),Z4147,(R Z350 u103 103),(R Z350 u103 103)⟩,⟨(R Z1198 u88 88),Z5108,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2188,Z6238,Z2188,Z2188⟩,⟨(R u63 (R u62 Z3267 62) 63),(R (R (R Z7399 u16 16) u80 80) u88 88),(R u63 (R u62 Z3267 62) 63),(R u63 (R u62 Z3267 62) 63)⟩⟩,⟨⟨Z511,(R Z4369 u26 26),Z511,Z511⟩,⟨(R u29 Z1478 29),(R (R Z5347 u20 20) u26 26),(R u29 Z1478 29),(R u29 Z1478 29)⟩,⟨(R u109 Z2328 109),(R Z6402 u88 88),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3521,(R Z7503 u88 88),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3763,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z771 u80 80),(R Z4785 u20 20),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u100 Z1851 100),(R (R Z5969 u16 16) u80 80),(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R u113 Z2613 113),Z6592,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z256,Z4014,Z256,Z256⟩,⟨(R u93 Z1083 93),Z4957,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z2045,Z6114,Z2045,Z2045⟩,⟨(R u124 Z2975 124),(R Z6974 u88 88),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R Z378 u16 16),(R Z4202 u26 26),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R u93 Z1299 93),(R Z5193 u20 20),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2225,Z6282,Z2225,Z2225⟩,⟨Z3328,(R (R (R Z7424 u16 16) u80 80) u88 88),Z3328,Z3328⟩⟩,⟨⟨Z547,(R Z4428 u26 26),Z547,Z547⟩,⟨(R u93 Z1498 93),Z5426,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R (R (R Z2459 u16 16) u46 46) u47 47),Z6436,(R (R (R Z2459 u16 16) u46 46) u47 47),(R (R (R Z2459 u16 16) u46 46) u47 47)⟩,⟨Z3579,(R Z7742 u116 116),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3810,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R Z907 u20 20) u26 26),Z4817,(R (R Z907 u20 20) u26 26),(R (R Z907 u20 20) u26 26)⟩,⟨(R u109 Z1905 109),Z6010,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2719 113),Z6644,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z286,(R Z4060 u20 20),Z286,Z286⟩,⟨Z1119,Z5005,Z1119,Z1119⟩,⟨(R u109 Z2110 109),Z6152,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u124 Z3079 124),(R Z7117 u88 88),(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4256 u20 20),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1356,Z5226,Z1356,Z1356⟩,⟨Z2255,(R (R Z6316 u16 16) u80 80),Z2255,Z2255⟩,⟨Z3378,(R (R Z7446 u16 16) u80 80),Z3378,Z3378⟩⟩,⟨⟨Z579,Z4529,Z579,Z579⟩,⟨(R u93 Z1582 93),(R Z5512 u26 26),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2497 49),(R (R Z6472 u88 88) u116 116),(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3706,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z616 u80 80),(R Z4735 u20 20),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5620 u26 26),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2523 49),Z6528,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z173,Z3877,Z173,Z173⟩,⟨Z968,(R Z4905 u20 20),Z968,Z968⟩,⟨Z1966,(R Z6054 u88 88),Z1966,Z1966⟩,⟨(R u63 (R u39 Z2807 39) 63),Z6708,(R u63 (R u39 Z2807 39) 63),(R u63 (R u39 Z2807 39) 63)⟩⟩,⟨⟨(R u39 Z320 39),Z4123,(R u39 Z320 39),(R u39 Z320 39)⟩,⟨Z1167,(R Z5082 u20 20),Z1167,Z1167⟩,⟨(R Z2161 u46 46),Z6204,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u62 (R (R Z3179 u46 46) u61 61) 62),(R (R Z7293 u16 16) u80 80),(R u62 (R (R Z3179 u46 46) u61 61) 62),(R u62 (R (R Z3179 u46 46) u61 61) 62)⟩⟩,⟨⟨Z499,Z4325,Z499,Z499⟩,⟨(R u124 Z1452 124),(R Z5316 u20 20),(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u109 Z2315 109),(R (R Z6348 u16 16) u80 80),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3465,(R (R Z7473 u16 16) u80 80),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3733,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z714,Z4762,Z714,Z714⟩,⟨Z1755,Z5902,Z1755,Z1755⟩,⟨(R Z2574 u116 116),Z6568,(R Z2574 u116 116),(R Z2574 u116 116)⟩⟩,⟨⟨(R u1 Z195 1),Z3983,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1039 u116 116),Z4931,(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨(R u39 Z1989 39),Z6086,(R u39 Z1989 39),(R u39 Z1989 39)⟩,⟨(R u49 Z2907 49),(R (R Z6792 u16 16) u80 80),(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨Z354,Z4163,Z354,Z354⟩,⟨Z1204,(R Z5118 u26 26),Z1204,Z1204⟩,⟨Z2198,Z6254,Z2198,Z2198⟩,⟨(R u124 (R u120 Z3307 120) 124),(R (R Z7404 u16 16) u80 80),(R u124 (R u120 Z3307 120) 124),(R u124 (R u120 Z3307 120) 124)⟩⟩,⟨⟨Z519,Z4379,Z519,Z519⟩,⟨(R u93 Z1486 93),(R Z5368 u20 20),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2360 109),Z6412,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3533,(R Z7511 u88 88),Z3533,Z3533⟩⟩⟩,⟨⟨⟨Z87,Z3769,Z87,Z87⟩,⟨Z776,(R Z4792 u20 20),Z776,Z776⟩,⟨(R u100 Z1859 100),Z5978,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R u113 Z2617 113),Z6604,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z265,Z4024,Z265,Z265⟩,⟨Z1098,(R Z4966 u26 26),Z1098,Z1098⟩,⟨(R u100 Z2069 100),Z6128,(R u100 Z2069 100),(R u100 Z2069 100)⟩,⟨(R u124 Z2987 124),(R (R Z7053 u16 16) u80 80),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z386,Z4211,Z386,Z386⟩,⟨Z1341,(R Z5199 u20 20),Z1341,Z1341⟩,⟨Z2233,(R (R Z6298 u16 16) u80 80),Z2233,Z2233⟩,⟨Z3337,(R (R (R (R Z7428 u16 16) u80 80) u88 88) u116 116),Z3337,Z3337⟩⟩,⟨⟨Z560,(R Z4443 u26 26),Z560,Z560⟩,⟨(R u29 Z1503 29),(R Z5437 u26 26),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨Z2469,Z6444,Z2469,Z2469⟩,⟨Z3595,(R Z7770 u116 116),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3816,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z922,(R Z4827 u26 26),Z922,Z922⟩,⟨Z1930,Z6018,Z1930,Z1930⟩,⟨(R u62 Z2742 62),(R Z6654 u116 116),(R u62 Z2742 62),(R u62 Z2742 62)⟩⟩,⟨⟨Z290,Z4066,Z290,Z290⟩,⟨Z1138,Z5023,Z1138,Z1138⟩,⟨(R u109 Z2122 109),Z6162,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u124 Z3085 124),(R (R Z7173 u16 16) u80 80),(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨Z460,(R (R Z4264 u20 20) u26 26),Z460,Z460⟩,⟨(R u27 Z1362 27),(R Z5236 u26 26),(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨(R u100 Z2270 100),(R (R Z6321 u16 16) u80 80),(R u100 Z2270 100),(R u100 Z2270 100)⟩,⟨Z3395,(R (R Z7451 u16 16) u80 80),Z3395,Z3395⟩⟩,⟨⟨(R Z587 u16 16),Z4534,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1624,Z5533,Z1624,Z1624⟩,⟨(R u49 Z2505 49),(R Z6482 u88 88),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3672,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z594,Z4597,Z594,Z594⟩,⟨(R (R Z1631 u16 16) u31 31),Z5553,(R (R Z1631 u16 16) u31 31),(R (R Z1631 u16 16) u31 31)⟩,⟨(R u113 Z2510 113),Z6494,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u65 Z130 65),Z3843,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z927,Z4850,Z927,Z927⟩,⟨Z1940,Z6030,Z1940,Z1940⟩,⟨(R Z2757 u56 56),(R Z6666 u116 116),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z295,Z4077,Z295,Z295⟩,⟨(R Z1144 u88 88),Z5059,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2140,(R (R Z6174 u16 16) u80 80),Z2140,Z2140⟩,⟨(R u124 Z3097 124),(R (R Z7191 u16 16) u80 80),(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩,⟨⟨Z481,(R Z4288 u20 20),Z481,Z481⟩,⟨(R u27 Z1370 27),Z5259,(R u27 Z1370 27),(R u27 Z1370 27)⟩,⟨(R u124 Z2278 124),(R (R (R Z6328 u16 16) u80 80) u116 116),(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨Z3434,(R (R Z7459 u16 16) u80 80),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3716,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u45 (R u29 Z637 29) 45),Z4742,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5719,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2528 49),Z6542,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z178,Z3882,Z178,Z178⟩,⟨(R Z984 u91 91),Z4912,(R Z984 u91 91),(R Z984 u91 91)⟩,⟨Z1972,Z6064,Z1972,Z1972⟩,⟨(R u120 Z2869 120),Z6748,(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨Z332,Z4130,Z332,Z332⟩,⟨Z1186,Z5093,Z1186,Z1186⟩,⟨Z2179,Z6218,Z2179,Z2179⟩,⟨(R u63 Z3216 63),(R (R Z7300 u16 16) u80 80),(R u63 Z3216 63),(R u63 Z3216 63)⟩⟩,⟨⟨Z504,Z4336,Z504,Z504⟩,⟨(R u124 Z1458 124),(R Z5331 u20 20),(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u109 Z2320 109),Z6368,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3493,(R (R Z7481 u16 16) u80 80),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3741,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z721 u80 80),(R Z4771 u26 26),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u100 Z1799 100),Z5954,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u49 Z2579 49),(R Z6578 u116 116),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3991,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u29 Z1056 29),(R Z4943 u20 20),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R (R u39 Z2001 39) u47 47),Z6096,(R (R u39 Z2001 39) u47 47),(R (R u39 Z2001 39) u47 47)⟩,⟨(R u113 Z2934 113),(R (R Z6935 u16 16) u80 80),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z365,(R Z4190 u20 20),Z365,Z365⟩,⟨(R (R Z1226 u20 20) u56 56),Z5141,(R (R Z1226 u20 20) u56 56),(R (R Z1226 u20 20) u56 56)⟩,⟨Z2209,Z6264,Z2209,Z2209⟩,⟨Z3319,(R (R (R Z7411 u16 16) u80 80) u88 88),Z3319,Z3319⟩⟩,⟨⟨(R u27 Z528 27),Z4399,(R u27 Z528 27),(R u27 Z528 27)⟩,⟨(R u93 Z1491 93),(R Z5398 u20 20),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2412 109),Z6422,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3545,(R Z7577 u88 88),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3794,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4802,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R u100 Z1868 100) u116 116),Z5988,(R (R u100 Z1868 100) u116 116),(R (R u100 Z1868 100) u116 116)⟩,⟨(R (R (R Z2652 u20 20) u36 36) u60 60),Z6620,(R (R (R Z2652 u20 20) u36 36) u60 60),(R (R (R Z2652 u20 20) u36 36) u60 60)⟩⟩,⟨⟨Z276,Z4030,Z276,Z276⟩,⟨Z1106,Z4974,Z1106,Z1106⟩,⟨(R u120 (R u100 Z2075 100) 120),Z6138,(R u120 (R u100 Z2075 100) 120),(R u120 (R u100 Z2075 100) 120)⟩,⟨(R u63 Z3011 63),(R (R Z7074 u16 16) u80 80),(R u63 Z3011 63),(R u63 Z3011 63)⟩⟩,⟨⟨(R (R Z404 u80 80) u88 88),Z4227,(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨Z1347,Z5211,Z1347,Z1347⟩,⟨Z2239,(R (R Z6306 u16 16) u80 80),Z2239,Z2239⟩,⟨Z3357,(R (R (R Z7433 u16 16) u80 80) u88 88),Z3357,Z3357⟩⟩,⟨⟨Z565,(R Z4452 u26 26),Z565,Z565⟩,⟨(R u93 Z1527 93),Z5459,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R Z2483 u80 80),(R Z6458 u88 88),(R Z2483 u80 80),(R Z2483 u80 80)⟩,Z3616⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3680,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z605,Z4604,Z605,Z605⟩,⟨(R Z1655 u80 80),Z5572,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2514 113),Z6504,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R Z162 u20 20),Z3854,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z932,Z4869,Z932,Z932⟩,⟨(R Z1948 u46 46),Z6038,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u120 Z2773 120),Z6676,(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨Z299,Z4088,Z299,Z299⟩,⟨Z1148,Z5066,Z1148,Z1148⟩,⟨Z2150,(R Z6186 u88 88),Z2150,Z2150⟩,⟨(R u124 (R Z3102 u116 116) 124),(R (R Z7197 u16 16) u80 80),(R u124 (R Z3102 u116 116) 124),(R u124 (R Z3102 u116 116) 124)⟩⟩,⟨⟨Z489,(R Z4294 u20 20),Z489,Z489⟩,⟨(R u27 Z1380 27),Z5278,(R u27 Z1380 27),(R u27 Z1380 27)⟩,⟨(R u124 Z2284 124),(R (R Z6336 u16 16) u80 80),(R u124 Z2284 124),(R u124 Z2284 124)⟩,⟨Z3455,(R (R Z7466 u16 16) u80 80),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3722,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u109 (R u93 Z663 93) 109),(R Z4752 u20 20),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R Z1735 u36 36),Z5738,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u49 Z2532 49),Z6550,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u100 Z182 100),Z3886,(R u100 Z182 100),(R u100 Z182 100)⟩,⟨Z1017,(R Z4921 u20 20),Z1017,Z1017⟩,⟨Z1976,Z6072,Z1976,Z1976⟩,⟨(R u120 (R (R Z2888 u88 88) u116 116) 120),Z6768,(R u120 (R (R Z2888 u88 88) u116 116) 120),(R u120 (R (R Z2888 u88 88) u116 116) 120)⟩⟩,⟨⟨Z347,(R Z4138 u26 26),Z347,Z347⟩,⟨(R Z1195 u88 88),(R Z5102 u26 26),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2185,Z6232,Z2185,Z2185⟩,⟨(R u63 (R (R (R Z3235 u31 31) u47 47) u61 61) 63),(R Z7308 u88 88),(R u63 (R (R (R Z3235 u31 31) u47 47) u61 61) 63),(R u63 (R (R (R Z3235 u31 31) u47 47) u61 61) 63)⟩⟩,⟨⟨Z508,Z4350,Z508,Z508⟩,⟨(R u29 Z1470 29),(R (R Z5343 u20 20) u26 26),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2324 109),Z6386,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3500,Z7492,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3760,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R (R Z748 u16 16) u31 31) u47 47),Z4778,(R (R (R Z748 u16 16) u31 31) u47 47),(R (R (R Z748 u16 16) u31 31) u47 47)⟩,⟨(R u100 Z1846 100),Z5962,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R u49 Z2589 49),Z6586,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z247,Z4006,Z247,Z247⟩,⟨(R u93 Z1076 93),Z4952,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u39 Z2032 39),Z6106,(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨(R u62 Z2952 62),(R (R Z6944 u16 16) u80 80),(R u62 Z2952 62),(R u62 Z2952 62)⟩⟩,⟨⟨(R Z374 u16 16),Z4195,(R Z374 u16 16),(R Z374 u16 16)⟩,⟨(R u29 (R u27 Z1267 27) 29),Z5160,(R u29 (R u27 Z1267 27) 29),(R u29 (R u27 Z1267 27) 29)⟩,⟨(R Z2215 u47 47),Z6276,(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨Z3325,(R (R Z7421 u16 16) u80 80),Z3325,Z3325⟩⟩,⟨⟨Z542,(R Z4425 u26 26),Z542,Z542⟩,⟨(R u93 Z1495 93),Z5422,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R (R Z2456 u46 46) u47 47),Z6430,(R (R Z2456 u46 46) u47 47),(R (R Z2456 u46 46) u47 47)⟩,⟨Z3551,(R Z7684 u88 88),Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3800,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z883,Z4808,Z883,Z883⟩,⟨(R u45 Z1879 45),Z5996,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R u49 Z2688 49),Z6636,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z283,Z4051,Z283,Z283⟩,⟨Z1114,(R Z4985 u26 26),Z1114,Z1114⟩,⟨(R u45 Z2089 45),(R Z6146 u116 116),(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨(R u124 Z3028 124),(R (R Z7081 u16 16) u80 80),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨(R u1 Z415 1),Z4235,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1353,Z5217,Z1353,Z1353⟩,⟨Z2243,(R (R Z6312 u16 16) u80 80),Z2243,Z2243⟩,⟨Z3372,(R (R Z7442 u16 16) u80 80),Z3372,Z3372⟩⟩,⟨⟨Z573,Z4525,Z573,Z573⟩,⟨(R u93 Z1532 93),Z5488,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R Z2487 u80 80),(R Z6466 u88 88),(R Z2487 u80 80),(R Z2487 u80 80)⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3691,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z613 u80 80),Z4675,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1659,(R Z5603 u26 26),Z1659,Z1659⟩,⟨(R u113 Z2519 113),Z6518,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R (R Z166 u20 20) u36 36),Z3873,(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨(R u27 Z953 27),Z4884,(R u27 Z953 27),(R u27 Z953 27)⟩,⟨Z1961,Z6046,Z1961,Z1961⟩,⟨(R u63 (R u39 Z2801 39) 63),Z6694,(R u63 (R u39 Z2801 39) 63),(R u63 (R u39 Z2801 39) 63)⟩⟩,⟨⟨(R u39 Z310 39),Z4103,(R u39 Z310 39),(R u39 Z310 39)⟩,⟨Z1155,(R (R Z5075 u20 20) u26 26),Z1155,Z1155⟩,⟨(R Z2157 u46 46),Z6198,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7203 u88 88),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z496,Z4316,Z496,Z496⟩,⟨Z1413,Z5298,Z1413,Z1413⟩,⟨(R (R (R (R u45 Z2312 45) u46 46) u47 47) u61 61),(R (R Z6344 u16 16) u80 80),(R (R (R (R u45 Z2312 45) u46 46) u47 47) u61 61),(R (R (R (R u45 Z2312 45) u46 46) u47 47) u61 61)⟩,⟨Z3462,(R (R Z7470 u16 16) u80 80),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3729,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z693 u16 16) u46 46),Z4757,(R (R Z693 u16 16) u46 46),(R (R Z693 u16 16) u46 46)⟩,⟨(R u100 Z1751 100),Z5886,(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R u113 Z2556 113),Z6560,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u100 Z186 100),Z3978,(R u100 Z186 100),(R u100 Z186 100)⟩,⟨(R Z1036 u88 88),Z4926,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u39 Z1983 39),(R Z6080 u116 116),(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨(R u49 Z2895 49),(R (R Z6785 u16 16) u80 80),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R Z351 u103 103),Z4148,(R Z351 u103 103),(R Z351 u103 103)⟩,⟨(R Z1199 u88 88),Z5109,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2189,Z6242,Z2189,Z2189⟩,⟨(R u63 (R u62 Z3268 62) 63),(R (R Z7400 u16 16) u80 80),(R u63 (R u62 Z3268 62) 63),(R u63 (R u62 Z3268 62) 63)⟩⟩,⟨⟨Z512,(R Z4370 u26 26),Z512,Z512⟩,⟨(R (R (R u29 Z1483 29) u31 31) u61 61),(R Z5364 u20 20),(R (R (R u29 Z1483 29) u31 31) u61 61),(R (R (R u29 Z1483 29) u31 31) u61 61)⟩,⟨(R u109 Z2356 109),(R Z6404 u88 88),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3525,(R Z7505 u88 88),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3764,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z772 u80 80),(R (R Z4786 u20 20) u26 26),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u100 Z1853 100),(R (R Z5970 u16 16) u80 80),(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R u113 Z2614 113),Z6593,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z261,Z4015,Z261,Z261⟩,⟨Z1091,Z4959,Z1091,Z1091⟩,⟨(R (R Z2056 u36 36) u56 56),Z6118,(R (R Z2056 u36 36) u56 56),(R (R Z2056 u36 36) u56 56)⟩,⟨(R u124 Z2976 124),Z7009,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R Z379 u16 16),(R Z4203 u26 26),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R Z1304 u91 91),(R Z5194 u20 20),(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨Z2229,Z6284,Z2229,Z2229⟩,⟨Z3331,(R (R (R Z7425 u16 16) u80 80) u88 88),Z3331,Z3331⟩⟩,⟨⟨Z551,(R Z4434 u26 26),Z551,Z551⟩,⟨(R u93 Z1499 93),(R Z5432 u26 26),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R (R Z2461 u16 16) u46 46),Z6438,(R (R Z2461 u16 16) u46 46),(R (R Z2461 u16 16) u46 46)⟩,⟨Z3589,(R Z7748 u116 116),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3811,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z908 u26 26),Z4819,(R Z908 u26 26),(R Z908 u26 26)⟩,⟨(R u109 Z1906 109),Z6012,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2720 113),Z6645,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z287,Z4063,Z287,Z287⟩,⟨Z1121,Z5006,Z1121,Z1121⟩,⟨(R u109 Z2115 109),Z6154,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u124 Z3081 124),(R Z7131 u116 116),(R u124 Z3081 124),(R u124 Z3081 124)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4258 u20 20),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1357,Z5228,Z1357,Z1357⟩,⟨(R (R Z2263 u36 36) u60 60),(R (R Z6317 u16 16) u80 80),(R (R Z2263 u36 36) u60 60),(R (R Z2263 u36 36) u60 60)⟩,⟨Z3382,(R (R Z7448 u16 16) u80 80),Z3382,Z3382⟩⟩,⟨⟨Z580,Z4531,Z580,Z580⟩,⟨(R u93 Z1593 93),(R Z5514 u26 26),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2500 49),(R Z6474 u88 88),(R u49 Z2500 49),(R u49 Z2500 49)⟩,Z3639⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3707,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z617 u80 80),Z4736,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5632 u26 26),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2524 49),Z6532,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u100 Z174 100),Z3878,(R u100 Z174 100),(R u100 Z174 100)⟩,⟨Z969,Z4906,Z969,Z969⟩,⟨Z1967,(R Z6056 u88 88),Z1967,Z1967⟩,⟨(R u120 Z2817 120),Z6712,(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨Z321,Z4124,Z321,Z321⟩,⟨(R Z1169 u31 31),(R Z5083 u20 20),(R Z1169 u31 31),(R Z1169 u31 31)⟩,⟨Z2170,Z6208,Z2170,Z2170⟩,⟨(R u62 (R Z3180 u61 61) 62),(R (R (R Z7295 u16 16) u80 80) u88 88),(R u62 (R Z3180 u61 61) 62),(R u62 (R Z3180 u61 61) 62)⟩⟩,⟨⟨Z500,Z4326,Z500,Z500⟩,⟨Z1453,(R Z5318 u20 20),Z1453,Z1453⟩,⟨(R u109 Z2316 109),Z6350,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3467,(R (R (R Z7475 u16 16) u80 80) u116 116),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3735,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z715,Z4763,Z715,Z715⟩,⟨Z1756,Z5910,Z1756,Z1756⟩,⟨Z2575,Z6570,Z2575,Z2575⟩⟩,⟨⟨(R u1 Z200 1),(R Z3986 u20 20),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R (R Z1040 u88 88) u116 116),Z4932,(R (R Z1040 u88 88) u116 116),(R (R Z1040 u88 88) u116 116)⟩,⟨(R u39 Z1993 39),Z6088,(R u39 Z1993 39),(R u39 Z1993 39)⟩,⟨(R u113 Z2921 113),(R (R Z6823 u88 88) u116 116),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z356,Z4167,Z356,Z356⟩,⟨Z1209,(R Z5120 u26 26),Z1209,Z1209⟩,⟨Z2199,Z6256,Z2199,Z2199⟩,⟨(R u124 (R u120 Z3308 120) 124),(R (R (R Z7405 u16 16) u80 80) u116 116),(R u124 (R u120 Z3308 120) 124),(R u124 (R u120 Z3308 120) 124)⟩⟩,⟨⟨(R u27 Z520 27),Z4380,(R u27 Z520 27),(R u27 Z520 27)⟩,⟨(R u93 Z1487 93),(R Z5383 u20 20),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2362 109),Z6414,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3536,Z7518,Z3536,Z3536⟩⟩⟩,⟨⟨⟨Z88,Z3771,Z88,Z88⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z4793 u20 20),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u100 Z1862 100),Z5980,(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨(R Z2626 u116 116),(R Z6606 u116 116),(R Z2626 u116 116),(R Z2626 u116 116)⟩⟩,⟨⟨Z267,Z4025,Z267,Z267⟩,⟨Z1099,Z4968,Z1099,Z1099⟩,⟨(R u120 Z2070 120),Z6130,(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R u124 Z2988 124),(R (R Z7068 u16 16) u80 80),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨Z392,Z4212,Z392,Z392⟩,⟨Z1342,(R Z5202 u20 20),Z1342,Z1342⟩,⟨Z2235,(R (R Z6300 u16 16) u80 80),Z2235,Z2235⟩,⟨Z3339,(R (R (R Z7429 u16 16) u80 80) u88 88),Z3339,Z3339⟩⟩,⟨⟨(R Z561 u91 91),(R Z4447 u26 26),(R Z561 u91 91),(R Z561 u91 91)⟩,⟨(R u62 (R u29 Z1504 29) 62),(R Z5438 u26 26),(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨Z2472,Z6448,Z2472,Z2472⟩,⟨Z3596,Z7781,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3817,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z923,(R Z4829 u26 26),Z923,Z923⟩,⟨Z1931,Z6020,Z1931,Z1931⟩,⟨(R u62 Z2743 62),(R Z6656 u116 116),(R u62 Z2743 62),(R u62 Z2743 62)⟩⟩,⟨⟨Z291,Z4067,Z291,Z291⟩,⟨Z1139,Z5024,Z1139,Z1139⟩,⟨(R u109 Z2128 109),Z6164,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u124 Z3088 124),Z7177,(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨Z470,(R Z4269 u20 20),Z470,Z470⟩,⟨(R u27 Z1363 27),(R Z5238 u26 26),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u124 Z2271 124),(R (R Z6322 u16 16) u80 80),(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨Z3413,(R (R Z7452 u16 16) u80 80),Z3413,Z3413⟩⟩,⟨⟨(R Z588 u16 16),Z4535,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R (R Z1627 u16 16) u31 31),Z5535,(R (R Z1627 u16 16) u31 31),(R (R Z1627 u16 16) u31 31)⟩,⟨(R u113 Z2506 113),(R Z6484 u88 88),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3674,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z595,Z4599,Z595,Z595⟩,⟨Z1639,Z5554,Z1639,Z1639⟩,⟨(R u113 Z2511 113),Z6496,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z139,Z3845,Z139,Z139⟩,⟨Z929,Z4852,Z929,Z929⟩,⟨Z1943,Z6032,Z1943,Z1943⟩,⟨(R u120 Z2763 120),(R Z6668 u116 116),(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨Z296,Z4079,Z296,Z296⟩,⟨(R Z1145 u88 88),(R Z5060 u26 26),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2144,Z6178,Z2144,Z2144⟩,⟨(R u124 (R Z3099 u116 116) 124),(R (R Z7192 u16 16) u80 80),(R u124 (R Z3099 u116 116) 124),(R u124 (R Z3099 u116 116) 124)⟩⟩,⟨⟨(R Z483 u26 26),(R Z4289 u20 20),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R u27 Z1374 27),Z5261,(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨(R u100 Z2279 100),(R (R Z6330 u16 16) u80 80),(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨Z3451,(R (R Z7460 u16 16) u80 80),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3718,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u45 (R u29 Z638 29) 45),Z4745,(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨Z1712,Z5720,Z1712,Z1712⟩,⟨(R u49 Z2529 49),Z6544,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z179,Z3883,Z179,Z179⟩,⟨Z985,Z4914,Z985,Z985⟩,⟨Z1973,Z6066,Z1973,Z1973⟩,⟨(R u120 Z2874 120),Z6753,(R u120 Z2874 120),(R u120 Z2874 120)⟩⟩,⟨⟨Z334,Z4132,Z334,Z334⟩,⟨Z1190,Z5095,Z1190,Z1190⟩,⟨Z2182,Z6220,Z2182,Z2182⟩,⟨(R u63 (R (R Z3232 u47 47) u61 61) 63),(R (R Z7303 u16 16) u80 80),(R u63 (R (R Z3232 u47 47) u61 61) 63),(R u63 (R (R Z3232 u47 47) u61 61) 63)⟩⟩,⟨⟨Z505,Z4341,Z505,Z505⟩,⟨(R u124 Z1459 124),(R Z5334 u20 20),(R u124 Z1459 124),(R u124 Z1459 124)⟩,⟨(R u109 Z2321 109),Z6374,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3495,(R (R Z7484 u16 16) u80 80),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3756,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z722,Z4773,Z722,Z722⟩,⟨(R u100 Z1800 100),Z5956,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u49 Z2586 49),(R Z6580 u116 116),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3992,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u29 Z1057 29),(R Z4945 u20 20),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R (R u39 Z2002 39) u47 47),Z6100,(R (R u39 Z2002 39) u47 47),(R (R u39 Z2002 39) u47 47)⟩,⟨(R u113 Z2939 113),(R (R Z6938 u16 16) u80 80),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z366,(R Z4191 u20 20),Z366,Z366⟩,⟨(R (R Z1227 u20 20) u56 56),Z5142,(R (R Z1227 u20 20) u56 56),(R (R Z1227 u20 20) u56 56)⟩,⟨(R Z2210 u47 47),Z6268,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨Z3320,(R (R Z7415 u16 16) u80 80),Z3320,Z3320⟩⟩,⟨⟨Z530,Z4402,Z530,Z530⟩,⟨(R u93 Z1492 93),(R Z5403 u20 20),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2421 109),Z6424,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3546,Z7611,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3795,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4804,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R u100 Z1869 100) u116 116),Z5990,(R (R u100 Z1869 100) u116 116),(R (R u100 Z1869 100) u116 116)⟩,⟨(R (R (R (R Z2653 u20 20) u36 36) u56 56) u60 60),Z6624,(R (R (R (R Z2653 u20 20) u36 36) u56 56) u60 60),(R (R (R (R Z2653 u20 20) u36 36) u56 56) u60 60)⟩⟩,⟨⟨Z277,Z4031,Z277,Z277⟩,⟨Z1107,(R Z4980 u26 26),Z1107,Z1107⟩,⟨(R u120 Z2076 120),Z6140,(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R u63 (R u27 Z3012 27) 63),(R (R Z7075 u16 16) u80 80),(R u63 (R u27 Z3012 27) 63),(R u63 (R u27 Z3012 27) 63)⟩⟩,⟨⟨(R (R Z405 u80 80) u88 88),Z4229,(R (R Z405 u80 80) u88 88),(R (R Z405 u80 80) u88 88)⟩,⟨Z1348,Z5213,Z1348,Z1348⟩,⟨Z2240,(R (R Z6308 u16 16) u80 80),Z2240,Z2240⟩,⟨Z3359,(R (R Z7436 u16 16) u80 80),Z3359,Z3359⟩⟩,⟨⟨Z567,Z4518,Z567,Z567⟩,⟨(R u93 Z1528 93),Z5474,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R Z2484 u80 80),(R Z6460 u88 88),(R Z2484 u80 80),(R Z2484 u80 80)⟩,Z3617⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3682,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z606,Z4651,Z606,Z606⟩,⟨(R (R Z1656 u80 80) u88 88),(R Z5599 u26 26),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u113 Z2515 113),Z6508,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R Z163 u36 36),Z3861,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z933,Z4870,Z933,Z933⟩,⟨(R Z1949 u46 46),Z6040,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u120 Z2776 120),Z6680,(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨Z300,Z4095,Z300,Z300⟩,⟨Z1149,Z5067,Z1149,Z1149⟩,⟨Z2151,Z6192,Z2151,Z2151⟩,⟨(R u124 (R Z3103 u116 116) 124),(R (R Z7199 u16 16) u80 80),(R u124 (R Z3103 u116 116) 124),(R u124 (R Z3103 u116 116) 124)⟩⟩,⟨⟨Z491,(R Z4296 u20 20),Z491,Z491⟩,⟨(R (R u27 Z1381 27) u31 31),Z5279,(R (R u27 Z1381 27) u31 31),(R (R u27 Z1381 27) u31 31)⟩,⟨(R u124 (R u100 Z2285 100) 124),(R (R Z6340 u16 16) u80 80),(R u124 (R u100 Z2285 100) 124),(R u124 (R u100 Z2285 100) 124)⟩,⟨Z3456,(R (R Z7467 u16 16) u80 80),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3724,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u109 (R u93 Z664 93) 109),Z4753,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R Z1736 u36 36),Z5796,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u113 Z2553 113),Z6552,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u100 Z183 100),Z3930,(R u100 Z183 100),(R u100 Z183 100)⟩,⟨Z1018,Z4922,Z1018,Z1018⟩,⟨(R u39 Z1978 39),Z6074,(R u39 Z1978 39),(R u39 Z1978 39)⟩,⟨(R u120 (R (R Z2889 u88 88) u116 116) 120),Z6772,(R u120 (R (R Z2889 u88 88) u116 116) 120),(R u120 (R (R Z2889 u88 88) u116 116) 120)⟩⟩,⟨⟨(R Z348 u103 103),(R Z4139 u26 26),(R Z348 u103 103),(R Z348 u103 103)⟩,⟨(R Z1196 u88 88),Z5104,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2186,(R (R Z6233 u16 16) u80 80),Z2186,Z2186⟩,⟨(R u63 (R (R (R Z3237 u31 31) u47 47) u61 61) 63),Z7346,(R u63 (R (R (R Z3237 u31 31) u47 47) u61 61) 63),(R u63 (R (R (R Z3237 u31 31) u47 47) u61 61) 63)⟩⟩,⟨⟨Z509,Z4351,Z509,Z509⟩,⟨(R u29 Z1471 29),(R (R Z5345 u20 20) u26 26),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2325 109),Z6390,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3505,Z7497,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3761,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z750 u31 31) u47 47),Z4779,(R (R Z750 u31 31) u47 47),(R (R Z750 u31 31) u47 47)⟩,⟨(R u100 Z1848 100),Z5964,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u49 Z2591 49),Z6588,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z251,Z4007,Z251,Z251⟩,⟨(R u93 Z1077 93),(R Z4953 u26 26),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u39 Z2034 39),(R (R Z6110 u16 16) u80 80),(R u39 Z2034 39),(R u39 Z2034 39)⟩,⟨(R u62 Z2963 62),(R (R Z6945 u16 16) u80 80),(R u62 Z2963 62),(R u62 Z2963 62)⟩⟩,⟨⟨(R Z375 u16 16),Z4196,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R u93 Z1286 93),Z5172,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2223,Z6278,Z2223,Z2223⟩,⟨Z3326,(R (R Z7422 u16 16) u80 80),Z3326,Z3326⟩⟩,⟨⟨Z543,(R Z4426 u26 26),Z543,Z543⟩,⟨(R u93 Z1496 93),Z5424,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R (R (R Z2457 u16 16) u46 46) u47 47),Z6432,(R (R (R Z2457 u16 16) u46 46) u47 47),(R (R (R Z2457 u16 16) u46 46) u47 47)⟩,⟨Z3572,(R Z7719 u116 116),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3806,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R (R Z905 u20 20) u26 26),(R Z4813 u26 26),(R (R Z905 u20 20) u26 26),(R (R Z905 u20 20) u26 26)⟩,⟨(R u45 (R u39 Z1885 39) 45),Z6004,(R u45 (R u39 Z1885 39) 45),(R u45 (R u39 Z1885 39) 45)⟩,⟨(R Z2705 u61 61),Z6638,(R Z2705 u61 61),(R Z2705 u61 61)⟩⟩,⟨⟨Z284,Z4053,Z284,Z284⟩,⟨Z1116,(R Z4986 u26 26),Z1116,Z1116⟩,⟨(R u45 Z2096 45),(R Z6148 u116 116),(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨(R u124 Z3033 124),Z7099,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨(R u65 Z434 65),Z4236,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1354,(R Z5222 u26 26),Z1354,Z1354⟩,⟨Z2246,(R (R Z6313 u16 16) u80 80),Z2246,Z2246⟩,⟨Z3373,(R (R Z7444 u16 16) u80 80),Z3373,Z3373⟩⟩,⟨⟨Z574,Z4527,Z574,Z574⟩,⟨(R u93 Z1534 93),Z5494,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u49 Z2490 49),(R Z6468 u88 88),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3694,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z614 u80 80),Z4676,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5618 u26 26),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2521 113),Z6520,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R (R Z167 u20 20) u36 36),Z3874,(R (R Z167 u20 20) u36 36),(R (R Z167 u20 20) u36 36)⟩,⟨(R u27 Z954 27),Z4889,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1962,Z6050,Z1962,Z1962⟩,⟨(R u39 Z2803 39),Z6696,(R u39 Z2803 39),(R u39 Z2803 39)⟩⟩,⟨⟨(R u39 Z315 39),Z4104,(R u39 Z315 39),(R u39 Z315 39)⟩,⟨Z1158,(R Z5077 u20 20),Z1158,Z1158⟩,⟨(R Z2158 u46 46),Z6200,(R Z2158 u46 46),(R Z2158 u46 46)⟩,⟨(R u62 Z3169 62),Z7241,(R u62 Z3169 62),(R u62 Z3169 62)⟩⟩,⟨⟨Z497,(R Z4318 u26 26),Z497,Z497⟩,⟨(R u27 Z1419 27),(R Z5313 u20 20),(R u27 Z1419 27),(R u27 Z1419 27)⟩,⟨(R u109 Z2313 109),(R (R Z6345 u16 16) u80 80),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3463,(R (R Z7471 u16 16) u80 80),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3730,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z694 u16 16) u46 46),Z4759,(R (R Z694 u16 16) u46 46),(R (R Z694 u16 16) u46 46)⟩,⟨(R u100 Z1752 100),Z5890,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u113 Z2557 113),Z6561,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u100 Z187 100),Z3979,(R u100 Z187 100),(R u100 Z187 100)⟩,⟨(R (R Z1037 u88 88) u116 116),Z4928,(R (R Z1037 u88 88) u116 116),(R (R Z1037 u88 88) u116 116)⟩,⟨(R u39 Z1984 39),Z6082,(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨(R u49 Z2901 49),(R (R Z6786 u16 16) u80 80),(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨(R Z352 u103 103),Z4155,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1200,Z5110,Z1200,Z1200⟩,⟨Z2191,(R Z6246 u88 88),Z2191,Z2191⟩,⟨(R u63 Z3274 63),(R (R Z7402 u16 16) u80 80),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u27 Z515 27),Z4377,(R u27 Z515 27),(R u27 Z515 27)⟩,⟨(R u93 Z1484 93),(R Z5366 u20 20),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2357 109),Z6408,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3528,(R Z7509 u88 88),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3765,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z773 u80 80),(R Z4788 u20 20),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u100 Z1855 100),(R (R Z5972 u16 16) u80 80),(R u100 Z1855 100),(R u100 Z1855 100)⟩,⟨(R u113 Z2615 113),Z6596,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z262,Z4016,Z262,Z262⟩,⟨Z1095,Z4960,Z1095,Z1095⟩,⟨(R u100 Z2067 100),Z6120,(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨Z2982,Z7011,Z2982,Z2982⟩⟩,⟨⟨Z380,Z4209,Z380,Z380⟩,⟨Z1335,(R (R Z5195 u20 20) u26 26),Z1335,Z1335⟩,⟨Z2230,Z6288,Z2230,Z2230⟩,⟨Z3333,(R (R (R Z7426 u16 16) u80 80) u88 88),Z3333,Z3333⟩⟩,⟨⟨Z556,(R Z4435 u26 26),Z556,Z556⟩,⟨Z1500,(R Z5434 u26 26),Z1500,Z1500⟩,⟨Z2466,Z6440,Z2466,Z2466⟩,⟨Z3591,Z7750,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3813,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z920,Z4820,Z920,Z920⟩,⟨(R Z1920 u103 103),Z6014,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2731,Z6648,Z2731,Z2731⟩⟩,⟨⟨Z288,Z4064,Z288,Z288⟩,⟨Z1127,Z5007,Z1127,Z1127⟩,⟨(R u109 Z2116 109),Z6156,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u124 Z3082 124),(R Z7139 u116 116),(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨Z455,(R Z4260 u20 20),Z455,Z455⟩,⟨Z1358,Z5229,Z1358,Z1358⟩,⟨(R (R Z2266 u36 36) u60 60),(R (R Z6318 u16 16) u80 80),(R (R Z2266 u36 36) u60 60),(R (R Z2266 u36 36) u60 60)⟩,⟨Z3392,(R (R Z7449 u16 16) u80 80),Z3392,Z3392⟩⟩,⟨⟨Z581,Z4532,Z581,Z581⟩,⟨(R (R Z1604 u91 91) u127 127),(R Z5515 u26 26),(R (R Z1604 u91 91) u127 127),(R (R Z1604 u91 91) u127 127)⟩,⟨(R u49 Z2502 49),(R Z6476 u88 88),(R u49 Z2502 49),(R u49 Z2502 49)⟩,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3708,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z618,Z4737,Z618,Z618⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5633 u26 26),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2525 49),Z6534,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z175,Z3879,Z175,Z175⟩,⟨Z972,Z4907,Z972,Z972⟩,⟨Z1969,Z6058,Z1969,Z1969⟩,⟨(R u120 Z2820 120),(R (R Z6716 u16 16) u80 80),(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨Z328,(R Z4126 u20 20),Z328,Z328⟩,⟨(R Z1170 u31 31),Z5088,(R Z1170 u31 31),(R Z1170 u31 31)⟩,⟨Z2176,(R Z6210 u116 116),Z2176,Z2176⟩,⟨(R u62 (R (R Z3181 u46 46) u61 61) 62),(R (R Z7296 u16 16) u80 80),(R u62 (R (R Z3181 u46 46) u61 61) 62),(R u62 (R (R Z3181 u46 46) u61 61) 62)⟩⟩,⟨⟨Z501,Z4327,Z501,Z501⟩,⟨(R u124 Z1454 124),(R Z5322 u20 20),(R u124 Z1454 124),(R u124 Z1454 124)⟩,⟨(R u109 Z2317 109),(R Z6354 u88 88),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3488,(R (R (R Z7477 u16 16) u80 80) u116 116),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3737,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z718 u80 80),(R Z4768 u20 20),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1763,Z5914,Z1763,Z1763⟩,⟨(R u49 Z2576 49),Z6572,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u1 Z206 1),(R Z3987 u20 20),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R (R Z1041 u88 88) u116 116),(R Z4938 u20 20),(R (R Z1041 u88 88) u116 116),(R (R Z1041 u88 88) u116 116)⟩,⟨(R u39 Z1996 39),Z6090,(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R u113 Z2927 113),Z6832,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z359,Z4170,Z359,Z359⟩,⟨Z1215,(R Z5121 u26 26),Z1215,Z1215⟩,⟨Z2203,Z6258,Z2203,Z2203⟩,⟨(R u120 Z3310 120),(R (R Z7406 u16 16) u80 80),(R u120 Z3310 120),(R u120 Z3310 120)⟩⟩,⟨⟨(R u27 Z522 27),Z4385,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u93 Z1488 93),(R Z5384 u20 20),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2364 109),Z6416,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3538,(R Z7533 u116 116),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3773,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z4794 u20 20),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R u100 Z1865 100) u116 116),(R Z5982 u88 88),(R (R u100 Z1865 100) u116 116),(R (R u100 Z1865 100) u116 116)⟩,⟨(R (R (R Z2649 u36 36) u56 56) u60 60),(R Z6608 u116 116),(R (R (R Z2649 u36 36) u56 56) u60 60),(R (R (R Z2649 u36 36) u56 56) u60 60)⟩⟩,⟨⟨Z268,Z4027,Z268,Z268⟩,⟨Z1101,Z4970,Z1101,Z1101⟩,⟨(R u120 Z2072 120),Z6132,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨Z2992,(R (R Z7069 u16 16) u80 80),Z2992,Z2992⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z4219,(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1343,(R Z5203 u20 20),Z1343,Z1343⟩,⟨Z2236,(R (R (R Z6301 u16 16) u80 80) u88 88),Z2236,Z2236⟩,⟨Z3351,(R (R (R Z7430 u16 16) u80 80) u88 88),Z3351,Z3351⟩⟩,⟨⟨(R Z562 u91 91),(R Z4449 u26 26),(R Z562 u91 91),(R Z562 u91 91)⟩,⟨(R u29 Z1508 29),Z5455,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨Z2473,(R Z6452 u88 88),Z2473,Z2473⟩,⟨Z3613,(R Z7797 u116 116),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3823,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z924,(R Z4831 u26 26),Z924,Z924⟩,⟨Z1934,Z6022,Z1934,Z1934⟩,⟨(R u62 Z2751 62),(R Z6658 u116 116),(R u62 Z2751 62),(R u62 Z2751 62)⟩⟩,⟨⟨Z292,(R Z4070 u26 26),Z292,Z292⟩,⟨Z1140,Z5036,Z1140,Z1140⟩,⟨Z2136,Z6168,Z2136,Z2136⟩,⟨(R u124 Z3090 124),Z7181,(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩,⟨⟨Z472,(R Z4270 u20 20),Z472,Z472⟩,⟨(R u27 Z1364 27),(R Z5240 u26 26),(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨Z2272,(R (R Z6324 u16 16) u80 80),Z2272,Z2272⟩,⟨Z3417,(R (R Z7453 u16 16) u80 80),Z3417,Z3417⟩⟩,⟨⟨(R Z590 u16 16),Z4536,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R Z1628 u31 31),Z5536,(R Z1628 u31 31),(R Z1628 u31 31)⟩,⟨(R u113 Z2507 113),(R Z6486 u88 88),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3649⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39026 ok39026)
