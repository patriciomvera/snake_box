import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1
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
private def s36401 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162391) (lf 57349) (lf 57349)) (node (lf 156136825651212) (lf 1135014320024813612) (lf 156136825651212) (lf 156136825651212)) (node (lf 1466539) (lf 8264925065921484406828) (lf 1466539) (lf 1466539)) (node (lf 761933) (lf 6125057697579801018376) (lf 761933) (lf 761933))) (node (node (lf 13355901063) (lf 3178821) (lf 13355901063) (lf 13355901063)) (node (lf 10920940896786378440740) (lf 1008923977362178134) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 1663171) (lf 7896125303430559924288) (lf 1663171) (lf 1663171)) (node (lf 6778560549) (lf 7231862348601457147924) (lf 6778560549) (lf 6778560549))) (node (node (lf 9961448981879698046982) (lf 3539325) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 12953428113) (lf 7896125277042280857616) (lf 12953428113) (lf 12953428113)) (node (lf 59928820162573) (lf 10403102742) (lf 59928820162573) (lf 59928820162573)) (node (lf 909415) (lf 130857453863016) (lf 909415) (lf 909415))) (node (node (lf 30238650327059) (lf 1008913529116033048) (lf 30238650327059) (lf 30238650327059)) (node (lf 105015777091751) (lf 6715389548831227346974) (lf 105015777091751) (lf 105015777091751)) (node (lf 1098999269854576788) (lf 1130537659237564472) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 2072827) (lf 1153035866970128452) (lf 2072827) (lf 2072827)))) (node (node (node (lf 1335431) (lf 3473695) (lf 1335431) (lf 1335431)) (node (lf 417827) (lf 1135014320159031342) (lf 417827) (lf 417827)) (node (lf 8389107757) (lf 7896125292435443646508) (lf 8389107757) (lf 8389107757)) (node (lf 1843423) (lf 1153056753664835592) (lf 1843423) (lf 1843423))) (node (node (lf 9731907717) (lf 3539277) (lf 9731907717) (lf 9731907717)) (node (lf 33538124849165) (lf 8264825971336519286800) (lf 33538124849165) (lf 33538124849165)) (node (lf 1468229558381068294) (lf 828747552714588168) (lf 1468229558381068294) (lf 1468229558381068294)) (node (lf 7449927719) (lf 108862657576996) (lf 7449927719) (lf 7449927719))) (node (node (lf 6420178585566483398790) (lf 107212047712272) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 1482805) (lf 810731499300388888) (lf 1482805) (lf 1482805)) (node (lf 16040730823) (lf 13959913552) (lf 16040730823) (lf 16040730823)) (node (lf 16577896691) (lf 7969741127546529169444) (lf 16577896691) (lf 16577896691))) (node (node (lf 118209782161559) (lf 918821190502998046) (lf 118209782161559) (lf 118209782161559)) (node (lf 9076653868811560468630) (lf 8264952079822667284510) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 122610110881943) (lf 1130538759688732742) (lf 122610110881943) (lf 122610110881943)) (lf 9445872513899808129212))) (node (node (node (lf 2483200005) (lf 3424553) (lf 2483200005) (lf 2483200005)) (node (lf 99517413499013) (lf 864791194952532022) (lf 99517413499013) (lf 99517413499013)) (node (lf 4228243487) (lf 9297978763947629002798) (lf 4228243487) (lf 4228243487)) (node (lf 123709890961617) (lf 7231862344203410636812) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 1140957189) (lf 3440993) (lf 1140957189) (lf 1140957189)) (node (lf 15906218125) (lf 963849490866176016) (lf 15906218125) (lf 15906218125)) (node (lf 14564253833) (lf 1130484879725854732) (lf 14564253833) (lf 14564253833)) (node (lf 860201) (lf 135251071254566) (lf 860201) (lf 860201))) (node (node (lf 14026940557) (lf 963849490866135056) (lf 14026940557) (lf 14026940557)) (node (lf 134702591025331) (lf 7527055291976643887128) (lf 134702591025331) (lf 134702591025331)) (node (lf 6510223377) (lf 828752501791981604) (lf 6510223377) (lf 6510223377)) (node (lf 1135041812513980596) (lf 9076689887159191650340) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 31337759301653) (lf 107214597963816) (lf 31337759301653) (lf 31337759301653)) (node (lf 3825639465) (lf 9298167906335885885470) (lf 3825639465) (lf 3825639465)) (node (lf 15101272279) (lf 1130538760896692312) (lf 15101272279) (lf 15101272279)) (lf 3195139))) (node (node (node (lf 2617319431) (lf 3359031) (lf 2617319431) (lf 2617319431)) (node (lf 819750800901554310) (lf 1008911880586788928) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 175926223011896) (lf 9298023803242437673012) (lf 175926223011896) (lf 175926223011896)) (node (lf 1892547) (lf 107761669537806) (lf 1892547) (lf 1892547))) (node (node (lf 918813498284261508) (lf 3391859) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 11745452175) (lf 9297942718657935556624) (lf 11745452175) (lf 11745452175)) (node (lf 1044953874766020744) (lf 828747553117241358) (lf 1044953874766020744) (lf 1044953874766020744)) (node (lf 7315497005) (lf 114362497499206) (lf 7315497005) (lf 7315497005))) (node (node (lf 3556941829) (lf 783709902542848024) (lf 3556941829) (lf 3556941829)) (node (lf 1499191) (lf 7896071238244798824472) (lf 1499191) (lf 1499191)) (node (lf 16443449555) (lf 1130531060959739942) (lf 16443449555) (lf 16443449555)) (node (lf 135805122822326) (lf 9076843010646034153510) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 119309428007063) (lf 878300894926897196) (lf 119309428007063) (lf 119309428007063)) (node (lf 516157) (lf 963870381587218472) (lf 516157) (lf 516157)) (node (lf 1810587) (lf 140754334695542) (lf 1810587) (lf 1810587)) (lf 3178765)))) (node (node (node (node (lf 548871) (lf 3375385) (lf 548871) (lf 548871)) (node (lf 1288081172555022350) (lf 819750793317302307) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 2056363) (lf 7896017206044386557996) (lf 2056363) (lf 2056363)) (node (lf 16980386013) (lf 8781388844198808289288) (lf 16980386013) (lf 16980386013))) (node (node (lf 13745036271621) (lf 3293509) (lf 13745036271621) (lf 13745036271621)) (node (lf 3154485291) (lf 1135024766928781398) (lf 3154485291) (lf 3154485291)) (node (lf 1459208065340948484) (lf 9298122889031309770816) (lf 1459208065340948484) (lf 1459208065340948484)) (node (lf 15638241445) (lf 1153051256911921172) (lf 15638241445) (lf 15638241445))) (node (node (lf 87420906365063) (lf 3441023) (lf 87420906365063) (lf 87420906365063)) (node (lf 105564794618000) (lf 9298122862643030704144) (lf 105564794618000) (lf 105564794618000)) (node (lf 100344827885064449117683724) (lf 1107970730551590934) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 131407344877742) (lf 130857722298476) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 84023517438318590189256710) (lf 107212987236382) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 135802102669463) (lf 8264916051025648255006) (lf 135802102669463) (lf 135802102669463)) (node (lf 65426915254343) (lf 936856485035114564) (lf 65426915254343) (lf 65426915254343)) (node (lf 1711436585663037500) (lf 1153051260938453072) (lf 1711436585663037500) (lf 1711436585663037500)))) (node (node (node (lf 1597579) (lf 3195173) (lf 1597579) (lf 1597579)) (node (lf 1466531) (lf 878307492533633076) (lf 1466531) (lf 1466531)) (node (lf 16980123837) (lf 9298122878036193493036) (lf 16980123837) (lf 16980123837)) (node (lf 1826975) (lf 91268860657676) (lf 1826975) (lf 1826975))) (node (node (lf 1138699) (lf 3408215) (lf 1138699) (lf 1138699)) (node (lf 11068532857727317475340) (lf 6420178585559972954128) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 1630343) (lf 972862740790706184) (lf 1630343) (lf 1630343)) (node (lf 16040927463) (lf 129753378816036) (lf 16040927463) (lf 16040927463))) (node (node (lf 44531361898505) (lf 783715955024183312) (lf 44531361898505) (lf 44531361898505)) (node (lf 64324987412517) (lf 1134990677302902808) (lf 64324987412517) (lf 64324987412517)) (node (lf 16040648847) (lf 16846225512) (lf 16040648847) (lf 16040648847)) (node (lf 2007157) (lf 7305739405685070168100) (lf 2007157) (lf 2007157))) (node (node (lf 100615985488007) (lf 1008895937332641822) (lf 100615985488007) (lf 100615985488007)) (node (lf 31339772813337) (lf 7896026205547059920926) (lf 31339772813337) (lf 31339772813337)) (node (lf 9076798002144061571270) (lf 1130531063778312272) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 210014640521278))) (node (node (node (lf 10000343173) (lf 3326251) (lf 10000343173) (lf 10000343173)) (node (lf 1026915284114751620) (lf 963870381587324982) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 12953575599) (lf 9298023799943902789678) (lf 12953575599) (lf 12953575599)) (node (lf 9445746397716005191888) (lf 8560117989505461846028) (lf 9445746397716005191888) (lf 9445746397716005191888))) (node (node (lf 3020005381) (lf 3539297) (lf 3020005381) (lf 3020005381)) (node (lf 1433647) (lf 6715389541134645952528) (lf 1433647) (lf 1433647)) (node (lf 14027366537) (lf 1130504670935449612) (lf 14027366537) (lf 14027366537)) (node (lf 16040960235) (lf 114361557975096) (lf 16040960235) (lf 16040960235))) (node (node (lf 1543675923) (lf 1008885487810928656) (lf 1543675923) (lf 1543675923)) (node (lf 134702859493557) (lf 6715425574329711493144) (lf 134702859493557) (lf 134702859493557)) (node (lf 14027432081) (lf 1044925283906158628) (lf 14027432081) (lf 14027432081)) (node (lf 974935) (lf 9002983975657512042532) (lf 974935) (lf 974935))) (node (node (lf 31337759285257) (lf 112163272884264) (lf 31337759285257) (lf 31337759285257)) (node (lf 4362543129) (lf 963864884028997672) (lf 4362543129) (lf 4362543129)) (node (lf 1843417) (lf 1130537662458789992) (lf 1843417) (lf 1843417)) (lf 3293443))) (node (node (node (lf 4764852231) (lf 3359035) (lf 4764852231) (lf 4764852231)) (node (lf 8486322024707295297670) (lf 1135014321366990912) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12953559225) (lf 8265105214304626065460) (lf 12953559225) (lf 12953559225)) (node (lf 1925283) (lf 127552879132686) (lf 1925283) (lf 1925283))) (node (node (lf 918828891648401540) (lf 3375481) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 16040452263) (lf 7896017190651223769104) (lf 16040452263) (lf 16040452263)) (node (lf 1679563) (lf 1130533258372415502) (lf 1679563) (lf 1679563)) (node (lf 130307900154029) (lf 135253218738246) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 12147925139) (lf 819744752580083736) (lf 12147925139) (lf 12147925139)) (node (lf 30239992635415) (lf 8265060162915189489688) (lf 30239992635415) (lf 30239992635415)) (node (lf 14832836757) (lf 140748629696550) (lf 14832836757) (lf 14832836757)) (node (lf 7986913337) (lf 1153056755678101542) (lf 7986913337) (lf 7986913337))) (node (node (lf 828746454143238280) (lf 864785697394393132) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 516139) (lf 1008911876090232872) (lf 516139) (lf 516139)) (node (lf 1826971) (lf 82472499068936) (lf 1826971) (lf 1826971)) (lf 3211535)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391773) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 999886538786652302) (lf 918829992434565166) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 4362575925) (lf 7527091331768779194412) (lf 4362575925) (lf 4362575925)) (node (lf 1826911) (lf 8707610875103090622472) (lf 1826911) (lf 1826911))) (node (node (lf 9740061023700435124228) (lf 3227975) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 11611234443) (lf 684626310882066448) (lf 11611234443) (lf 11611234443)) (node (lf 13758931077) (lf 9298167931624653324364) (lf 13758931077) (lf 13758931077)) (node (lf 16443547813) (lf 114359276273686) (lf 16443547813) (lf 16443547813))) (node (node (lf 11745239183) (lf 98966985793588) (lf 11745239183) (lf 11745239183)) (node (lf 3691421747) (lf 6420178589958019465240) (lf 3691421747) (lf 3691421747)) (node (lf 130305886822541) (lf 11141341222) (lf 130305886822541) (lf 130305886822541)) (node (lf 7315726417) (lf 135255903092846) (lf 7315726417) (lf 7315726417))) (node (node (lf 87421443301523) (lf 878297595452440606) (lf 87421443301523) (lf 87421443301523)) (node (lf 105015642742935) (lf 7084333437505344225310) (lf 105015642742935) (lf 105015642742935)) (node (lf 65426781003799) (lf 140754334285892) (lf 65426781003799) (lf 65426781003799)) (node (lf 141304224719085) (lf 1153055660864077932) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 1089541) (lf 3326245) (lf 1089541) (lf 1089541)) (node (lf 55528357437477) (lf 963869282075697204) (lf 55528357437477) (lf 55528357437477)) (node (lf 1564735) (lf 7527082325669036064814) (lf 1564735) (lf 1564735)) (node (lf 12986944728738600517712) (lf 127552744914956) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 11476787339) (lf 3359067) (lf 11476787339) (lf 11476787339)) (node (lf 11611234445) (lf 7526983229984559317008) (lf 11611234445) (lf 11611234445)) (node (lf 14027382981) (lf 1130533257969762312) (lf 14027382981) (lf 14027382981)) (node (lf 16577847527) (lf 17181212708) (lf 16577847527) (lf 16577847527))) (node (node (lf 1225023080250851336) (lf 819744752043212816) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 64325255864341) (lf 7084324427007554584600) (lf 64325255864341) (lf 64325255864341)) (node (lf 1071971074081079438) (lf 16846274670) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 7852564533) (lf 9002839860469435924516) (lf 7852564533) (lf 7852564533))) (node (node (lf 6715326495144419672198) (lf 1134993975838007326) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 4362543159) (lf 7896071241543333707806) (lf 4362543159) (lf 4362543159)) (node (lf 9076798002144061472918) (lf 1130538760359821392) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 17249042656))) (node (node (node (lf 11074117765) (lf 3522861) (lf 11074117765) (lf 11074117765)) (node (lf 30239724216359) (lf 1008906378532118582) (lf 30239724216359) (lf 30239724216359)) (node (lf 12819226783) (lf 8265105211006091182126) (lf 12819226783) (lf 12819226783)) (node (lf 106994141370981130044981282) (lf 1153049057351761932) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 95117487743115) (lf 3342691) (lf 95117487743115) (lf 95117487743115)) (node (lf 61027123585063) (lf 8264916043329066860560) (lf 61027123585063) (lf 61027123585063)) (node (lf 15638143185) (lf 1130517865075179532) (lf 15638143185) (lf 15638143185)) (node (lf 9224444023324234301610) (lf 130854232637496) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 12013723795) (lf 1134986279256350736) (lf 12013723795) (lf 12013723795)) (node (lf 134702859460757) (lf 8264952076524132401176) (lf 134702859460757) (lf 134702859460757)) (node (lf 15101206733) (lf 140748495478820) (lf 15101206733) (lf 15101206733)) (node (lf 7986896951) (lf 1153052357497307172) (lf 7986896951) (lf 7986896951))) (node (node (lf 10330428896601853558792) (lf 123151745310760) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 106115288719513) (lf 819750793317302312) (lf 106115288719513) (lf 106115288719513)) (node (lf 761939) (lf 1130534364192292972) (lf 761939) (lf 761939)) (lf 3482023))) (node (node (node (lf 9597689991) (lf 3350935) (lf 9597689991) (lf 9597689991)) (node (lf 31338833174537) (lf 963882483530252364) (lf 31338833174537) (lf 31338833174537)) (node (lf 1153027620231151800) (lf 8265006136212335362102) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1876069) (lf 17181032462) (lf 1876069) (lf 1876069))) (node (node (lf 25839664226311) (lf 3187075) (lf 25839664226311) (lf 25839664226311)) (node (lf 96218744414351) (lf 7527091316375616405520) (lf 96218744414351) (lf 96218744414351)) (node (lf 1663115) (lf 1130504671472320532) (lf 1663115) (lf 1663115)) (node (lf 1135037413930598604) (lf 130855843250256) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 12147925125) (lf 878307490654584856) (lf 12147925125) (lf 12147925125)) (node (lf 93694038668630720082395158) (lf 9298167903037351002136) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 16443482309) (lf 1130517868027969592) (lf 16443482309) (lf 16443482309)) (node (lf 7852597337) (lf 8707908139066776682552) (lf 7852597337) (lf 7852597337))) (node (node (lf 972878684850667656) (lf 963864889196724268) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 1548467) (lf 1008923970718318632) (lf 1548467) (lf 1548467)) (node (lf 2056395) (lf 107761266884616) (lf 2056395) (lf 2056395)) (lf 3408145)))) (node (node (node (node (lf 1335429) (lf 3522845) (lf 1335429) (lf 1335429)) (node (lf 1335331) (lf 1008901984982138926) (lf 1335331) (lf 1335331)) (node (lf 4094074925) (lf 7527136367765052981292) (lf 4094074925) (lf 4094074925)) (node (lf 778327) (lf 1153022668803866632) (lf 778327) (lf 778327))) (node (node (lf 84122371432583) (lf 3244363) (lf 84122371432583) (lf 84122371432583)) (node (lf 8633859947400709554314) (lf 6715299469142098378768) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 13758931077) (lf 10402988040) (lf 13758931077) (lf 13758931077)) (node (lf 7047274567) (lf 1153056754604359702) (lf 7047274567) (lf 7047274567))) (node (node (lf 96217938911367) (lf 734173610343907344) (lf 96217938911367) (lf 96217938911367)) (node (lf 16308936883) (lf 7895918115857467949080) (lf 16308936883) (lf 16308936883)) (node (lf 8707854107422429315212) (lf 13154607172) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 202317388120144) (lf 17181884534) (lf 202317388120144) (lf 202317388120144))) (node (node (lf 100615985504407) (lf 864780749256523806) (lf 100615985504407) (lf 100615985504407)) (node (lf 9076653869361651925158) (lf 9297942726354516951070) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 103367511432038939215151126) (lf 1130531063107223622) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 141304224522429))) (node (node (node (lf 4630585349) (lf 3260711) (lf 4630585349) (lf 4630585349)) (node (lf 88253503491431971867082756) (lf 1008905279020490804) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 532543) (lf 7084369475098456277038) (lf 532543) (lf 532543)) (node (lf 1585320401323098192) (lf 135249326424076) (lf 1585320401323098192) (lf 1585320401323098192))) (node (node (lf 1155085) (lf 3539291) (lf 1155085) (lf 1155085)) (node (lf 11611185293) (lf 783705503087001616) (lf 11611185293) (lf 11611185293)) (node (lf 14564335815) (lf 1130537656016338952) (lf 14564335815) (lf 14564335815)) (node (lf 16577781927) (lf 114360350015526) (lf 16577781927) (lf 16577781927))) (node (node (lf 114908697059469) (lf 864770297789153296) (lf 114908697059469) (lf 114908697059469)) (node (lf 93091568025196665124454420) (lf 9297933715856727310360) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1712209) (lf 2097307) (lf 1712209) (lf 1712209)) (node (lf 139104664576181) (lf 7969876235535350530084) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 7896026205551489900678) (lf 95668450738216) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 35737953542185) (lf 8265060166213724373022) (lf 35737953542185) (lf 35737953542185)) (node (lf 53332287348761) (lf 1130533263338471512) (lf 53332287348761) (lf 53332287348761)) (lf 17248813248))) (node (node (node (lf 7231862348606289805445) (lf 3506479) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 88859811120682653817520134) (lf 918839888039215168) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1441187619047702584) (lf 8264961099116549947444) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1876163) (lf 8559964868217642598414) (lf 1876163) (lf 1876163))) (node (node (lf 112709673787525) (lf 3457393) (lf 112709673787525) (lf 112709673787525)) (node (lf 11142328842320922066958) (lf 7084333429808762830864) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 1044953874766020804) (lf 1130537656284774412) (lf 1044953874766020804) (lf 1044953874766020804)) (node (lf 7315693645) (lf 114362363281476) (lf 7315693645) (lf 7315693645))) (node (node (lf 1677893651) (lf 878288798956634136) (lf 1677893651) (lf 1677893651)) (node (lf 9002857885867424759956) (lf 7896026202248525037592) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1761491) (lf 1130511269750145062) (lf 1761491) (lf 1761491)) (node (lf 135805928259798) (lf 1153022670817132582) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 84122774184073) (lf 783720896249823267) (lf 84122774184073) (lf 84122774184073)) (node (lf 864792845495992472) (lf 1008901980485435432) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 1827037) (lf 1108016360619688046) (lf 1827037) (lf 1827037)) (lf 3178761))) (node (node (node (lf 10134610055) (lf 3473729) (lf 10134610055) (lf 10134610055)) (node (lf 57728185999397) (lf 1135019267223158860) (lf 57728185999397) (lf 57728185999397)) (node (lf 614467) (lf 9298077847537477845046) (lf 614467) (lf 614467)) (node (lf 7315693637) (lf 114359142055956) (lf 7315693637) (lf 7315693637))) (node (node (lf 9961376916589078724614) (lf 3416479) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 8781505959233624260750) (lf 7527136352371890192400) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 51132727140421) (lf 1130531059751780372) (lf 51132727140421) (lf 51132727140421)) (node (lf 9298226494919463764140) (lf 134154915053656) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 30238650343447) (lf 963853888912908312) (lf 30238650343447) (lf 30238650343447)) (node (lf 93696104730989123407757334) (lf 1008893184392364062) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 990910679371776148) (lf 1130531062167699512) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 1693418338862825528) (lf 1153051259327840312) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 1269899) (lf 1008900880973979692) (lf 1269899) (lf 1269899)) (node (lf 1564851) (lf 6715398563727063498796) (lf 1564851) (lf 1564851)) (node (lf 6510321741) (lf 129751499767816) (lf 6510321741) (lf 6510321741)) (lf 3522833))))) (node (node (node (node (node (lf 90117) (lf 3211543) (lf 90117) (lf 90117)) (node (lf 1279072875734794252) (lf 810743593928343587) (lf 1279072875734794252) (lf 1279072875734794252)) (node (lf 1466523) (lf 9297942734051098345516) (lf 1466523) (lf 1466523)) (node (lf 1024093) (lf 6789140484234552836104) (lf 1024093) (lf 1024093))) (node (node (lf 13356032135) (lf 3195205) (lf 13356032135) (lf 13356032135)) (node (lf 10920940896786378440712) (lf 1135024762163740707) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 1728707) (lf 8265060184905422045248) (lf 1728707) (lf 1728707)) (node (lf 15906709733) (lf 7969732111551181389844) (lf 15906709733) (lf 15906709733))) (node (node (lf 87420906365067) (lf 3359103) (lf 87420906365067) (lf 87420906365067)) (node (lf 105564794618000) (lf 8265060158517142978576) (lf 105564794618000) (lf 105564794618000)) (node (lf 59928551661581) (lf 738675561106538518) (lf 59928551661581) (lf 59928551661581)) (node (lf 909359) (lf 134155988795496) (lf 909359) (lf 909359))) (node (node (lf 47830836371475) (lf 1134996726496591896) (lf 47830836371475) (lf 47830836371475)) (node (lf 135802505339063) (lf 7084324430306089467934) (lf 135802505339063) (lf 135802505339063)) (node (lf 1761367) (lf 1130538758749208632) (lf 1761367) (lf 1761367)) (node (lf 2056435) (lf 8707908152260916215888) (lf 2056435) (lf 2056435)))) (node (node (node (lf 1597575) (lf 3490079) (lf 1597575) (lf 1597575)) (node (lf 1351843) (lf 819754099167117364) (lf 1351843) (lf 1351843)) (node (lf 1024061) (lf 8265060173910305767468) (lf 1024061) (lf 1024061)) (node (lf 15101321375) (lf 78074720927756) (lf 15101321375) (lf 15101321375))) (node (node (lf 10268778629) (lf 3178833) (lf 10268778629) (lf 10268778629)) (node (lf 59926403915789) (lf 9297843639466133225488) (lf 59926403915789) (lf 59926403915789)) (node (lf 12027736550504384708614) (lf 1130504670667014152) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7986798663) (lf 114360215797796) (lf 7986798663) (lf 7986798663))) (node (node (lf 1187857) (lf 774698303698001936) (lf 1187857) (lf 1187857)) (node (lf 31339638579237) (lf 864774695634141208) (lf 31339638579237) (lf 31339638579237)) (node (lf 14027382927) (lf 16846028880) (lf 14027382927) (lf 14027382927)) (node (lf 16577880275) (lf 8560036937906308562980) (lf 16577880275) (lf 16577880275))) (node (node (lf 100615985488019) (lf 918841536971112478) (lf 100615985488019) (lf 100615985488019)) (node (lf 1515577) (lf 9297969747952281223198) (lf 1515577) (lf 1515577)) (node (lf 135804250415303) (lf 140754334302278) (lf 135804250415303) (lf 135804250415303)) (lf 9335178535360133824700))) (node (node (node (lf 4630683653) (lf 3457321) (lf 4630683653) (lf 4630683653)) (node (lf 125906229502117) (lf 864791188510081078) (lf 125906229502117) (lf 125906229502117)) (node (lf 516143) (lf 7527136368864564609070) (lf 516143) (lf 516143)) (node (lf 141302345474265) (lf 7305649320498383061004) (lf 141302345474265) (lf 141302345474265))) (node (node (lf 3020038157) (lf 3473761) (lf 3020038157) (lf 3020038157)) (node (lf 130304812884133) (lf 1008885487810969616) (lf 130304812884133) (lf 130304812884133)) (node (lf 15637995657) (lf 10403020812) (lf 15637995657) (lf 15637995657)) (node (lf 15638249700) (lf 17181229094) (lf 15638249700) (lf 15638249700))) (node (node (lf 14026940553) (lf 963859940119330832) (lf 14026940553) (lf 14026940553)) (node (lf 99517816152213) (lf 7895990173451506008088) (lf 99517816152213) (lf 99517816152213)) (node (lf 1513262256791060496) (lf 1130504672546062372) (lf 1513262256791060496) (lf 1513262256791060496)) (node (lf 2023543) (lf 1153030367264423972) (lf 2023543) (lf 2023543))) (node (node (lf 48929945346069) (lf 105564055535656) (lf 48929945346069) (lf 48929945346069)) (node (lf 3825639449) (lf 810742494416699432) (lf 3825639449) (lf 3825639449)) (node (lf 1777879) (lf 1130533264412213352) (lf 1777879) (lf 1777879)) (lf 3219847))) (node (node (node (lf 4764803079) (lf 3408183) (lf 4764803079) (lf 4764803079)) (node (lf 1035927981531652258) (lf 1008911876090257472) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 12953575609) (lf 7896125296833490157620) (lf 12953575609) (lf 12953575609)) (node (lf 1892515) (lf 108861181181966) (lf 1892515) (lf 1892515))) (node (node (lf 7527046280383705464964) (lf 3424627) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 16040452267) (lf 6715425569931664982032) (lf 16040452267) (lf 16040452267)) (node (lf 1044953874766004360) (lf 1130512367651176462) (lf 1044953874766004360) (lf 1044953874766004360)) (node (lf 68726792233005) (lf 118760544075846) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 10182836929063844724740) (lf 878297595049787416) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 31339772698647) (lf 8265006119719660945432) (lf 31339772698647) (lf 31339772698647)) (node (lf 14564352149) (lf 1130533259983028262) (lf 14564352149) (lf 14564352149)) (node (lf 1112522164304265398) (lf 1153049059096592422) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 101715094446217) (lf 819749701120606252) (lf 101715094446217) (lf 101715094446217)) (node (lf 499763) (lf 1008906378532012072) (lf 499763) (lf 499763)) (node (lf 1827027) (lf 76974940848136) (lf 1827027) (lf 1827027)) (lf 3195149)))) (node (node (node (node (lf 155659) (lf 3408153) (lf 155659) (lf 155659)) (node (lf 1288081174635470870) (lf 819750800632234030) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 2056347) (lf 8264952087519248678956) (lf 2056347) (lf 2056347)) (node (lf 1810637) (lf 1153011673687425032) (lf 1810637) (lf 1810637))) (node (node (lf 22541129293829) (lf 3342661) (lf 22541129293829) (lf 22541129293829)) (node (lf 7181017131) (lf 1135030259721961539) (lf 7181017131) (lf 7181017131)) (node (lf 11953940561512599404548) (lf 9298167925027583557696) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 16443613413) (lf 90170020102166) (lf 16443613413) (lf 16443613413))) (node (node (lf 9731956871) (lf 3473791) (lf 9731956871) (lf 9731956871)) (node (lf 12886327440) (lf 9298167898639304491024) (lf 12886327440) (lf 12886327440)) (node (lf 100344827939109294114947084) (lf 1130538756467507222) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7449976937) (lf 135255768875116) (lf 7449976937) (lf 7449976937))) (node (node (lf 84023517546408279848181778) (lf 774708756708950046) (lf 84023517546408279848181778) (lf 84023517546408279848181778)) (node (lf 100617327796375) (lf 9297933719155262193694) (lf 100617327796375) (lf 100617327796375)) (node (lf 48934106488855) (lf 1130522266879852612) (lf 48934106488855) (lf 48934106488855)) (node (lf 1711436585662906428) (lf 1153051262549065832) (lf 1711436585662906428) (lf 1711436585662906428)))) (node (node (node (lf 1335443) (lf 3227941) (lf 1335443) (lf 1335443)) (node (lf 1351717) (lf 918833290969448500) (lf 1351717) (lf 1351717)) (node (lf 12685058221) (lf 9298167914032467279916) (lf 12685058221) (lf 12685058221)) (node (lf 1843297) (lf 101164465455116) (lf 1843297) (lf 1843297))) (node (node (lf 1006739467) (lf 3424599) (lf 1006739467) (lf 1006739467)) (node (lf 11068532865973856059404) (lf 6641539514444890226704) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 15503909063) (lf 1130522262853320712) (lf 15503909063) (lf 15503909063)) (node (lf 16577798375) (lf 130852890460196) (lf 16577798375) (lf 16577798375))) (node (node (lf 44531361882121) (lf 878297594512916496) (lf 44531361882121) (lf 44531361882121)) (node (lf 64324987412501) (lf 6420241640352802766872) (lf 64324987412501) (lf 64324987412501)) (node (lf 16040845455) (lf 15838961772) (lf 16040845455) (lf 16040845455)) (node (lf 7852679221) (lf 7969822192339821985828) (lf 7852679221) (lf 7852679221))) (node (node (lf 118208171532423) (lf 1008893184392585246) (lf 118208171532423) (lf 118208171532423)) (node (lf 3825655861) (lf 8264961087021922041886) (lf 3825655861) (lf 3825655861)) (node (lf 8191327264458147414166) (lf 1130533262801600592) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 210014103650366))) (node (node (node (lf 11074084997) (lf 3375405) (lf 11074084997) (lf 11074084997)) (node (lf 1026919682161262724) (lf 963877534855512118) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 12953575583) (lf 7896125293534955274286) (lf 12953575583) (lf 12953575583)) (node (lf 1013431976714764496) (lf 8560226075896518934540) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 5167489029) (lf 3162467) (lf 5167489029) (lf 5167489029)) (node (lf 25841409253391) (lf 7084324422609508073488) (lf 25841409253391) (lf 25841409253391)) (node (lf 15638143173) (lf 882790748511567884) (lf 15638143173) (lf 15638143173)) (node (lf 15906726091) (lf 118759604551736) (lf 15906726091) (lf 15906726091))) (node (node (lf 3422740499) (lf 1008895936393117712) (lf 3422740499) (lf 3422740499)) (node (lf 101716973625493) (lf 7084360455804573614104) (lf 101716973625493) (lf 101716973625493)) (node (lf 1843409) (lf 1130533259848810532) (lf 1843409) (lf 1843409)) (node (lf 974903) (lf 9076770951952484466724) (lf 974903) (lf 974903))) (node (node (lf 48929945329673) (lf 117660831105064) (lf 48929945329673) (lf 48929945329673)) (node (lf 3825541145) (lf 1008900880973791272) (lf 3825541145) (lf 3825541145)) (node (lf 15101272217) (lf 1108013062084804712) (lf 15101272217) (lf 15101272217)) (lf 3326211))) (node (node (node (lf 2617434119) (lf 3391803) (lf 2617434119) (lf 2617434119)) (node (lf 31338833174565) (lf 963882476215304227) (lf 31338833174565) (lf 31338833174565)) (node (lf 141300197728441) (lf 9298167918430513791028) (lf 141300197728441) (lf 141300197728441)) (node (lf 1990851) (lf 129751902421006) (lf 1990851) (lf 1990851))) (node (node (lf 1171471) (lf 3408249) (lf 1171471) (lf 1171471)) (node (lf 12819226767) (lf 8264952072126085890064) (lf 12819226767) (lf 12819226767)) (node (lf 15772262603) (lf 10403086356) (lf 15772262603) (lf 15772262603)) (node (lf 139104127590605) (lf 17181491270) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 99516071190661) (lf 819738699561877528) (lf 99516071190661) (lf 99516071190661)) (node (lf 65424633258023) (lf 9298077831044803428376) (lf 65424633258023) (lf 65424633258023)) (node (lf 16443449541) (lf 140754334040102) (lf 16443449541) (lf 16443449541)) (node (lf 7986815065) (lf 8560226100085774745656) (lf 7986815065) (lf 7986815065))) (node (node (lf 972861642219094152) (lf 918828892922937388) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 417835) (lf 963882476215304232) (lf 417835) (lf 417835)) (node (lf 1728715) (lf 90169080578056) (lf 1728715) (lf 1728715)) (lf 3244303)))) (node (node (node (node (lf 1106053) (lf 3440925) (lf 1106053) (lf 1106053)) (node (lf 999903581552459926) (lf 963865983540641827) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 4362575917) (lf 7896026213243641315372) (lf 4362575917) (lf 4362575917)) (node (lf 6510338135) (lf 1153012773199069192) (lf 6510338135) (lf 6510338135))) (node (node (lf 9740061028098481635332) (lf 3260743) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 15772000427) (lf 6346364587667236257808) (lf 15772000427) (lf 15772000427)) (node (lf 1876165) (lf 9298167937122211463254) (lf 1876165) (lf 1876165)) (node (lf 15369543845) (lf 135249997512726) (lf 15369543845) (lf 15369543845))) (node (node (lf 96217938911371) (lf 112163272884259) (lf 96217938911371) (lf 96217938911371)) (node (lf 3557187603) (lf 6641539518842936737816) (lf 3557187603) (lf 3557187603)) (node (lf 8707854109071898132676) (lf 16845684774) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 202317522370664) (lf 17181818990) (lf 202317522370664) (lf 202317522370664))) (node (node (lf 100615582834835) (lf 810737553727979550) (lf 100615582834835) (lf 100615582834835)) (node (lf 135802505322663) (lf 7527055295275178770462) (lf 135802505322663) (lf 135802505322663)) (node (lf 65426780905495) (lf 1130517868967493702) (lf 65426780905495) (lf 65426780905495)) (node (lf 141304224719069) (lf 1153056760509939822) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 872488965) (lf 3162407) (lf 872488965) (lf 872488965)) (node (lf 55528894308389) (lf 963877534721294388) (lf 55528894308389) (lf 55528894308389)) (node (lf 4362592311) (lf 7896017207143898185774) (lf 4362592311) (lf 4362592311)) (node (lf 1585320401457348696) (lf 129751768203276) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 13624270987) (lf 3391835) (lf 13624270987) (lf 13624270987)) (node (lf 15906218155) (lf 7895918111459421437968) (lf 15906218155) (lf 15906218155)) (node (lf 14564253893) (lf 1071941932593037320) (lf 14564253893) (lf 14564253893)) (node (lf 16040911047) (lf 101166210285606) (lf 16040911047) (lf 16040911047))) (node (node (lf 1225023080250834952) (lf 878301992559493136) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 64324987297813) (lf 7527046284777389129752) (lf 64324987297813) (lf 64324987297813)) (node (lf 1071978771065159822) (lf 16375832692) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 68727329300533) (lf 9076626836764408348708) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 7895918115861830975622) (lf 1135014319085289502) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 31339772715033) (lf 8265006123018195828766) (lf 31339772715033) (lf 31339772715033)) (node (lf 9076798001593970114710) (lf 140754334384208) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 17249042624))) (node (node (node (lf 13221601413) (lf 3359023) (lf 13221601413) (lf 13221601413)) (node (lf 56628540203047) (lf 1008913531129298998) (lf 56628540203047) (lf 56628540203047)) (node (lf 864796144030826654) (lf 9298122879135705120814) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1892581) (lf 1153051256375050252) (lf 1892581) (lf 1892581))) (node (node (lf 112709673787531) (lf 3285391) (lf 112709673787531) (lf 112709673787531)) (node (lf 61026049777679) (lf 9297933711458680799248) (lf 61026049777679) (lf 61026049777679)) (node (lf 14564335753) (lf 1044920335097200652) (lf 14564335753) (lf 14564335753)) (node (lf 1941613) (lf 134152767569976) (lf 1941613) (lf 1941613))) (node (node (lf 14161207443) (lf 1134996725959720976) (lf 14161207443) (lf 14161207443)) (node (lf 134702322458773) (lf 9297969744653746339864) (lf 134702322458773) (lf 134702322458773)) (node (lf 14027432081) (lf 140754334023716) (lf 14027432081) (lf 14027432081)) (node (lf 7986667575) (lf 1153056755543883812) (lf 7986667575) (lf 7986667575))) (node (node (lf 10330573028832560988180) (lf 123158389325864) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 106115288703129) (lf 864786790262095912) (lf 106115288703129) (lf 106115288703129)) (node (lf 761931) (lf 1130537662727225452) (lf 761931) (lf 761931)) (lf 3514795))) (node (node (node (lf 10134560903) (lf 3375425) (lf 10134560903) (lf 10134560903)) (node (lf 57728185999399) (lf 1008918477656555596) (lf 57728185999399) (lf 57728185999399)) (node (lf 1597507) (lf 9298023804341949300790) (lf 1597507) (lf 1597507)) (node (lf 7047258181) (lf 1153022669206519822) (lf 7047258181) (lf 7047258181))) (node (node (lf 25840603766799) (lf 3219847) (lf 25840603766799) (lf 25840603766799)) (node (lf 131403384971431) (lf 7896026197850478526480) (lf 131403384971431) (lf 131403384971431)) (node (lf 1679437) (lf 1130512368053829652) (lf 1679437) (lf 1679437)) (node (lf 1135037413930598572) (lf 135253889826896) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 810731505810817156) (lf 918823944382414872) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 93696104730989123407855654) (lf 774706000279437342) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 16443482261) (lf 972878684984377400) (lf 16443482261) (lf 16443482261)) (node (lf 7852597305) (lf 8781695115361749106744) (lf 7852597305) (lf 7852597305))) (node (node (lf 972878684850651272) (lf 963877534184423468) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 1548459) (lf 1135024762163740712) (lf 1548459) (lf 1548459)) (node (lf 1663131) (lf 108860778528776) (lf 1663131) (lf 1663131)) (lf 3440913)))) (node (node (node (node (lf 1597573) (lf 3359007) (lf 1597573) (lf 1597573)) (node (lf 303139) (lf 1008901980485607470) (lf 303139) (lf 303139)) (node (lf 499765) (lf 7896071249239915102252) (lf 499765) (lf 499765)) (node (lf 6376054815) (lf 8707908112678497615880) (lf 6376054815) (lf 6376054815))) (node (node (lf 9731907719) (lf 3391821) (lf 9731907719) (lf 9731907719)) (node (lf 1417261) (lf 7084234350616960499728) (lf 1417261) (lf 1417261)) (node (lf 1630279) (lf 16845438984) (lf 1630279) (lf 1630279)) (node (lf 7047274535) (lf 91270471270436) (lf 7047274535) (lf 7047274535))) (node (node (lf 10671480967) (lf 711647910458277904) (lf 10671480967) (lf 10671480967)) (node (lf 12282388627) (lf 8264852997332330070040) (lf 12282388627) (lf 12282388627)) (node (lf 8707854109071898083468) (lf 16845930564) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7986913395) (lf 6789149506826970382372) (lf 7986913395) (lf 7986913395))) (node (node (lf 118208171548823) (lf 864777994370547742) (lf 118208171548823) (lf 118208171548823)) (node (lf 9076653869361651925142) (lf 7084360459103108497438) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 103367511432038389123694614) (lf 1130533262130511942) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 9445872513900345131228))) (node (node (node (lf 1409392645) (lf 3309863) (lf 1409392645) (lf 1409392645)) (node (lf 88255274378863047984037892) (lf 1008913530995081268) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 4228309039) (lf 7527091332868290822190) (lf 4228309039) (lf 4228309039)) (node (lf 123710025179345) (lf 17181016076) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 1140957195) (lf 3318163) (lf 1140957195) (lf 1140957195)) (node (lf 15906218149) (lf 819734300642836496) (lf 15906218149) (lf 15906218149)) (node (lf 15638077639) (lf 1107970729612066824) (lf 15638077639) (lf 15638077639)) (node (lf 15503777959) (lf 118758396592166) (lf 15503777959) (lf 15503777959))) (node (node (lf 9731956873) (lf 878307490117713936) (lf 9731956873) (lf 9731956873)) (node (lf 93091568025198314593222676) (lf 6641611576436974796824) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 6510223437) (lf 2097403) (lf 6510223437) (lf 6510223437)) (node (lf 16980549861) (lf 7969885242734605287460) (lf 16980549861) (lf 16980549861))) (node (node (lf 7896026205551422750854) (lf 107214061027368) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 35737953542169) (lf 9298077834343338311710) (lf 35737953542169) (lf 35737953542169)) (node (lf 5973401625) (lf 1071975468972752984) (lf 5973401625) (lf 5973401625)) (lf 141304157438144))) (node (node (node (lf 1105927) (lf 3375413) (lf 1105927) (lf 1105927)) (node (lf 88859811120685952352403462) (lf 963875879145439267) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1441187619047702584) (lf 7527136372163099492404) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1876131) (lf 90169483231246) (lf 1876131) (lf 1876131))) (node (node (lf 112711552868493) (lf 3482023) (lf 112711552868493) (lf 112711552868493)) (node (lf 11142328850567594852366) (lf 7527055287578597376016) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 972891882010476680) (lf 10403037198) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 7315693613) (lf 130855037943876) (lf 7315693613) (lf 7315693613))) (node (node (lf 3556941843) (lf 774708756306296856) (lf 3556941843) (lf 3556941843)) (node (lf 9002839869819446395028) (lf 8264961083723387158552) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1990867) (lf 1130512369261789222) (lf 1990867) (lf 1990867)) (node (lf 135805928259766) (lf 8560262118987189125158) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 101715094462613) (lf 783720904101576748) (lf 101715094462613) (lf 101715094462613)) (node (lf 101717040857240) (lf 1135002771930857512) (lf 101717040857240) (lf 101717040857240)) (node (lf 1810643) (lf 1130538762373087342) (lf 1810643) (lf 1810643)) (lf 3211529))) (node (node (node (lf 11208351879) (lf 3506497) (lf 11208351879) (lf 11208351879)) (node (lf 57727112224777) (lf 1135019269370642508) (lf 57727112224777) (lf 57727112224777)) (node (lf 680003) (lf 8265105215404137693238) (lf 680003) (lf 680003)) (node (lf 7315693605) (lf 129752305074196) (lf 7315693605) (lf 7315693605))) (node (node (lf 9961448974183116652550) (lf 3441021) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 12953444525) (lf 7896071233846752313360) (lf 12953444525) (lf 12953444525)) (node (lf 59928820162629) (lf 1130533258775068692) (lf 59928820162629) (lf 59928820162629)) (node (lf 1135037413527748780) (lf 135254426697816) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 47830836387863) (lf 963877532842246168) (lf 47830836387863) (lf 47830836387863)) (node (lf 101717107957927) (lf 1134993975837786142) (lf 101717107957927) (lf 101717107957927)) (node (lf 1098999269854691476) (lf 1130533261190987832) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 1693418338862694456) (lf 1153052358839484472) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 156134677839884) (lf 1008913530458210348) (lf 156134677839884) (lf 156134677839884)) (node (lf 1564843) (lf 7084333445201925619756) (lf 1564843) (lf 1564843)) (node (lf 8389402717) (lf 130851011411976) (lf 8389402717) (lf 8389402717)) (lf 3178773))))) (node (node (node (node (node (lf 90119) (lf 3227927) (lf 90119) (lf 90119)) (node (lf 1302559) (lf 810743601377476654) (lf 1302559) (lf 1302559)) (node (lf 2056371) (lf 7084360466799689891884) (lf 2056371) (lf 2056371)) (node (lf 1843421) (lf 8560027915313891016712) (lf 1843421) (lf 1843421))) (node (node (lf 7305658333200028598407) (lf 3227973) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 10920940896786378424328) (lf 1135024764781297750) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 1613893) (lf 9298077853035035983936) (lf 1613893) (lf 1613893)) (node (lf 16443580645) (lf 8560027921910960783380) (lf 16443580645) (lf 16443580645))) (node (node (lf 96216999387275) (lf 3383707) (lf 96216999387275) (lf 96216999387275)) (node (lf 12886327468) (lf 9298077826646756917264) (lf 12886327468) (lf 12886327468)) (node (lf 100344827939109294114947140) (lf 1130494776001740822) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16040943791) (lf 135255500439656) (lf 16040943791) (lf 16040943791))) (node (node (lf 30238650327047) (lf 1135014318682636312) (lf 30238650327047) (lf 30238650327047)) (node (lf 101717107859607) (lf 7527046288075924013086) (lf 101717107859607) (lf 101717107859607)) (node (lf 48934106587207) (lf 140754334187576) (lf 48934106587207) (lf 48934106587207)) (node (lf 2056427) (lf 8781695128555888640080) (lf 2056427) (lf 2056427)))) (node (node (node (lf 1204363) (lf 3522847) (lf 1204363) (lf 1204363)) (node (lf 1368227) (lf 878301994975412276) (lf 1368227) (lf 1368227)) (node (lf 12953559221) (lf 9298077842039919706156) (lf 12953559221) (lf 12953559221)) (node (lf 1827031) (lf 6051198665889813790732) (lf 1827031) (lf 1827031))) (node (node (lf 10268844169) (lf 3244369) (lf 10268844169) (lf 10268844169)) (node (lf 11068316684945203691532) (lf 711647908646338576) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 1761479) (lf 1130512367248523272) (lf 1761479) (lf 1761479)) (node (lf 7986798631) (lf 118758262374436) (lf 7986798631) (lf 7986798631))) (node (node (lf 9346855575561) (lf 774708755769425936) (lf 9346855575561) (lf 9346855575561)) (node (lf 31339638579221) (lf 963853888912687128) (lf 31339638579221) (lf 31339638579221)) (node (lf 16040730767) (lf 14496784472) (lf 16040730767) (lf 16040730767)) (node (lf 16577880243) (lf 8707610890496253411364) (lf 16577880243) (lf 16577880243))) (node (node (lf 118208171532435) (lf 963857187447791646) (lf 118208171532435) (lf 118208171532435)) (node (lf 35737953558581) (lf 7084369466302363254814) (lf 35737953558581) (lf 35737953558581)) (node (lf 119311441649815) (lf 1130522267685158992) (lf 119311441649815) (lf 119311441649815)) (lf 210014640652382))) (node (node (node (lf 4630814725) (lf 3244331) (lf 4630814725) (lf 4630814725)) (node (lf 810742502000967812) (lf 878307492667850806) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 516127) (lf 7896071250339426730030) (lf 516127) (lf 516127)) (node (lf 141302345474257) (lf 7969732107153134878732) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 5167521805) (lf 3490145) (lf 5167521805) (lf 5167521805)) (node (lf 130303739076749) (lf 6420241635954756255760) (lf 130303739076749) (lf 130303739076749)) (node (lf 14564335813) (lf 16845471756) (lf 14564335813) (lf 14564335813)) (node (lf 7449976939) (lf 107764488110136) (lf 7449976939) (lf 7449976939))) (node (node (lf 936828446616682632) (lf 963849490866397200) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 134702322573461) (lf 8264925054926368129048) (lf 134702322573461) (lf 134702322573461)) (node (lf 1712333) (lf 891802896575283236) (lf 1712333) (lf 1712333)) (node (lf 974963) (lf 8560262117887677497380) (lf 974963) (lf 974963))) (node (node (lf 31337759301641) (lf 112155286634531) (lf 31337759301641) (lf 31337759301641)) (node (lf 35737953443865) (lf 819749693805658152) (lf 35737953443865) (lf 35737953443865)) (node (lf 14564384921) (lf 1071984265065775208) (lf 14564384921) (lf 14564384921)) (lf 3227907))) (node (node (node (lf 1543626759) (lf 3424567) (lf 1543626759) (lf 1543626759)) (node (lf 1035923583015338118) (lf 1008913531800387648) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 141300197744825) (lf 8265060178308352278580) (lf 141300197744825) (lf 141300197744825)) (node (lf 1990891) (lf 114358739402766) (lf 1990891) (lf 1990891))) (node (node (lf 918828891648401546) (lf 3277173) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 12819226791) (lf 7084360451406527102992) (lf 12819226791) (lf 12819226791)) (node (lf 1663051) (lf 1044920335231418382) (lf 1663051) (lf 1663051)) (node (lf 139104127639757) (lf 127556637229126) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 99516071190675) (lf 810737553325326360) (lf 99516071190675) (lf 99516071190675)) (node (lf 65424767508519) (lf 9298023787849274884120) (lf 65424767508519) (lf 65424767508519)) (node (lf 16443400389) (lf 1071947981182058534) (lf 16443400389) (lf 16443400389)) (node (lf 7986913385) (lf 1153051258119880742) (lf 7986913385) (lf 7986913385))) (node (node (lf 119309428007061) (lf 878301994438541356) (lf 119309428007061) (lf 119309428007061)) (node (lf 499755) (lf 918839882200645672) (lf 499755) (lf 499755)) (node (lf 1827019) (lf 5534662808028219293704) (lf 1827019) (lf 1827019)) (lf 3244301)))) (node (node (node (node (lf 548875) (lf 3424537) (lf 548875) (lf 548875)) (node (lf 1288081174635470862) (lf 864786796906020910) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 9224227824150015983770) (lf 9297969755648862617644) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 2072797) (lf 6789149491433807593480) (lf 2072797) (lf 2072797))) (node (node (lf 22541666230281) (lf 3162439) (lf 22541666230281) (lf 22541666230281)) (node (lf 90068884478223274941366282) (lf 1135030264486920288) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1459221259480481796) (lf 8265105227498765598796) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 15906676901) (lf 101165136543766) (lf 15906676901) (lf 15906676901))) (node (node (lf 96217938927759) (lf 3506559) (lf 96217938927759) (lf 96217938927759)) (node (lf 12886311056) (lf 711652306692849688) (lf 12886311056) (lf 12886311056)) (node (lf 100344827939109294114897932) (lf 11007123492) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 7449976913) (lf 17181802604) (lf 7449976913) (lf 7449976913))) (node (node (lf 84023517546404981246148614) (lf 878296495940796446) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 135801968418983) (lf 6641611579735509680158) (lf 135801968418983) (lf 135801968418983)) (node (lf 65426915254295) (lf 1130531062973005892) (lf 65426915254295) (lf 65426915254295)) (node (lf 1711436585126035516) (lf 1153052362060709992) (lf 1711436585126035516) (lf 1711436585126035516)))) (node (node (node (lf 1597587) (lf 3260709) (lf 1597587) (lf 1597587)) (node (lf 29140078370853) (lf 918841538447507508) (lf 29140078370853) (lf 29140078370853)) (node (lf 16980091061) (lf 6715425586424339398702) (lf 16980091061) (lf 16980091061)) (node (lf 53332555800657) (lf 114358605185036) (lf 53332555800657) (lf 53332555800657))) (node (node (lf 5033287691) (lf 3490135) (lf 5033287691) (lf 5033287691)) (node (lf 11068532865973856010252) (lf 6715326490739862650896) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 15503909063) (lf 1044920334828765192) (lf 15503909063) (lf 15503909063)) (node (lf 15638257863) (lf 134151425392676) (lf 15638257863) (lf 15638257863))) (node (node (lf 1224988445433233416) (lf 810737552788455440) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 31339638464533) (lf 6641602569237720039448) (lf 31339638464533) (lf 31339638464533)) (node (lf 1071978771065159878) (lf 16846258284) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 8389566565) (lf 8560118002699601379364) (lf 8389566565) (lf 8389566565))) (node (node (lf 118209782210711) (lf 1008913529518686238) (lf 118209782210711) (lf 118209782210711)) (node (lf 35737953558569) (lf 9297978755151535980574) (lf 35737953558569) (lf 35737953558569)) (node (lf 9076798002144061571222) (lf 1130534362313244752) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 1720439936224313406))) (node (node (node (lf 13221568645) (lf 3391789) (lf 13221568645) (lf 13221568645)) (node (lf 8412526040113556504708) (lf 1008906378532012067) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12819292335) (lf 8265060175009817395246) (lf 12819292335) (lf 12819292335)) (node (lf 1153045214564942040) (lf 8781587004781436207116) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 5167751181) (lf 3228003) (lf 5167751181) (lf 5167751181)) (node (lf 61026049810471) (lf 7527046280379342618640) (lf 61026049810471) (lf 61026049810471)) (node (lf 14564237449) (lf 1130512367516958732) (lf 14564237449) (lf 14564237449)) (node (lf 15906726059) (lf 127555697705016) (lf 15906726059) (lf 15906726059))) (node (node (lf 10134659219) (lf 1008885487811190800) (lf 10134659219) (lf 10134659219)) (node (lf 134702591025317) (lf 7527082313574408159256) (lf 134702591025317) (lf 134702591025317)) (node (lf 1712273) (lf 1071946881670430756) (lf 1712273) (lf 1712273)) (node (lf 7986667575) (lf 1153049058962374692) (lf 7986667575) (lf 7986667575))) (node (node (lf 48932092846101) (lf 123151745089571) (lf 48932092846101) (lf 48932092846101)) (node (lf 106115288719541) (lf 1135001672419213352) (lf 106115288719541) (lf 106115288719541)) (node (lf 1777817) (lf 1130538761970434152) (lf 1777817) (lf 1777817)) (lf 3350935))) (node (node (node (lf 4764917767) (lf 3473723) (lf 4764917767) (lf 4764917767)) (node (lf 22542605918217) (lf 963882481382768716) (lf 22542605918217) (lf 22542605918217)) (node (lf 17248559293) (lf 7527136373262611120182) (lf 17248559293) (lf 17248559293)) (node (lf 1990819) (lf 130851414065166) (lf 1990819) (lf 1990819))) (node (node (lf 17043571204107) (lf 3424633) (lf 17043571204107) (lf 17043571204107)) (node (lf 16040583343) (lf 9297969740255699828752) (lf 16040583343) (lf 16040583343)) (node (lf 13758980235) (lf 1130494775867523092) (lf 13758980235) (lf 13758980235)) (node (lf 139104127590573) (lf 118761215164496) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 10268876933) (lf 878301993096364056) (lf 10268876933) (lf 10268876933)) (node (lf 65424633258007) (lf 8265105198911463276568) (lf 65424633258007) (lf 65424633258007)) (node (lf 14564237461) (lf 882806692436803640) (lf 14564237461) (lf 14564237461)) (node (lf 7986815033) (lf 8707800052675719594040) (lf 7986815033) (lf 7986815033))) (node (node (lf 972878684850667668) (lf 918841537910636588) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 1414164371881738282) (lf 1008918473160097832) (lf 1414164371881738282) (lf 1414164371881738282)) (node (lf 2056403) (lf 91268592222216) (lf 2056403) (lf 2056403)) (lf 3293455)))) (node (node (node (node (lf 1138821) (lf 3473693) (lf 1138821) (lf 1138821)) (node (lf 999903581552459918) (lf 963865988708352046) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 532541) (lf 8264961094718503436332) (lf 532541) (lf 532541)) (node (lf 794719) (lf 8560117987306438590472) (lf 794719) (lf 794719))) (node (node (lf 9740061028098951421958) (lf 3293511) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 11745452171) (lf 6420151563962208682000) (lf 11745452171) (lf 11745452171)) (node (lf 1613957) (lf 698139315229851656) (lf 1613957) (lf 1613957)) (node (lf 1892455) (lf 17181098006) (lf 1892455) (lf 1892455))) (node (node (lf 10671480971) (lf 734170311808974864) (lf 10671480971) (lf 10671480971)) (node (lf 12282405043) (lf 7084261376612771282968) (lf 12282405043) (lf 12282405043)) (node (lf 8117504253868195217548) (lf 12349300792) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 202317522370640) (lf 135256305746036) (lf 202317522370640) (lf 202317522370640))) (node (node (lf 118207768879251) (lf 810734798842003486) (lf 118207768879251) (lf 118207768879251)) (node (lf 135801968320663) (lf 7895990176750040891422) (lf 135801968320663) (lf 135801968320663)) (node (lf 103367511432038939215151174) (lf 1130522267014070342) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 141304224653533))) (node (node (node (lf 1409359877) (lf 3211559) (lf 1409359877) (lf 1409359877)) (node (lf 29140078338053) (lf 1008905279020367907) (lf 29140078338053) (lf 29140078338053)) (node (lf 4362592303) (lf 8264952088618760306734) (lf 4362592303) (lf 4362592303)) (node (lf 1585320401457348688) (lf 130851279847436) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 13624500363) (lf 3440987) (lf 13624500363) (lf 13624500363)) (node (lf 130303739125925) (lf 8264852992934283558928) (lf 130303739125925) (lf 130303739125925)) (node (lf 15637995717) (lf 1130534357481406472) (lf 15637995717) (lf 15637995717)) (node (lf 16040911015) (lf 107763280150566) (lf 16040911015) (lf 16040911015))) (node (node (lf 79724190736521) (lf 864770297587589136) (lf 79724190736521) (lf 79724190736521)) (node (lf 93091568025198314593337380) (lf 7895981166252251250712) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1071978771065127054) (lf 16510050422) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 13724936101522781798452) (lf 1153022670682914852) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 7896026205551489900690) (lf 94568939094056) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 3825655849) (lf 9298023791147809767454) (lf 3825655849) (lf 3825655849)) (node (lf 1777753) (lf 1044953871208480856) (lf 1777753) (lf 1777753)) (lf 141304157438144))) (node (node (node (lf 11074183301) (lf 3408175) (lf 11074183301) (lf 11074183301)) (node (lf 88859811120685952419553314) (lf 1135007172595253302) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 1581121) (lf 9298167915131978907694) (lf 1581121) (lf 1581121)) (node (lf 1925349) (lf 82472901722126) (lf 1925349) (lf 1925349))) (node (node (lf 112711552835723) (lf 3375473) (lf 112711552835723) (lf 112711552835723)) (node (lf 11142112669538808283150) (lf 6641611572038928285712) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 15638077577) (lf 1130531059214909452) (lf 15638077577) (lf 15638077577)) (node (lf 8389501035) (lf 135252279214136) (lf 8389501035) (lf 8389501035))) (node (node (lf 7748434236364146507923) (lf 1135014318145765392) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 6936804533563976614036) (lf 7084369463003828371480) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 15101206673) (lf 828753601303609382) (lf 15101206673) (lf 15101206673)) (node (lf 135805995245751) (lf 8560118003799113007142) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 10330573028832560988168) (lf 138549404860456) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 864792845495992472) (lf 918829986595848232) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 778315) (lf 140754334613612) (lf 778315) (lf 778315)) (lf 3547567))) (node (node (node (lf 11208302727) (lf 3408193) (lf 11208302727) (lf 11208302727)) (node (lf 57727112241161) (lf 1008918473160097859) (lf 57727112241161) (lf 57727112241161)) (node (lf 565315) (lf 7896125297933001785398) (lf 565315) (lf 565315)) (node (lf 7047258149) (lf 90169885884436) (lf 7047258149) (lf 7047258149))) (node (node (lf 25840603750411) (lf 3375485) (lf 25840603750411) (lf 25840603750411)) (node (lf 131404458746023) (lf 8264961079325340647440) (lf 131404458746023) (lf 131404458746023)) (node (lf 44535388921925) (lf 1130517865612050452) (lf 44535388921925) (lf 44535388921925)) (node (lf 1067481769849749676) (lf 17181573200) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 1237015) (lf 918841536568459288) (lf 1237015) (lf 1237015)) (node (lf 93696104730989123407855638) (lf 783713199668396062) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 16443285653) (lf 1130522266074546232) (lf 16443285653) (lf 16443285653)) (node (lf 7852466233) (lf 9076843020541638803512) (lf 7852466233) (lf 7852466233))) (node (node (lf 1302683) (lf 1008900880973791267) (lf 1302683) (lf 1302683)) (node (lf 1548443) (lf 1135030259721961512) (lf 1548443) (lf 1548443)) (node (lf 9224371956932425629850) (lf 114358336749576) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3457297)))) (node (node (node (node (lf 1138823) (lf 3408159) (lf 1138823) (lf 1138823)) (node (lf 319523) (lf 1008913530592428078) (lf 319523) (lf 319523)) (node (lf 8389107765) (lf 8265006130714777223212) (lf 8389107765) (lf 8389107765)) (node (lf 778271) (lf 1153049057083326472) (lf 778271) (lf 778271))) (node (node (lf 10268778631) (lf 3457357) (lf 10268778631) (lf 10268778631)) (node (lf 24741897609229) (lf 7526956208386795044880) (lf 24741897609229) (lf 24741897609229)) (node (lf 1468229559387742274) (lf 738675560167014408) (lf 1468229559387742274) (lf 1468229559387742274)) (node (lf 7986864231) (lf 101166076067876) (lf 7986864231) (lf 7986864231))) (node (node (lf 11745222791) (lf 878288798419763216) (lf 11745222791) (lf 11745222791)) (node (lf 16308953267) (lf 9297870665461944008728) (lf 16308953267) (lf 16308953267)) (node (lf 14027415751) (lf 13288824902) (lf 14027415751) (lf 14027415751)) (node (lf 7852679219) (lf 7231871364596804927524) (lf 7852679219) (lf 7852679219))) (node (node (lf 100615582834823) (lf 878307491057238046) (lf 100615582834823) (lf 100615582834823)) (node (lf 9076626847213796245654) (lf 7527082316872943042590) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 119311441748119) (lf 1130534361642156102) (lf 119311441748119) (lf 119311441748119)) (lf 9445872513900345131196))) (node (node (node (lf 2483134469) (lf 3326247) (lf 2483134469) (lf 2483134469)) (node (lf 88255274414891845003001860) (lf 1135006073083625524) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 4228309023) (lf 7896026214343152943150) (lf 4228309023) (lf 4228309023)) (node (lf 141302345490649) (lf 6125057699778824273932) (lf 141302345490649) (lf 141302345490649))) (node (node (lf 3020005387) (lf 3375457) (lf 3020005387) (lf 3020005387)) (node (lf 12684992653) (lf 864770297587630096) (lf 12684992653) (lf 12684992653)) (node (lf 14027382921) (lf 1130538755527983112) (lf 14027382921) (lf 14027382921)) (node (lf 1908841) (lf 127554489745446) (lf 1908841) (lf 1908841))) (node (node (lf 14026940559) (lf 918823943845543952) (lf 14026940559) (lf 14026940559)) (node (lf 101716973740197) (lf 6715398552731947221016) (lf 101716973740197) (lf 101716973740197)) (node (lf 53331750395921) (lf 747687708499165220) (lf 53331750395921) (lf 53331750395921)) (node (lf 139104664461493) (lf 8560181053094384680996) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1253401) (lf 98966985670696) (lf 1253401) (lf 1253401)) (node (lf 4362543157) (lf 8265105202209998159902) (lf 4362543157) (lf 4362543157)) (node (lf 6510288921) (lf 1130534362850115672) (lf 6510288921) (lf 6510288921)) (lf 3162371))) (node (node (node (lf 1006706695) (lf 3391797) (lf 1006706695) (lf 1006706695)) (node (lf 100617059360903) (lf 963875879145463872) (lf 100617059360903) (lf 100617059360903)) (node (lf 175926223028284) (lf 7896071253637961613364) (lf 175926223028284) (lf 175926223028284)) (node (lf 1925351) (lf 91268994875406) (lf 1925351) (lf 1925351))) (node (node (lf 112711552835717) (lf 3506545) (lf 112711552835717) (lf 112711552835717)) (node (lf 11142328850567594819598) (lf 7895990169053459496976) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1044949476048404616) (lf 16845488142) (lf 1044949476048404616) (lf 1044949476048404616)) (node (lf 8389501005) (lf 135253084520516) (lf 8389501005) (lf 8389501005))) (node (node (lf 1677893637) (lf 878296495538143256) (lf 1677893637) (lf 1677893637)) (node (lf 9002857884217955877012) (lf 9297978751853001097240) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1728659) (lf 1130522264866586662) (lf 1728659) (lf 1728659)) (node (lf 135805928128694) (lf 9076770953051996094502) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 101715094462601) (lf 878297596391964716) (lf 101715094462601) (lf 101715094462601)) (node (lf 105565532897432) (lf 864790088797028392) (lf 105565532897432) (lf 105565532897432)) (node (lf 1810635) (lf 140754334679156) (lf 1810635) (lf 1810635)) (lf 3293449))) (node (node (node (lf 13355835527) (lf 3522881) (lf 13355835527) (lf 13355835527)) (node (lf 57728185999369) (lf 1008923975214694486) (lf 57728185999369) (lf 57728185999369)) (node (lf 1614019) (lf 9298122883533751631926) (lf 1614019) (lf 1614019)) (node (lf 7852564549) (lf 135249863294996) (lf 7852564549) (lf 7852564549))) (node (node (lf 9961448981879765196810) (lf 3473789) (lf 9961448981879765196810) (lf 9961448981879765196810)) (node (lf 11745468561) (lf 8265006115321614434320) (lf 11745468561) (lf 11745468561)) (node (lf 44535388872717) (lf 1130538756333289492) (lf 44535388872717) (lf 44535388872717)) (node (lf 1957999) (lf 17181638744) (lf 1957999) (lf 1957999))) (node (node (lf 47830433718279) (lf 1008889885857439768) (lf 47830433718279) (lf 47830433718279)) (node (lf 101717107957911) (lf 6420241643651337650206) (lf 101717107957911) (lf 101717107957911)) (node (lf 1098997070428668052) (lf 1071957876786708536) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 1693418338057388088) (lf 1153056756886061112) (lf 1693418338057388088) (lf 1693418338057388088))) (node (node (lf 156136825323532) (lf 1135001672419213347) (lf 156136825323532) (lf 156136825323532)) (node (lf 1564827) (lf 7527055302971760164908) (lf 1564827) (lf 1564827)) (node (lf 794717) (lf 135249057988616) (lf 794717) (lf 794717)) (lf 3227925))))) (node (node (node (node (node (lf 155655) (lf 3277079) (lf 155655) (lf 155655)) (node (lf 1288063580368977934) (lf 878300895061114926) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 1400987) (lf 7527082324569524437036) (lf 1400987) (lf 1400987)) (node (lf 15101305037) (lf 8707601867903835865096) (lf 15101305037) (lf 15101305037))) (node (node (lf 1122313) (lf 3260741) (lf 1122313) (lf 1122313)) (node (lf 1400875) (lf 1135024762163740739) (lf 1400875) (lf 1400875)) (node (lf 1459221259950268482) (lf 8265105220901695832128) (lf 1459221259950268482) (lf 1459221259950268482)) (node (lf 15638241477) (lf 9002893894868871446548) (lf 15638241477) (lf 15638241477))) (node (node (lf 9731956875) (lf 3408255) (lf 9731956875) (lf 9731956875)) (node (lf 11678351504) (lf 8265105194513416765456) (lf 11678351504) (lf 11678351504)) (node (lf 100344237589254090412032012) (lf 1044920335768289302) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16040911023) (lf 17181769832) (lf 16040911023) (lf 16040911023))) (node (node (lf 47832447049751) (lf 89620801191966) (lf 47832447049751) (lf 47832447049751)) (node (lf 135802102669479) (lf 7895981169550786134046) (lf 135802102669479) (lf 135802102669479)) (node (lf 52232775721031) (lf 1130512371275055172) (lf 52232775721031) (lf 52232775721031)) (node (lf 2072701) (lf 9003074071839315427408) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1335435) (lf 3178789) (lf 1335435) (lf 1335435)) (node (lf 1400995) (lf 864790095440904244) (lf 1400995) (lf 1400995)) (node (lf 12953559213) (lf 8265105209906579554348) (lf 12953559213) (lf 12953559213)) (node (lf 14967038111) (lf 90169349013516) (lf 14967038111) (lf 14967038111))) (node (node (lf 684626317392527492) (lf 3359063) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 11068532865973856059428) (lf 6346391609265000529936) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 1892551) (lf 1130517864806744072) (lf 1892551) (lf 1892551)) (node (lf 6912794663) (lf 127554355527716) (lf 6912794663) (lf 6912794663))) (node (node (lf 44531361898509) (lf 878296495001272336) (lf 44531361898509) (lf 44531361898509)) (node (lf 29140480991253) (lf 1008889885857480728) (lf 29140480991253) (lf 29140480991253)) (node (lf 16040681671) (lf 15570526312) (lf 16040681671) (lf 16040681671)) (node (lf 16309182643) (lf 1153012775078117412) (lf 16309182643) (lf 16309182643))) (node (node (lf 118209782145171) (lf 963877533244899358) (lf 118209782145171) (lf 118209782145171)) (node (lf 31339772813353) (lf 7527091324072197799966) (lf 31339772813353) (lf 31339772813353)) (node (lf 135804250415255) (lf 1044949473161969744) (lf 135804250415255) (lf 135804250415255)) (lf 210014640652350))) (node (node (node (lf 9463472261) (lf 3309867) (lf 9463472261) (lf 9463472261)) (node (lf 1026919682631049378) (lf 963870386754863158) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 12953575607) (lf 8265006131814288850990) (lf 12953575607) (lf 12953575607)) (node (lf 141302345441489) (lf 8560027917512914272268) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 42334217707533) (lf 3514795) (lf 42334217707533) (lf 42334217707533)) (node (lf 8707709974640019669132) (lf 6641602564839673528336) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 15638077637) (lf 828747552983023628) (lf 15638077637) (lf 15638077637)) (node (lf 7315742763) (lf 108863999754296) (lf 7315742763) (lf 7315742763))) (node (node (lf 1204243) (lf 963877532305375248) (lf 1204243) (lf 1204243)) (node (lf 103916265447589) (lf 9297942723055982067736) (lf 103916265447589) (lf 103916265447589)) (node (lf 15101206733) (lf 1130512369127571492) (lf 15101206733) (lf 15101206733)) (node (lf 974951) (lf 8781623046772594769956) (lf 974951) (lf 974951))) (node (node (lf 48929945346057) (lf 112161125400616) (lf 48929945346057) (lf 48929945346057)) (node (lf 4362543145) (lf 864785690750451752) (lf 4362543145) (lf 4362543145)) (node (lf 14564384921) (lf 1130534363923857512) (lf 14564384921) (lf 14564384921)) (lf 3260675))) (node (node (node (lf 2617368583) (lf 3506487) (lf 2617368583) (lf 2617368583)) (node (lf 1035927981061849222) (lf 1135012670153392192) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 17248559295) (lf 9298077846437966217268) (lf 17248559295) (lf 17248559295)) (node (lf 1925315) (lf 118756785979406) (lf 1925315) (lf 1925315))) (node (node (lf 918828891447050372) (lf 3252619) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 11745419407) (lf 7527082309176361648144) (lf 11745419407) (lf 11745419407)) (node (lf 12175328511995280900106) (lf 1130531059349127182) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 139104127639725) (lf 130855172161606) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 10268876947) (lf 878300893584719896) (lf 10268876947) (lf 10268876947)) (node (lf 65424767508503) (lf 7896125281440327368728) (lf 65424767508503) (lf 65424767508503)) (node (lf 16443482329) (lf 1130534359494672422) (lf 16443482329) (lf 16443482329)) (node (lf 7986913369) (lf 1153052357631524902) (lf 7986913369) (lf 7986913369))) (node (node (lf 119309428007049) (lf 864785690750451747) (lf 119309428007049) (lf 119309428007049)) (node (lf 516147) (lf 963875879145439272) (lf 516147) (lf 516147)) (node (lf 2056415) (lf 78074452492296) (lf 2056415) (lf 2056415)) (lf 3162383)))) (node (node (node (node (lf 548883) (lf 3375389) (lf 548883) (lf 548883)) (node (lf 855771350710796430) (lf 918829986595848227) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1548349) (lf 7084369473998944649260) (lf 1548349) (lf 1548349)) (node (lf 16980353229) (lf 8560036922513145774088) (lf 16980353229) (lf 16980353229))) (node (node (lf 9739988966106397196292) (lf 3211591) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 11745468587) (lf 5829855753602429288464) (lf 11745468587) (lf 11745468587)) (node (lf 1679557) (lf 9298122895628379537484) (lf 1679557) (lf 1679557)) (node (lf 16443547845) (lf 108861718052886) (lf 16443547845) (lf 16443547845))) (node (node (lf 10671497359) (lf 3539327) (lf 10671497359) (lf 10671497359)) (node (lf 1466419) (lf 6346391613663047041048) (lf 1466419) (lf 1466419)) (node (lf 130306155323533) (lf 16845668388) (lf 130306155323533) (lf 130306155323533)) (node (lf 7449944145) (lf 134156391448686) (lf 7449944145) (lf 7449944145))) (node (node (lf 84023517546408279848181766) (lf 783715955963707422) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 135801968418967) (lf 6715398556030482104350) (lf 135801968418967) (lf 135801968418967)) (node (lf 65426781003847) (lf 1130533261996294212) (lf 65426781003847) (lf 65426781003847)) (node (lf 14020088509751603462204) (lf 1153056760107286632) (lf 14020088509751603462204) (lf 14020088509751603462204)))) (node (node (node (lf 7158066364012550996100) (lf 3309861) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 24741763391493) (lf 963869287243235380) (lf 24741763391493) (lf 24741763391493)) (node (lf 16980091053) (lf 7084360467899201519662) (lf 16980091053) (lf 16980091053)) (node (lf 12986944728738600517712) (lf 118756651761676) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 9597722763) (lf 3277145) (lf 9597722763) (lf 9597722763)) (node (lf 11611234469) (lf 7084261372214724771856) (lf 11611234469) (lf 11611234469)) (node (lf 14430036103) (lf 1130531058946473992) (lf 14430036103) (lf 14430036103)) (node (lf 15638257831) (lf 135250937036836) (lf 15638257831) (lf 15638257831))) (node (node (lf 1225023080250851340) (lf 878300893047848976) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 64325255864357) (lf 6715389545532692463640) (lf 64325255864357) (lf 64325255864357)) (node (lf 999913480043151502) (lf 15973179502) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 8389566517) (lf 8707691955289546227748) (lf 8389566517) (lf 8389566517))) (node (node (lf 118209782145159) (lf 1134996726899245086) (lf 118209782145159) (lf 118209782145159)) (node (lf 35737953558553) (lf 7527136360068471586846) (lf 35737953558553) (lf 35737953558553)) (node (lf 9076770979996205891734) (lf 1130537660848177232) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 141304224555201))) (node (node (node (lf 10000375941) (lf 3457325) (lf 10000375941) (lf 10000375941)) (node (lf 1368103) (lf 1008906383028650038) (lf 1368103) (lf 1368103)) (node (lf 12819292319) (lf 9298077843139431333934) (lf 12819292319) (lf 12819292319)) (node (lf 1153045214564942032) (lf 1153035863212032012) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 81000834017446539126980612) (lf 3309923) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 61026049810447) (lf 7895981161854204739600) (lf 61026049810447) (lf 61026049810447)) (node (lf 15637979273) (lf 936833944040112140) (lf 15637979273) (lf 15637979273)) (node (lf 16040943819) (lf 129754720993336) (lf 16040943819) (lf 16040943819))) (node (node (lf 12013707411) (lf 1008913528579162128) (lf 12013707411) (lf 12013707411)) (node (lf 134702591025301) (lf 7896017195049270280216) (lf 134702591025301) (lf 134702591025301)) (node (lf 15101206673) (lf 1130534359360454692) (lf 15101206673) (lf 15101206673)) (node (lf 7986896983) (lf 1153051257985663012) (lf 7986896983) (lf 7986896983))) (node (node (lf 48932092846089) (lf 123156241842216) (lf 48932092846089) (lf 48932092846089)) (node (lf 101717107974297) (lf 810743593928343592) (lf 101717107974297) (lf 101717107974297)) (node (lf 778333) (lf 140754334580840) (lf 778333) (lf 778333)) (lf 3449251))) (node (node (node (lf 4765048839) (lf 3522875) (lf 4765048839) (lf 4765048839)) (node (lf 57727112241189) (lf 963882476215304259) (lf 57727112241189) (lf 57727112241189)) (node (lf 17248559289) (lf 7896071254737473241142) (lf 17248559289) (lf 17248559289)) (node (lf 8929278100447367282850) (lf 135249460641806) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 17043571204103) (lf 3449251) (lf 17043571204103) (lf 17043571204103)) (node (lf 16040452239) (lf 7084369458605781860368) (lf 16040452239) (lf 16040452239)) (node (lf 1925323) (lf 828747553519894548) (lf 1925323) (lf 1925323)) (node (lf 139104127393965) (lf 127557308317776) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 12147957909) (lf 864780748853870616) (lf 12147957909) (lf 12147957909)) (node (lf 65424633159703) (lf 9298122867041077215256) (lf 65424633159703) (lf 65424633159703)) (node (lf 16443449493) (lf 1130512370469748792) (lf 16443449493) (lf 16443449493)) (node (lf 7986683961) (lf 8781587028970692018232) (lf 7986683961) (lf 7986683961))) (node (node (lf 7969822186296669536392) (lf 963864884028997667) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1564861) (lf 1135019264605519912) (lf 1564861) (lf 1564861)) (node (lf 1728667) (lf 101164197019656) (lf 1728667) (lf 1728667)) (lf 3375377)))) (node (node (node (node (lf 1204357) (lf 3490077) (lf 1204357) (lf 1204357)) (node (lf 8191210140077751713934) (lf 1008901980485435427) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 8389140541) (lf 9297978762848117375020) (lf 8389140541) (lf 8389140541)) (node (lf 6510338079) (lf 8707691939896383438856) (lf 6510338079) (lf 6510338079))) (node (node (lf 9740061028098951421956) (lf 3342663) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 15772016811) (lf 6641512492847125954576) (lf 15772016811) (lf 15772016811)) (node (lf 15369609413) (lf 698140414741495816) (lf 15369609413) (lf 15369609413)) (node (lf 7449944167) (lf 1153051257046138902) (lf 7449944167) (lf 7449944167))) (node (node (lf 11745222795) (lf 878285499884830736) (lf 11745222795) (lf 11745222795)) (node (lf 12148170899) (lf 7526983234382605828120) (lf 12148170899) (lf 12148170899)) (node (lf 8707854109071898132620) (lf 16845832248) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 202317522337872) (lf 17181868148) (lf 202317522337872) (lf 202317522337872))) (node (node (lf 87421443301511) (lf 819741998096760862) (lf 87421443301511) (lf 87421443301511)) (node (lf 7010591510958326464662) (lf 8264925058224903012382) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 103366625961301253300994070) (lf 1044943975603830854) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 141304224653501))) (node (node (node (lf 2483101701) (lf 3227943) (lf 2483101701) (lf 2483101701)) (node (lf 55528894341157) (lf 1008905283517022260) (lf 55528894341157) (lf 55528894341157)) (node (lf 4362592287) (lf 9297969756748374245422) (lf 4362592287) (lf 4362592287)) (node (lf 1585320401457315920) (lf 134149814779916) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 7453250302387237781643) (lf 3490139) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 12684992677) (lf 9297870661063897497616) (lf 12684992677) (lf 12684992677)) (node (lf 13356277897) (lf 1098963530357309448) (lf 13356277897) (lf 13356277897)) (node (lf 16577781959) (lf 108862791794726) (lf 16577781959) (lf 16577781959))) (node (node (lf 9731956877) (lf 864780748316999696) (lf 9731956877) (lf 9731956877)) (node (lf 93091568025198314593337364) (lf 8264916047727113371672) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1071978770662473870) (lf 16846340214) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 16980549875) (lf 7305793448880598712356) (lf 16980549875) (lf 16980549875))) (node (node (lf 7896026202252887867526) (lf 107213926793256) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 3825655833) (lf 7896125284738862252062) (lf 3825655833) (lf 3825655833)) (node (lf 6510288983) (lf 1130531064315183192) (lf 6510288983) (lf 6510288983)) (lf 141304157438144))) (node (node (node (lf 13221798021) (lf 3457327) (lf 13221798021) (lf 13221798021)) (node (lf 88859811084653856798556166) (lf 1135014320695902262) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1441187619047702584) (lf 7084369478396991160372) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1990885) (lf 6789077437138304417806) (lf 1990885) (lf 1990885))) (node (node (lf 95117487743109) (lf 3408241) (lf 95117487743109) (lf 95117487743109)) (node (lf 11142328850567594852390) (lf 6715398548333900709904) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 15638143113) (lf 1130533258238197772) (lf 15638143113) (lf 15638143113)) (node (lf 8389501029) (lf 17181376568) (lf 8389501029) (lf 8389501029))) (node (node (lf 1220629) (lf 711652308504789016) (lf 1220629) (lf 1220629)) (node (lf 9002857885867424759972) (lf 7527091320773662916632) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1728595) (lf 1130504672680280102) (lf 1728595) (lf 1728595)) (node (lf 135805189939383) (lf 8707691956389057855526) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 10330573028832560971784) (lf 138551552344104) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 105565532897460) (lf 963865983540641832) (lf 105565532897460) (lf 105565532897460)) (node (lf 1558297154291384394) (lf 1099009161364930670) (lf 1558297154291384394) (lf 1558297154291384394)) (lf 3383707))) (node (node (node (lf 13355786375) (lf 3440961) (lf 13355786375) (lf 13355786375)) (node (lf 31338833158153) (lf 1008918479804039244) (lf 31338833158153) (lf 31338833158153)) (node (lf 581699) (lf 8265060179407863906358) (lf 581699) (lf 581699)) (node (lf 7852630117) (lf 101165002326036) (lf 7852630117) (lf 7852630117))) (node (node (lf 25840603750407) (lf 3391869) (lf 25840603750407) (lf 25840603750407)) (node (lf 131403384938639) (lf 9297978747454954586128) (lf 131403384938639) (lf 131403384938639)) (node (lf 44535388921869) (lf 1130522263658627092) (lf 44535388921869) (lf 44535388921869)) (node (lf 1135037413930401964) (lf 127557845188696) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 17044108140563) (lf 963853888912646168) (lf 17044108140563) (lf 17044108140563)) (node (lf 93696104703966975552176150) (lf 918821190502776862) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1098999269854691524) (lf 1044936279022436408) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 7047159865) (lf 1153049060304551992) (lf 7047159865) (lf 7047159865))) (node (node (lf 1269907) (lf 1008900885470511148) (lf 1269907) (lf 1269907)) (node (lf 2056381) (lf 6641611587432091074604) (lf 2056381) (lf 2056381)) (node (lf 1810525) (lf 127552476479496) (lf 1810525) (lf 1810525)) (lf 3490065)))) (node (node (node (node (lf 1204359) (lf 3440927) (lf 1204359) (lf 1204359)) (node (lf 352291) (lf 1135002774548742190) (lf 352291) (lf 352291)) (node (lf 499757) (lf 9298023798844391161900) (lf 499757) (lf 499757)) (node (lf 15101321431) (lf 1153051256106614792) (lf 15101321431) (lf 15101321431))) (node (node (lf 84122371432581) (lf 3490125) (lf 84122371432581) (lf 84122371432581)) (node (lf 59926403964965) (lf 7895891089861657165840) (lf 59926403964965) (lf 59926403964965)) (node (lf 1468220762288046086) (lf 747682759421771784) (lf 1468220762288046086) (lf 1468220762288046086)) (node (lf 7449927751) (lf 107763145932836) (lf 7449927751) (lf 7449927751))) (node (node (lf 11745353871) (lf 89619861667856) (lf 11745353871) (lf 11745353871)) (node (lf 8929043885775664726162) (lf 783709901133512728) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 14027415695) (lf 16845946950) (lf 14027415695) (lf 14027415695)) (node (lf 13651122103080490516530) (lf 7305658340891777351716) (lf 13651122103080490516530) (lf 13651122103080490516530))) (node (node (lf 118207768879239) (lf 918823944785068062) (lf 118207768879239) (lf 118207768879239)) (node (lf 9076653869361651826838) (lf 7896017198347805163550) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 135804653084887) (lf 1130537660177088582) (lf 135804653084887) (lf 135804653084887)) (lf 9445872513900345000124))) (node (node (node (lf 4630618117) (lf 3375401) (lf 4630618117) (lf 4630618117)) (node (lf 88255274414894044026257412) (lf 1135014320561684532) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 516151) (lf 8264961095818015064110) (lf 516151) (lf 516151)) (node (lf 141302345490641) (lf 6789140486433576091660) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 5167489035) (lf 3408225) (lf 5167489035) (lf 5167489035)) (node (lf 15906349229) (lf 918813493921382416) (lf 15906349229) (lf 15906349229)) (node (lf 15638143175) (lf 140754333794312) (lf 15638143175) (lf 15638143175)) (node (lf 860261) (lf 130853024677926) (lf 860261) (lf 860261))) (node (node (lf 9731940489) (lf 918841536031588368) (lf 9731940489) (lf 9731940489)) (node (lf 101716973740181) (lf 7084333434206809341976) (lf 101716973740181) (lf 101716973740181)) (node (lf 5436448785) (lf 1130494776941264932) (lf 5436448785) (lf 5436448785)) (node (lf 16980549813) (lf 9002902910864219226148) (lf 16980549813) (lf 16980549813))) (node (node (lf 13745439023113) (lf 100066497314856) (lf 13745439023113) (lf 13745439023113)) (node (lf 31339638497305) (lf 9298122870339612098590) (lf 31339638497305) (lf 31339638497305)) (node (lf 1549291054346977304) (lf 1130537661385048152) (lf 1549291054346977304) (lf 1549291054346977304)) (lf 3187075))) (node (node (node (lf 1543577607) (lf 3424565) (lf 1543577607) (lf 1543577607)) (node (lf 127005875364007) (lf 963877535526600768) (lf 127005875364007) (lf 127005875364007)) (node (lf 175926223028280) (lf 8265006135112823734324) (lf 175926223028280) (lf 175926223028280)) (node (lf 1990887) (lf 101164599672846) (lf 1990887) (lf 1990887))) (node (node (lf 774698310208405636) (lf 3539313) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 11745452199) (lf 8264925050528321617936) (lf 11745452199) (lf 11745452199)) (node (lf 1044953874094915720) (lf 738675560569667598) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 8389500973) (lf 17181474884) (lf 8389500973) (lf 8389500973))) (node (node (lf 3556974613) (lf 783709901133471768) (lf 3556974613) (lf 3556974613)) (node (lf 9002857885867424645268) (lf 7527136356769936703512) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14430134419) (lf 1044926383417786406) (lf 14430134419) (lf 14430134419)) (node (lf 1112522164304265398) (lf 8707908129171172032550) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 119307280507017) (lf 810742501865848876) (lf 119307280507017) (lf 119307280507017)) (node (lf 105565532881048) (lf 1008905279020367912) (lf 105565532881048) (lf 105565532881048)) (node (lf 2056413) (lf 140753998405750) (lf 2056413) (lf 2056413)) (lf 3326217))) (node (node (node (lf 11208417415) (lf 3547567) (lf 11208417415) (lf 11208417415)) (node (lf 10920724715757726105608) (lf 1008923970718318659) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 1630403) (lf 9298167919530025418806) (lf 1630403) (lf 1630403)) (node (lf 7852564517) (lf 17181081620) (lf 7852564517) (lf 7852564517))) (node (node (lf 9961448981879765196806) (lf 3506557) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 12953444497) (lf 9298023783451228373008) (lf 12953444497) (lf 12953444497)) (node (lf 59929625501773) (lf 140754333892628) (lf 59929625501773) (lf 59929625501773)) (node (lf 909419) (lf 129757942218856) (lf 909419) (lf 909419))) (node (node (lf 47832447000599) (lf 1008889885857701912) (lf 47832447000599) (lf 47832447000599)) (node (lf 135802102669491) (lf 6641602572536254922782) (lf 135802102669491) (lf 135802102669491)) (node (lf 1098999269451923604) (lf 1130534360702631992) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 1693417238545760312) (lf 8560226106682844512324) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 156136825651220) (lf 1135001675037114412) (lf 156136825651220) (lf 156136825651220)) (node (lf 2056383) (lf 7895990184446622285868) (lf 2056383) (lf 2056383)) (node (lf 8389369933) (lf 17180983304) (lf 8389369933) (lf 8389369933)) (lf 3277077))))))
set_option maxRecDepth 524288 in
private def p36401 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x16c623a867d091916be2d785e30b6143162e29032831311dc251818907e2224a861c6a30b26128a3eec093073f22ec3ee439d873a0fe41cf4837906e1fae47387ea91a7005c00981b0900f004c0d943f191a6201a1afc54f20910d6e1af83f106b5430630a8445217f1ea485ecfa7041542ee31284a50b51192e302861f0c9540160419004a173066c31385aca16f188432750b58aa21bea859d0b318c2108460250b3882e10442098c0c8373011c053801d01c506d60dc801f036942c685890b31d4e09dc76650b384f609f474e50b19bee37bc13c8deaa15f3c5c75883331cfd42b61118051048942ae21b86170ba542a61e583c71695429e274852ea14b05340b946fb8c0a1bde2e4864a8cab1bec32a86f6a1470aac850c8fd109f236c42740b38a6a14b4059812090a321fc428424d8d26093284fc6c90e11427605780dea1371c843a0468f8e421a3c3a05099822a00ba84bc44d072d42560a681b2a127194c7b7c6550e113dae7b58f6f0e163db2848c5e70a5d3ef67de82da8477086c01e82a30475423e3908ff0a11b02bc090508b8c4a17d2844c0af01c51d863c087b48ebb1d7432f87609fbb07d47ee85f484d31ae413450878bb2177429650858c0a4122841c90f10df0fb443f886ea1030dd4484886591de219210ac451042941fe3ad8759072a16aa83ec3890b5541ee2248708a0f302bc070433f867e05ca83bc227052200ba65bccb70ece32a2830c06320c1119623287b886cb0d9412c488d8fb21efe3df888d094141d6010866ea0e71a9c250c477094141c6176870891cb11dc03784a28e6b1cd441688d311c941be18a840ca0db0d741ef506b844a1ad4337506990661f62833c6b500ea0992832c071208d20a6414906391e61f6a451d0551145418623b84a10122417e44688f10fb11c8e33787830e4617d282ec6a90d85416e2e487baa0b310d422c5057882a116a476c8fb0ef61f3e3e788ec891711d4245449d88ee127282ac8f11119414e2f085f30a29414610d823a8ac315842fa504f810614ba692cd351a4a1dac693504d88ea19cc245482b8fca20aa825c4e90a294126310864aa08f0a3c0588120a08b1cfc3cf40e98336189c10b40e581ca00540744fc5889e3f122e9c5d30c65410e305848f0a29410621e8179041540b621a902ca07f1cec39b866ea07b1d243d2503b88421b8c3c650398c2640de31a85d388ba143646288c710f5084e0fa82128a1314242e9850ca05717fc36e8fb09dcb16647ff881e8f43183c3d047c38446012c348834d04951f0600887c30f813b1e31a8eb78f56398e7d288bc901b23bc4064e5580be0184031805d00b639547318e8f1d6e0b9c11290311dca40ac35c8ee90eda3b1c1c28260a05740c47728225206a09a476383950eda3ba2733c67504753956095805f00ba399c74885231ca9399e095806100ba016c7338e651d720b9c35d9031201e40d477783951d921db47794e6780c2017402d902b0d7612e481a90370a4640c47338e68a06f1aec81a84b905ce40dc733ce670eee397a81ac225206940de17384bb1cd140d61c28266a06715642d645718aca15c42fa5031844a1abc13242f181620bc40904f618d0a1b0a7aec60b0a2d3d6e7ae8f5b0ede3d827aec7770eda3d72817c315073140b620b845ca057148c72e502988fa088c02b802ea04f182c2fa488991762222812c8f3105120c62d1875e8f9b1f344185023805e02de0fc80b6a02f0b9416f840c915f234c457500b8c0e13a480547d5904a18d43ea88c89037405c40d50218d1a1bd280fc6b904cd40761128268a03705440d85019829a06c280bc905117940560b3816d005d404e3058578a023400431a42158c5207d408f8214a01f089435d8268a01b181c805c5510a291f9647387e48fff234c3ff50098f021e82803c8f31105401635d8266a007204445f484d91f22132800c8f7117d22b646388ac9fff1f3c4554867915a231c4334ffd911222ec4174ffb8c1e14627fcc72f083a1e2a7fbc6c90de53fd648187149e071d2c7884ef79dee1dc43b98eca9def3b343ba8ef69df33b4c77c87771e053fce40b88fe9fe31ac43ad49039206241446a48d982e212642c047d18fa223627eac41f1fa93fbe7d288f49fdb23dc7f1c41b1fc53fae1d0840105f13fa6113822908193f9e3c0842f0dde1e8a7f2c6c10e2d3f8e301872f0f153f863e887f5025d3f7e43a881191f220423fbc8a708b11f4e3e987f69fbb054c109485d91f221727edc481090617d27ecc1570e5215ea7ebc6df05553f5630186df0f193f4e18a8fd1851e10ac2064fcf8c0607fa7e6c3bd0e5e11643c488a791ee21d23ebc7d7114e16627e5c6030f153f260b781f29f8f16ec7654fc583ea0664109483391e220ca7e1cfa108bd3f064878fbf88b221f63ea887c91971efc46586509f7b1eac485885791b6215a7ddc4490f653ee616d88d510a724144294fb7829a00ba7dac1f504293ece2ac857a9f631c543c688d711ef23e447b4faf886e11747d6c20d1f5721cc7d4c90510353e9e4868823918e208a7d2c90512053e8e22e8fa1920624144394f9f882a1174061887b0402205e3e988169f3b030c1008f9b825e118640888f90fe1117e23083e108bd3e662fe841503fd18e630b8437041518de31c85cf0c6d3e5e1d7843308bd3e5636884070be9) (ReplayFast.packedGroup 6 0x6cc84a81471d0a463e01d87caa31b3abc8bc8eaca3170df40db518988de3ac28c3c34f0aed446623a80ab20fe00fc88c888091e323c4053518590da203a88cc7e70f7a03e40a39118a3073a748698e8aa303188437d4f37899a3cda8bfcf3f22f214c289ec6b7221d3d2e2de85b7153d3d2682a90729e8f1db47a587731e921c8489e870f1e8d45f679d8f211c8a019c055812720e6435444883610fd606d410280f8a2f705a40aa507f807e41fa8bcc72122791f163e280faa2ef112c1075175808616c28b9c44f041d3cce3a48f32a2e31aac88747c58fd61f12867d0cf094545be2bc916d8bd614523dfc03f20fe1a643df516b80ea399a8b4c067043a39d47138e8b029200ec05587c0a2cf3a84752858b1d15459675387771d39458e7958f4504e63c828b0c5b71e95457e27680b69fd711347f551558c5208428a5d007091144b627e848a91e3005c47850cd9cb6049c71350c7a00e1232861d0cd21b141fe27e904ca08b0d442bb503d89fa122277ccef920e53f5e0a688f09f3b178c2f5852e9f2b188c7da483781f620dc12b4ef9912e20f412b4ef7a09218848a64e6785d2241635a826491f3010c24648f38ffe0042478c1b3036e113c477c6291f690bd6824862105e9239e35c907e831301b40c448e3883e3e72470c6b12259236e3c28f9491b310847eb48d19dee3be2467c04722a92336038914a918f1a0c36148c5826e431a1b1c47721850cfe0378362829f053c19f48bb8436399a45cc781208922de30c903c90ff182c46c423f843608fa11cc21b047108f610d823c890f11d4243448988ea122212dc21d04b5128e23b84a284af087412b4255843a0952412c87f1049206643f88188ff321fc3fc486b918e21aa44fc8c7118921c6463889e8f8f21c43e347cb90e21f2a3efc8710fbd1f2645d87c8912b22ec44a47ed91761fb244ec8db1139210e46d88428feb236c3fa471f91de1c7a42fc8ef10bd21064778840916723e4459484991f22122423c8f9108d226e47c889a90db24144364861920a2182273c8e709cd21164738844914b239c45247e391e61f8a3dec8f10f791c7e471871e9167238438f465191a21942458c8cf0ca1226646686508baf22e42eb486d9162175a435c8b70bad212645985d689cf226427343ed90da0fb2423c86b07d90a36423828c908b211414647c790920a32008c7c700211f163e280108f7b1ef400847c98f9200423e5c7cb0021457633286f2a1e701a4879464b8b82192a86cc06f21b10936111824c847719ec11d507380de41ca074c1f501d11e863c087a085e301ec178415583ee055214cc22705310996112826484c70894131424b8446092a123c223048d0926111824884c3089413046d18f0a1b423cfc7810f3d1e763c0879c8f371e043cd431f84520c7a122c223048908460fa8210842f07d410b420f83ea083a3d1c7810f453f2e2118fcaa03f01fc80f503580fe40d2878c22721e143e603d90f8a01f020c8074fe78c1e3f9a8adc02f0cc209928acc5590b51455e0c8802ea2ab04fc0535153820600ba8a8c7970f6d453e1a2840ca29b1774299514b8276029a8a4c0432239419e2ec82f58bba14ba179c44d1fa5099e03a822520ce1ad417982f504cd451e03a90e6907b21c441e514588de0f7a869c27321a5450e05580f884cf099c8a0c37b081944fe2748516a27b1ac43ac4ec78c2a3b1a80fc225072a407a89dc7c1111d44e62f585b2a26f0b2407d5135844a0e1c35c8262a26718a4274852ca2630894133826506f6405a873c22521cd44be7ef8456a23f11dc88f512da1921d62246c4750919096610e8258a1a7087434d90d2a1e31b34878512b870a0f72894c6991119449e092809084d301fc112839504d1449634c84a0a00b08948025123806a072c0495121822e00ba88fc58b0945447623a8673091922d62ca88ab8bae22ac47788b4a00b0e1480250e78d72439a88dd0630125158e0a481c3031914d62b185f48017002c07d45318a62179429a5119840a06ca3f3c8f10fcd445e274859ca22b02a407d4869920a21a41f6451b8c16146a889c65d0d85444615e8144870708741b08383079a096c1648302a21f1c843ac510da20643ca885d109011d02563418094a2131f7c4388897093f11dc24f436386c6436286ac06f21aa43622c0c225200915f62be85db0b01025e0378096a1ab435441e51078d0a4172882c4a1220703ec3f58890a2031a1487fc6ab0d8543a62f585e50b51220e44188f300de43a2400c8f11001434e1b18258812f434c8668096a1af018c86b8092a1fb13a42994097843a025a1c1c37f07060af287dc5830eb943e61739030a1ef1984331802ea19b433444a50f5804a005c06f50f38d3e1282878c2e1056602c414c50ef80c6434a1c9c38d0726103282dc79120b543b61128266a1d7418c04750e9911e41ca1b2d0d7011d025e3528364812b1b2437a4001812a000404b50e7870e099a872c6a720c1437623a90dca1c7204440e50e1852e1032831d0631105437e01c85b0a1bb00e424650db8d5e1b0a86cc21d0d4e096281ac6af2069435e3ef90d590e2225c83950d388ee1a8c2c484a2a1a30ba481842bd857a0ac420650cfa00e223a866c8bb10751efe3df8880a1971ac47f890c98cca1c222d0c2c10a22038a2cec5a10b3a17d2863c2bd2139)) (q (ReplayFast.packedGroup 6 0x46c647e889d0a1546be24285048ccb1a2c3a086650de146b602a8244a35705d43a1839aa3531a2412351a7848e0914329801304c9469622383d108e1468e3fa8820a34311348a082f8a33f0184353809320be128a8cec1d92129466e02582489f6f01e47db51998d4e095a17bc07b05ed465e33a80370fb61f648128833117608f448284190512465a000c0931caa00028cbc69b00c2241412c831108760b6c42b83eca2ff14fc8bf511b8072073c2d8d11b0b61465634486c2a23b00d489190632239422e01c908a89f301ec27c51938d1241728c6c035091946260288248a307119c206517f9106122a414c8290479451e02a9146a2fb1a0468751698c4e3ed28b3c01304953a2e34980571d150d4e02a869106a6092a8b2c0390125447e173911ea24f00cc02e9126a2c70d34125482d905a08f28a9c0571d3d451e34491458696092a89ec32f2279450e340848aa19b1a840198125219944f633f823ca25b1a04896513b89d61b42898c3150735447e09e8306911b223404951198d42095a887cf490fb143560b187ff1071434e350806102524336169809120d341a412b508ba116024a863c1410619422e86387daa07b407489886530496092419e82af202e10341c08260a03b0adc1a382449e8f1aec1324f45855e10327a1c2eb08c60c2a7a0c05d21e6417c0474f3f8f7a1f863f080ce9e7b010c196823c9e771a441254f39862a11341cd4f3781b6146a798c16f1f6505560ca81549e57012c03a8e9e9e531a241244d478cfa010c6a34f218ab2422a78fc0450d021234196888b0f9a08f278ec0450d02431a756c2391d533d244134ea58aba0552416c82d0ffe058a750c68120a23ff42464e9f8d5e1a24745d0ed04ca092c17982489d0b1a4c1254e838d260922740c2b9049139d603981dd014d391e23b913b0705391602582449c8301d40534e3d8c4a16a26a3c8830919351631482129a1f011424649058d3609d412b48f18fb61f648128833047a414412b825908320c9c144843b108e218c1ba47bf8c561ee22c3c06104ea448a2c2c043091115a682584e90bb214b217bc2f70d6a407229ac14d22a6425227cc2f7120913d6227839a890f15a429a438380da447a0a3c1471cb50bd63198849117d078e18a835481ff0a5c33740fd8bc617ac299400581fe001407e4147828e078c1c191471d5e0bd426b8ea50ece3ab4235c68521b50bd603491471d5e1a8c250888f200e3a9c17a87651d4a3ab42668e9f0ce615bc24680431ce90e0e0f1849b028e3a741c184d71d4a1dd43b7918c87073a74753876d0ee63abc2438eac869317a42f9852e84cf197437841e3828e0e0c79b84f5090a1af40f18d451a8e136427c81e7228e3d043b28f3f1e8614c4133834908d60f7a27ccf290eda1dcc7a08f3f090f1ae488743838706121c75044f589ea3cf426b8f3a89eb13042618f4485eb0bd4753448789863a9a1c1c1470d7a0bd68b2876b228e3aba0f1c4c11d49062635488c6828f396c74d814709ae3a94751838320e6223c8038147099e062409f8e9f1c4e00fc81e418983c60e0c839888f200e051c26784c309ae23c43df82f51d3e3a2c8b381891cea13d475786ab1d461b0c3388683090e13ec75444f58ece3ab4758834f22890626353847700ce08740a481c303110bd626784c309ae1af404382f51d3d078e0a384d71d4a02940de838320e6223c353847700ce08740a384cf0986135c35e80871a1e07740f18e9f05ea39d474591670292062602187c101da062217ac3a305ea16dc8c48e8485eb3a8c451919509f213d4142883f05ea161c2c2886c85eb0bd45834d0f828e130c3dfc7bf1d3a1dd48c647bf8ede1d9c79891070a610e0e0a384c31d41051e89e81470f7e38f474d8ea51d4e13347519073112e20f444786a700d211dc6878123024e3a7c7458e4521a60e0c74e4d0f899a3a8c839888f200e3a7c83f8d0f027e389a687cea320e6223c8038069112e20f42668e9f20fe1a9c23b8e411d3a391c1c1c56f1a1a343c7138ead0eca3abc758846f0705391e7518e45a00e45a473a8043209a13cc27d8e809c8713ec8264e4184e643541db8a909c7b3a6c0349073112e20f475281e723063a9a3dfc7bf09823a823dfd13d1d49051e89e8ea300e63cac46790cd1c8601a472081471e461efc71e4147890a01a4751847700e6233c866821d0d4e41cc4478891112e401c3f5883d1c8e051c33980f900061232720ce411e42133478e4e4180d2126c23b8073119e08743539073111e224444b87eb107a391c72284cd1c82051c8a14e45a2fa3a0c8b14e439c863c7c2608f209c873cdc7958073043a019c72284c11c863cf2722c067043a3d1488c8e449e6f3ce42608f369e733cec25b8f389e57077c0ee8f451e8e3caa89ed19322fe16d424284d91d4e1dc43b58eaf227a3ab28cac5b5210a2b0a8c9c49b1d4e1dac3b8918da31a14c28bfce9f096e3cf43b5877122fe3d02451d0731146150a740cea9058206e2712c2c9060d23c603988f087070f741c183de828f401c033821d040a06cc0da9095028e0d8412d80f50f823a0472080431c493a0683f803b1d014646237830aa31f11bc1864e43a232390a741c07303ba233c72280ab01f208140d99095028e463c7414e8595822bec142884110ee117a723c073119e391c05580f9040a) (q (ReplayFast.packedGroup 6 0x4b8468ec8891a1934062f485f3031214da374c13b0a5d1996444866503ee07d46808073036606c41c483851a1a1ba4970488980964b7a374c5e90bde130c26b85a88ccb43dc018804d0096011c0248d1d20da0a6c37486e71986343468c8681256e348427e8665047e20bc44491428ccb33ac19083330cca34ca836d0f7008e012402692b70be6178428a86550bde34e43c8857e9a3b43dc68e85f3009a17840238049256e145402583f508064b9c237865507be1e441ae4f478d061bd268ed0f700260124025804d20da3d1c68e82fb04ca343494c84d725c1347600980470092013418582c919864a6426084d709a6347469392d51a4201b434c8cdb024e44127a3d06d21ee0124025804d00264ac40fc81f505f6048495c84bd09863d1c25592e8a57307d40fc81212532134c1a452b18ca643dc0238049009a4ac437892b720a54ac687b804900960fd420183df254b1cfc1ae506da1ee011c024804b009a17cc2f081430602145495286530de241b43c888b907bd41b61fa840320d94a9687b804900960fd420192a50d1641b2952c3f508061bc4836801900364a041ef50f782ea17cc2f092a525be233497188cf014e43dc97292b10a2a4ae437a82fd0d8643dc13292e11a194ae60fb81f925714ac62f485ef099e133495884b70b560894974d2e1028d4b9e1fa85e10caa1bd4345879ea5cb07dc0fc86670cd200ba971c077119a4a941a452e19a2209bc69352a5899217842f784d325494b7e15d9242a52707749498e74a5bb418c89151638d22458a96dc88105924b6a416c67f066620b296dc83304ad4b6602780dea5af399c29952d58be617a40fc81f502420bbc29652d38be617840fc80e501be014c28952d18d5a1b0a963c2e700f6399c96352cf84da0242966d16304960d2c2bd52cb85a61a8441b52c98c3a0832963c5f30bd24afc29652c58bfa42aa961c60308461e32960cfab08b54afe0418f46a57b18748fe8fa7208123ce4798162a577071c2c5919ea573196432d802ea56f17842f784d30af14ad634c806922094ace23f852ca56307dc0fc847d009a00ba957c5f30bd24ab60c4852ca39b18748e652ab83f207d42a68120905720ac067510581564412954c0cd1589128e03184a2a54f1b2483552a58af2461e0fb85e10bde461c0b952a180c609dc95052a384e24a860e78092a1ef07dc0fc90f6a53f16d42bc514b8122452c3ed529d8d2215fa94dc04d009215e294cc5e10bde15e294bc48b20c6024294ac4c70a594a4e1c288d29b13185c9304ccf886e116a665cccf0a0213ec6654ccf999e140c6c4529182f6082245cc60d085a22e2745c6bb01063a2a947c34d048d4a360668200a517120c23f85aa8d9f1e1436785f4a51317f48e441ab834a06ac01752878c2a17f442452858ab2170c2bc528388fa120428952818e721cf4337527f8c2a48347318632a4fb0234099527b889e189c0d68212a4f3113c0cc820ea4ef189c0cd8210a4eb189c0cd8212a4e7113c0d4820ea4e317f4919526f8bfa48cc8018632a4db17f4919926ba00618d2934c637025e499e3fc88c8a4cb15d428d52638bd617942d65261841a0ab640d863285530ab41f282a8a4bf3e947d484452492083437e80eb0a6d44e631291390a6d43062ac8625094a170c85d85ab0e8605d48605233883e030c100503b90ea116247dc5f923b240ea3c4c72f08421b7c3c488fb11fa217c4279232a4bb116492dcfa10f5148fe304923ea4b31ae413152578bf63fe292ac22d07821b042378f2ca4a710a43d791a4a4a310a4804524f884a0f4c238524d80f609827c6c6c11f1942de30490b6a4971c0c924c4450c3a1eaa923c4470819491627880b69feb14ec7fa52438d1a0922920c6030dbe48bc3c651e382ae478a91fc7af2011432632f90c8a47b17fc3c6523b8e960c4484187a8a4731094238485990b20b6a91bc07f04c148d6346824690b3208c42c461f8c0a187a919c22d054e0cd61f58334a4631c0c3d3522f851223d447e8853109e1f4416b82a704de1c4a916c6b10e1148ae12386910d1a1e8a914c2890555489e306879ea44b17fc81d522389d2144a910c3e7066d487e8e28874a40b13c4902521d84ba425a90dc7c9116147be30c91eea4331ca47e552178e92485621c87a8a4270e5c1cc81a111c148464568598a3af3fd438a85d523ae235a907cfa5241b18548db520781ae481a905c3b908b1482638187aaa40f03440175205820e02da901c31506b148063fb878aa3ff1d0c0ba839ca3fb18748db51fb88b221c6453878c90cf219c1ba450590e214128fcc6c10ef947de302835ea3eb219440f51f38d6a098a8f8c74b0f5246f43bc51ef8e921ea28f6c6c10e3147ae211860323d31b4c3c651e78fa21c5a8f2c5590b5512b6256866ea3c71ca41ac51e184a20dca8efc3110e9609441b98865121246da85bc54f216d47763608778a3b71c0c7fa51d991fe227c3174ff59fea1eaa8ebc89b0a1547563118fc4a3a71b7c7ea90a1054d0fb6188825107da474642b82d6a39f16dc31b51cd888a1ea48e5cfa7041947260af81fea38f241c8e2c8f71ff1470e2ea850a9f271d2c7c951c19fde1e2a8dfc77b237b1f3c48451bb90d624328dcc7530f5146de21f874b0f51187e30f85c10c9946d63578262915b22b4486487190e223fa8d9c691048d) (ReplayFast.packedGroup 6 0x4a3a8a1c045228546660379198a30f01cc8ce48c5809e23121b1c06d06c53e562258f949f9b105c7e642178c52085a741c0571d0545ce214923e849b015c126514b888a3ea47d285aca293112c93a45ad8c3a439c105874302ea16b289bc5f90a7618d219ac3350549447e300928ca1df180422d8fdf251943ae2fe841b0b7a18cc8019288a1cf11143d450758846180c40888f703fe478c7e5506d885a05bc39f8358a09f18648dc50298c3210e43a4925b1dc9407e27485470a65404620984569ffb18747d48fa504160d9c3d443798c020de210bc451023e085a7a3c6150c653cf63098ef98bfa18ca772c3c908bd37660d691729baf3b94105436b9f4a1e9c1b588689b970eb422f48f3815600ec4794dc58c3605ec1054dbb821e05126dac6291b4f043c7da4d978c6635ce73187a89adb10e48ed4d698332113c1cb4d558c0608026a8c4e90a8e145a6a4c53f025d34f637787a087cf1f541064379818a08021bbc37907ce0dda699c33302c5241603089049a0f182c681c4e91e41340632387b099df330c0928cda992f34ac0fc82c1192d337e199823c997734ac15d868d07ea100c6708359048d32de2a290a6993b1a0464e4c9f80de327a64ec045193932ce0fb81f9137226ec0174ca98072452a650c02320e932762458ffd20a11f7664e81c90fba20ba64fc6a71df132763408f3c992b40443c642c580a20b12005cd2b0016325487b8ca91aa232842f488c70d5a327c37e85f30a5a43dc6548665193a11bc2a587b899531a0c15d92df19a60144463865d0dea15148294ca18d0643fa64fc18921ee32543418d071aca35a46dd8dd904e20aec6be928f0ece375a64bc0530a22039a64ac68321b619946838683194232cc64b8c951952070c64f85e907fa100c2f790ff0b5a0e8465d836f0b1a07ac5ac4cb38cca328464b8c9f1a0e32a434184070bd20ff420185ef19c2327487f85ad074232ec1b7858d196e41b40c48cb30e0630f408e82f8996f291c52586650d0643fc65d8d0703f2004c65b834f202a0f6a650c6651942337c64e8ce180aa4b7a66fcd070d0607dc2f485ef03ea43fc0ed8cdf230e004c0d992d10b5132866508cdf8be617a425a81892529334e02b92de9943341c94c400b9a56002c34682bb19424a3c68392df00ae331e02a857c8017002c9764cada58e01ec663480180f64ac2005c6651abe32b4005801300f6337c4008123024a340466948019a0e32843328d5f19c2340c6568db50016020c6cb858b1a9200dc0e3805f2215002e6838ca10cca357c6708d03195a352401b8db5038e017c8738dcb19de002c3ec808e801716340e3805f20aa1f9c40090ef1b2e4afc2c082c905ce0d8466f800b031933be3328d5f195a048c9588cdf024a04a46698da719cb0b0428780e499c307dc2f485ef03ea01fc80f8385200a16a40dd4cc7827a4ac2656c27b1a1932863328cc719424ae49744ca199424b546564cc78cca355468392df0576015402880130062015c7338d33223e32643328d5519c2339402e8cc71b6a35dc66981cf015604940478f410fb2365c3f39137257d331e02e827d19de331c6b68d730396452409290ea9a6735540098e6725c9341e33285f30bc2341c6998d3d0d1a4b7c15d805100ae14547a38d55258e37126aacd55195a327c1398ca09b8b17cc6838d3d25be004c2f492d699cb35f413e8dc499c3339413e8ce09a7b34cc68386650be617a464e92c72052328496a8d3d195940a668386651a66327496385f30bd240a469e92e8a053341c3328d33193a4b1c2f985e9257234f625f852e993b34f464e8c9f04d63282699cd070cca17cc2f48d33209e4ab4814504f8be60fd42f0868d25be0aec028928f00ae14548c7879f0ca940a62f985e91abe4b1c96b85e90be6413c6af4d0183f23402699cd07255e4bbc1608d3300264b7c68386652052357a977cd3300264b7c68386650bd24bbc9788d5f010601ec85352f19a0e4abe25f92ae9ad335941368d4c9aa335441368d68a5df34cc00992df1a0e19940fc80e72052357c975c6831e8d40a603d81449a67341c33281f707ea17840fc8d3325de4b7c15d805120524a3c97586550f3e11bc889c305022205127a3d1131e8d4bbe68385f30bd24bbc956c4bf25594bbe3328d5f1cce341c972c5e90be64b1c2994d338cca1a0c3468d329abf357c9728caca5d717cc2f080d90a29350602781449a674bac64c4d079a0e4bb46a0868d05761344693827504fa344468a90e7251e34d43b28d329a8335049764d07a5da004c96f8d4099bf339413d8cde9a07341c13d8d02a5db199464c52e788de34e2971cd1504fa349a6aad2e325cd350626892ea9a7b350413b82711a7935066aa826d1a814bae686827b1a4d4ba66bb827b1a814ae613e92b89abf4ba46af826d1a914ba613a827b1a794b9e6bb82751aa94b9664f826f19394b8e13e82711abd4b5613c827d19394ae665682771a914ade0d081eca56307e40fa82e7024144160ec80a69a3b062417c4d018582037a162c68d058a0922332cd010cca43dc68846658cca34541358d1ca0db07dc0fc8a47149600ba692cd2504f209cc69e4d259a8209bc6aa4d018cca345469382791a39199633281e71a0241b48738d2521ef1a0c86d506da1ee130c83650f7a0da13549574d0180e201d403b8d0120db)))) (q (q (ReplayFast.packedGroup 6 0xed475953cf889610ac23853cd803a03829e5c70326163e9c92453af88aa4eba9e4c76105e54f1e626825118ed4f1630c91e2a787234c73a53c182f20dd29dfc17504254ece8f993b2a77b187482053bb8bfe14043c653b980fe44e29dbcf9d0b554ed692c900f04c201fc2d753b3a01e493429853b19c1609bc70e53af82461edc69c8d3b275e0bcc18553af81d21edc9a883dd1dad4c867e78fcb02ae4c829d6d27b16d94e660ab9398a75701241aa53a9907a09529d3c7bb1dad4e9620a845c8b5b16b463f53a3882e1e2a3b0c7611a754dc69b88be290b31c0c42c53a182460c32074d38b01d14e7e3a190e6a73b0eb45e5539b8c1a1e8a9ccc0b903f54e5e3dc8ed6a6b310549ac52318e9648c2166c2cd0f4d13d613c8e3081d303a420a843909ea30ac22e887310ea3e9440891ef02de48cc64985cf0f5217143a58c7f26ff0f3c95b44f58f6a03a469c841509ea31549cb937f18fd4e5e21c83b10e96116c4398fa523de439c6499381178113d620a843908ba21cc7d48fa5261647bc5e08c93033648c43a1874b18fe0c541e784f4a72b064484c53938a7e3232995c29726554e4625284daa71f4d341bc538d879e41b618a906ca7171ee445c53898da61e44153822b06ad4ca6306842d26514c462159310a70f1cfc97c42d5850e0b52988c2c70f220d6a8dad311236a39729c2c73f1fcd4e0e20a8378a6531cfc3d145ad97ea094462a40e981d21e1c3da83cf26f64ca41d184170872116c4398fa51f5247bc63d82150c4a15642e285ad17554ca61d184170872116c4398fa5209e21d447b8d3923fa08545de8d3b1a0e4ca29b8d1fd16f14dbe5ec80f316f14da60938d54a64b078410951aba5322e22811c295081939ce25285308d8f14c42c082f881d303a49bd841708721b1c18a845d089a21cc43a8fa91f4a20449a5936f0c3a293687391ab04151b1e07486c726f51fb62ed85eb0a311b1e21c841708ba21cc43a8fa510224db482793710d8e18749c0936e8d8f10e420b845d10ea20444398fa5236e4db2146c3c708bd09fe114932682030eb452740e98f0e1edc69c937b26fe10e420b845d10ea20444398fa51f521e1c3db842b05364dec16480e91dae04041d68bab149a294430193691aaa07fc30e92c9249200ec05d820b01de1bfc14681490f9104065f18ffd16f103a620b843908ba21d42159075082e03a4102843908ba21d447b921926c621e44218811051e10ac14d82c904520c5c30193691aaa1e3436380b901761b4c163828d04561fb413f9325023e040213fc0b9040a0b240898101075a4d6410b84e9032e408a080ce73024a0404033827e81d3114421c845d10e63e945f1904f17e2047c07453818336085a9bfcd3b05e54df67f98d54a6f7048c18553798f0a0a4c206530b8c3a4c2a1b5c36b05ad455e0cb9156a6ef1b7c14482a6a6eb4d347e75373885610341aa824120ed3f867f08820a6e34a8c613536fa5462e229b6d2a31829426608d9098a6d702e47ae536990ea21cc83a830f10d10b361f582cd06e54486220820c823b0474890536783ee0c5c7e8536582ae0466301842326be07fa089c11902254d8e120816b06b54bb6079844125d94d8672f924d1d654d7e7f98fcaa6bb213c40a535b82de0d529a7c3c7269d4d661bc8c76a6af0de46265355891e4a129a9c07f04c94d461e483b116b54d3e1d88be2a69b3f7c22e534b8332085a97dc60b25f54d267d5845ca68f10dc1e492c11b894d1643a845ea6870d6c741857ca6830f1c1e48b26a67f10d421b8b96a67b14e4825533b8172355299cc2870819101e7898f070e163c321f9c40107e6101c07f533796da061c58d533588020fcc1ab4113822600ba999cb5b18f605ec5d5533186ae0d6402a8248a65f27dc4fd866ea65b1b7c611532b89de1b42994d23d17714c9e18b802ea64b294c1d689d2a55f182c24792af0aed4c8e43a881125454c86394835ca63f05bc97c531d8c16144a98dc29505f14b4e2f085f325a6145a07fcfe901fe103298cc30f08020dcc12782f8a62f0144794530f886a4c3a98ac24f05054c4e7ef845ea623396c734827b04de379c9808e5ca61f10cc61f530d86321032985c0f30419081e0c38206a61305bc1ae530786320d72982c40d1fd20a4c33752b389024aca981c37917d93d16215833d1e894c0603a8260a5ff0a1405c822b058d4bf61f582d6a5f7123c28940b181620a6297cc48f0b9a15f297bcd3905e54bd619e840ca447182c91152f38ab615da978c5450a354bbe0ab87290af94bb630d820ca5d321d4972c81106f14b5e2a29042a5ab151489f52cb81d63ed2963c44f08193a060288e80a447123c91152b9830e186c10552b190fa3b92957c5eb0a2548f636e923ca55b1b0478352a38c0648ca94ccfd50c063fcc9195295878a117a948c6df1e194a3e163828f06154a363128532a3b7110c8ed51d38846474a8f8c43f23e134ce0208d32a47f019c965520980c24a8a886c0692219433603390cca3c7110c9044cdf8cfe337a8e4c61b25211e261e08788a317106c8e4400180660002896c03d22593a860228ea08b4305448c5405380a61682146c21f05191f1e10f87c6908b087c42244e788f2139a8dcc41f223d439e30e90e6a09f10fc827501f8c42407a6aac4231aa935463038d5099cb0504672519d8d22) (ReplayFast.packedGroup 6 0x395c18a840d055e1cfc1ab4e5797b21c0c5f1874b076e3b548658ed09bcb112c2384cad85aa01143c0842b024632b40fa844b1bca406c72b831526c21034a018eb3055e502c6f74e5799de395c6f7808d16b6094438193fb1d65406e6a293ab00e61004a0f80a7048201249884e57a78630fa6f2d3cf195933be1da83cb16b532b616a80450f0210ac091901b08ce379418a8e5727d24fd485882af057210346568cef1931395e18a842b02460e64a1393ab1cae34549eb8def057a04947154e57a802395c9ff4de5a812093c13191f324b2493413093010d5e01fc6f2501b885611c402282d507f2111c80d900f23e6493498093f521620aeca0d9250a17f1ad438442d5808a048c16a844b217e274c3c0842b03ea3fa49ca873f26c542fe3c0842b03ea3fa493a90bf26e6294c61f8c7b0eba1c0c36087491e0a3c4488393f8a6e70c549b08d68a17f49d41b0875d0e960ed476a42d5a7aa4ff42339411282a0c5402287810856048c16a89ad172e42fc38186c127ea3c0469386b524274de438450bf862a509c909819d032650649b942d5862a01143c0842b0246111485f824f27ea50ac079930b27ce2084206885705a950ae022878108561b04693942b057a103406282b3189a183c96a542b9c62349c15e53fda7aa10ac8d29410a7eb1abc9fa53fba3e63b429eac36127fa4f0e1b083b5275f1d2c3608ed526123b3285fc61d088a0c541cc94270e8605d485f53098d564fec3ad4045a85601149848449275e113463884511766048c5f493d516c602340bc87b71bfe4f0c74a53d5a75e01149848449285611445d9861d089a31c421883f927aa1ed43a591fd120e242448688110f9e208c9e4820b02ea061c643862517d20e8c21591dd0d821ca41ae8243218a43fc783542ba75e0114984844917d2113463887b5285d4dee2118378a6cb1ca49b25309a6124dea9e4c15726d3108c7e75319894e14c2984c04508c60114223844b28224ff4233942ea52709447614045a8620e8c9d7942d008a2fa49b482e705d2093c21587b71a7250ac5d993c9088a1874638929323fa1d2c360890923e22104432872905024c641159308a5272ecc0918b63011a05e46ff92931d2950c6022942d0f6e34e49e4942d275e1edca188c70a6d350b49d7942b176601145f4828f27aa1edc2228d39279250d417c86fd2492241c485890d10221f4441192c926d23f92a1acbb301d647343a58c70a867111430e90bd249150c65f4942f876a3b5aa16c2fb008950ae10a8044a8531d2463d5427862a0e5aa12cb79164e4af45f1532188464c829f6c0b927d91e3e480878ea8470ad42065421842601e47da541f808e029aa0ed099041d506e2ec85dd0a6d4fd6361842b28354ec62748536a6df01cc0d851b596f21d2c8e64e57848643fa6f9c4a51bd3189429642538f6a3bf2022d3f5008a4afc89a93af0856048c1298c4717d2395c18a83cf070a2d8c04691b51bfa37cc64c8c9b1bd2164c2068c8724f62ecc17880f31bcd46d60918c471a8a2ecc9e880f30f6a39c272bcbe9188e093c0918261249a01fc1078bb301e633749f38f452369094e1e6846f04c6098492686af00fe083c78386c127f902269d88e12808b4fd402283cd26f5011604493f502460c2c2378d3908de3b0c69d8f451d6209bc1368f071bfe135426784c31dea3b7c7758681008a45fa044d3f5275e0a6c1908be907a611bc5938ec31a7234ec7a28eb11cae37fc0448239104e41549fe8be327ca094c7da86270eb9094e5f193e517b22f8c1298bd90eba1c0c2c18f13094614a47754e578246395c73a88cd1a8a4dbc7384e57808e013471d8e571dbd506e121868506ad4fae6c28dcf04f2354a971d2e319314d8618a936127d5501635c807b04c94d860fa8315085606640d493ab206242c4157840d1936345c13e8d289bcb37945a28c3f011a0ecc6f74de5a80a37940798b1b0e060ecc7684de59bca4d841b38e6ea83307e46888d2f02420b4c66d541597b24f645bc501b8246406c61f8bab16b603cc04683cb1cbe37bc9e8c071282a029a80dc123076a4f447598251168a02340bc8def1d1a01cc80d93aaa82f1aac3ad5415802a04829e8d3d1172d504e2e281eca8135024a08d405187d50260919409168a2e5c04683b302f23a346f7940f91a601cc0535409a81210ec75983b3281b4f2c58d540b84da3a72a04c2512809501e30d8445209e061c85e5405a7b22eaaa01d401055e103464d82711a255006a00827704e23a6aa00cded04d637aa9ffd3ff04e609c46fb53ff9d7a09f46f653fd97b22f8c5bc843b27951d7e355875f27f7195c36153f9a6c64e529fbc861101d4fd69bd842b1cb31ec42384e57818a32726f2cde51cae09f472c53d184a24f429d5c42b00e64eac05353f3862a4fc60cc93eb1ad14e563148213272a3ed29f7c2791d354fb640b8d54a7d70e6c35c826500f6083a9f4c42b1c824eae12093aaa7cf200466d53e58e963c629f1c7091e254f8636e8c82a7bf01cc0db53d5a75e322c9ea83d3079a4f7a1bbc86506ed4f7e5fa8b71011a31fc1d182fb18aa16b421d86c1050620fc7d29230a7bb1d0c3d653db888e11c29ead3d517824ebc64582fb18aa4f6622093caa6e710ac206937302d641da9ebcd151cbe103403c9046a7ab4ebc64587b1279d4f4e03a90eca7a3)) (q (ReplayFast.packedGroup 6 0x4b42998c3331f954c8e5fa804517be1cbc9af52d1a3164a8c59b52b9809205ca90ed37b1fe648f28e3c43d257146265cb8603238e47f2742c0571d09445e3428740a0db23fc40b918a8f1f005c00f80a68e7b180c211878f1aa903a690e8ecc808b03a402281230e7a0f341864e0f890611f42bb473d8246011418680451c1e03a418a873d0c1e408e39f93308e7b383c216943d01d211342389023024601143c083150e7a51aca508cc3295a3fa4870840d202e0b8c1cc8e3520da1834998506d8f224a0471986ab0e1638c2811ce0f20da03a239ec73d01be07e4811473d80a2013c1aa40e9a87a085407447398e9650a2074c0e9264512b6a1b887281d303a4a59846f008a383c216879f0c1e51a2074c4ad01d20114a3e947b018638aa256c045095a383c216812301ca183ca59846f0f3d1b1e26d92d109c512b6a59943d089203a4a3e946d1c1e10b43c08d151fd250f4022812301ca52a4811909d0c1e100418c87a30dd6143c38386c681d312b439c80e9008a307406187b91c751ce6707842d0f0201141e994b30e72183c3d1933108060c5c0b78d0706b64b7c0258013037607a239cce0f265252cc1e980451c1e51ac216943d089252843c094a5095a330c9d5831702de0d6c74192df009615f40099372895b383c022812301ca183c88b80e9176631c43dc8e0f085a1e7c80487390e7a12b288bce0f085a011409183d3222e07e42019188a22f383ca1e844907a610b4091804501ca183c3c09023062e52d4a4f801302d6011c0f981e9222e06eaa5ac123008a50f47078781085a11241e9902306323fa4072860f295252d43d186eb0e0d52d602281232952383ca1e873d0e0d527e0918e0f008a037c00e909d287a1e04216844907a6408c18c84011fd2039430782f921da194ca5987a30a1e527aa59c73f1c1d408e8119188854f104c15354b18c523f6a365c4a50a6d12b60228a6114ca50f4383874b280e473464380eb0c4a12b428786f5094a1b2c29b54af963602345bc5331885a4cc43d154ad93020f2c4e954ab885a006c94092d986b201541ab5189a5b246227bec75d1ef952a6014801b01bd529e30e84450415529660a83b51795528e07593189ffb11147fe52c9888a4b22a4fd09d01be1b1c01487069c1f50f410a8e0ea8d3048c072946b28d1524630585190bd615fa707ce0f2645520e25291389cb3512402583549c1f1094a1e84491c1e0f3472c4e0f9c1e2f0463f843d293e0f4c5b8861d277a1d2ca414e0fa646109470783cd287a113472c5323808a4e828d5d3232859383e02291ab008a383c95e9490a943048c072946b1c55527ea1e949d884a112472c53b185f216049d8549b8f6e526632a8f0c9c2709cc70954978a7e031c09944578866115aa48c045064246ac707843d0e9618748fe91cd120e24347d280ef1022208c1058181292227e44fa949588463f3c4798d54a92712949db5491901e4a8a9dbc625276d523e0bf8179177952362e185592917123c80954898d161bcaa43cfc10f55491614a9244a90b29345bc54839f4e1ea2a40c7d10e2551fe2778f20a8fb33bc5f183b7164d47d68fa8370a3974924222861d239551261aa9449049151ee59b8b8928f34af460a54778d1a1bcaa3ad3d50f5543863c290e090a3214446f47078e0a1c1c33754738ab2170c305848f0aed197632e86f2a8e31bf4924546f8352068c017436d887e1874873836d04154c363c1930ca8db013c028835aa6bf4d7c5fa51b5a36a2f8a96bc4e925ad37de6fb8ded04de37aa9ffd3ff168951ae06180c5184551a62378e3aa8cf2d8c0468be8a88351045b85465a83e011c00e80dea8c72cdc0468bcaa8c33514039941ea8bf47bc5b6545d9a0e2fc2a2dc8ad0b2951662af85f4a8af321c6838c82a8ab104c22e5453849e0e5aa28c80d03a5513e36f87031ba112b6299853109de12b2a26ca7314ee00baa25cfef27894626a24918906a94f0e22193c2949b18742228fa91f4a2932a24c3550d220d62a23c7430b6551162278398a88702040db52c7862a4b1a42cc0f310b24c2a998c3570d1a4cc2a20c08d17e950fe0918308a87b01140918306a7574ce49d5543b921a208c6e254398f02341aa1bcfa521cd50d69ae82aaa8631a347fb436b8886214c1b5542f902221d4a16c43908b906c603c81b0a857241c65653ab883e0d5c1ac822b02ae4eaa166c43b1f4a21841668868a84f341c61353aba75607eaa11c071014d5066453845ca817229c7e54fbd88863ef2a04c4fb2285500e221870305b54ffe0468bd8a7fb112c7da53fb879607529fcd2bf0a614fd66498dd918fd4fa63148fc491df03ac4774f038e063c0a9f3c6d30f414f5e7d28caca7ab205c48653cf9f4a4f129e6c7fb02c54f0e9e58bc0a6bf4d7c95153aba6ba0a928d5d29918291e3e40c878e9c1f46ac5e04e0d818630aa700ce0d1c0209e470753798bda177c2bc537383d217140dd5363a7fe37bc75982751d990b561e48980808b0b549c580449baf186c6eb51d78a7e110c38191d6a6c311840995079a11a004c83c5351808e4f329a0c7b91a794c4610a8bb2a4634d446778be8a43b09bc759501b833a487272bd34117d20f2c5b14cad887648c216ac2d5008a11bc45c433d88560cf4a1142d585f60b540228781085632b45ec8b2708864f2c5bc81f50896) (q (ReplayFast.packedGroup 6 0xb3618882cc9a07340c63d4509885e01146238c5f18e2106c18883ab059a203c1bc93411905063e42d8045031e14249138c348e43104422e887310ea20449ac8311074a0b32284c85b031e062c022850918d63164816868fa7ae21ca284c18b2986216c0c7841108ba21d447b88731f4a3f8c284418f8d1e311a0c5c85b0f721c82003c18f000e062a390c85b046a0114390842f1a7a4dc461a8c47189a106c9748338a6e3216c11a8721088610bc69e804526e2317c632938f882a4e3a9b8c443085e34f420d937108ba21cc43a8fa510220de49e2927b19194dc620d842f1a7a320c1bc880f1f4a4f1493d8c868e43216c0228721186a311c913cc55082a52da390c68f0886011420a845d10e63e9439093c5217349ec634472188861a3c20a845d10ea23dc4398fa524f63f8c390468f808a317c645841b1fc6180c47a88ff1f4a205c9e283791f9e462c6438c8302ae2d8c2ac85c50c1615ec2bc868f21713efe2118fbea36b0eec897918a9f7f241c4878fb1a6be3efa42dcfb117c6216c5fa874b008a2f7c1d5831117b2110c20d844b046a109c3818cad059a2424407886526060dd469e817508de084c31294c49f6346d49f48fb0a36b2f64381846f24f646d47894fb1808a2f7c5ec8b2707861c0c93d94c717e1216e0228bdf1f622f8c188841b17b23f8c1d5885aa36b2fc4470908f8e923c627d8cbd90c0601145ef927b17e24f14483881123164fa45934f7b901e0de2769d3d506f127360fa87810c52183c27485f51fb63f9c377855d0aca3fec06ac0dd01aa51bca0e485b859a23d242cc31b07351cae0af8fce8e434f1464942cd8e960b3238fd3ab18a91c1e301906c8a1331546568c7e846b08d45e54403892e21ca19cc43929650cde4398fa523dd0cd631390c4853f3ea47d292c9249203ac14f4235846a4e82193c3bd07862d8a155c4390c3a3ebc22e80eb10e63ea47d2820b21ce49240ba87430dfa3faa14fc6fd05f10a2e1de8bb2846b0cd42248045083e030c5ef885916f2111430e823517c650949b891b506220eac3a594072476241c48480eb17e20a1c40888650c4a48cc98181fb06ea17dc9d8815702ea43142e28559211e15ea11acfb1046a21645bc861d088a030c20f8335008a048c237828b01ca2fb498194a10dc2203c7198fa50f221ea43b48e36851711bc5bc89d3139e2f7c22484290f02183c274828b053e0cb4155884b05521b4c3d191b30e761cdc68687071a0e3aac9958bf10e1640fc3a48ea70d563aba155cb79088a3e942019484853f1874222841f03f6203c40a8813295a3ea47d287d110be0fac96487a90f5647bc07587690eda1bf45f8928d067214e438f428b88de2de42228bdf083e1e0468a8e2b215a3a74145832706663b4c683879117e23b3c8f7829f21050a2e5bc844503f6203c7d291ef28b908de390875a846b21645bc8445066a3ec442c8b79008a2f7c061841f0c3a08d45f693030c021b8429f880f102a204c4718fa50fea213c44e87d110be03b407794970556142401c83eb287e08dc38c876d0f5108de214841f244e0cda11ac0c316f2274c4e7804517be107c214860f0f421e7c36986e50dd608d491981fb0ba2057c0ad81610e6e40fc5938707046e0e8c19683ab05522f8ca5d884a846f1a545bc84290c1e1e7c394861d139a01145ef89d1046e2f8c8da8311247647c407680ef0e560a2c35f921a846f1a544e68bdf13a20b241b083d104be52ec7bd8f591096216c9d48236846b10a4307879f0e521e8436980c30c3a01145ef841f0892203c40a88131f523e94427885f2592082c15582a901d603b4077828707d608d4a1f8337074652ec5f191c706ce2fc43d686250dfa4ec2a5dcfa508921e045268403a3de100ca2e543f939a27440af815b0f82200ca6848b38da6494242cc215066b50fc19a8b8927b23002398c43728a90cd6a1f8045066a2e8461a828908822162395c7451166241c873471f853e1c6219ad4bb17b108de37f87010e560cd411b8651064e1d14873871f12111cae39587310ca11c7e19a871f046e1942a68c61d088a3ea47d2820b23de439c3a5818ca99f1ab433754bb851250fc22194bb103a4c2c5bc54cd98be0f245a854bb818652eaa60cfa523c550fea60943ea95b1064a56535da4524d7488f54c1a9822f2aa62d4c51da1489e3949226a9971b4ca64c60d24a1531e7688749298b238476a54c1889601140618bdf17b20a2422194c0a597184496554c3888610fc61f54c1a976215438188ef05b552fe36986e10f423192a5ec42908e152ee20f8811109a211c0fd8327054952e669d8d391a0d46ae21191aaa8a3514440954b7887252d67f6887529670ef422d535f88464d7aa56c80f102a21a442783eb06460a92a13d04f284d529621f87532102413a3e5c15b02c21f2aa4fc6fd0e861e92991c43708b93ec69918bca9c171bf445b45178d12092a24bcfa925910fa67f18ba085bb0f0460540f1818a319430580bb018202e451c8a350846180c07881270f923ec441784e90da61b5c11f85170a32132424b84990496382a16cc2dd07d20b62a3ec0452532302aa3dc6850d86197c3a0546d8e1a1e32a35d48b0bd6410aa1ec81912023f8aa1bc1a12853189486253ab8c062d14836d06d1fc54dce1e083cb16a14d7e40888f71f9e0cc47e552d18c06) (ReplayFast.packedGroup 6 0x1c9418f437f8da61caa1bec251076a4bf48f043638c1a15da155cfc1209d0a2e8de877c849b0b5c42b890b1959053e31493be81e3061ca5240d5833e01c40f840c1874e110c8ef406b842a0c1a003c14f000e035402280c11a7a31945d0844500d64e3c62f406b818234f403540c1808a2e840228c6b088a4f2c61a861d147228d4211860305f6317c7d7845d01de03b443988751f523e9440888f70416439c924921f03fe3f2c3c681490e361bfc38080c10dae486a06ac045000e2f7c0a780d5008a34f463280f118be062e21c938e81e3011469e8c65244e14fc2178d0316a2023409987f911be532c8f640d5800e053c0918e0d084e340c17d804517be2d440468c350e06035462c82511d8637fc8b58f1281ab011461a844b18d61c9c6328a3714760a6c07885390c5213a406a904281e301146358b5117be02342118fe511ae237440887d3243e3f3c098815901e101ae0228ba118ca489c03582fb186901ae222930b01e63392003c363049a053c02281231da60c2c147818b1a7a10bc1f48ed707ae3b5c1648d3b037a34e41b0844d081a0df41bf837b1d2a3c64761806b0d4a096c41c83f1051610441558749000d0a2e5d98c8308360a7c7bd418b849a048c769830b0592053c14d818b1a7634e41458439082211744398875102223dc3e3804506f21c8464847c789e63ea469d804526b21c8630193310f1a1e2c6aa8fcf1d621b5c36a832b0176030443487c71116122c7428ede8517322c5d98c710e4e501ca2b418b829e0934769812306161c841d1828f1a76062c69c8045089a0a2c222861d211e104422e82ab1f5e21e412782e905ce0dec4218f1323420af415f8e3b1e1a04943858282a11f322c360872f1fc63c1c78b88f50d0a436c14f472183160f0476b43e98782062a1b1c123049a34e40a78045031634ec185828f07d23b5c1ea8ed3089a0d8c20682bd057e38ec217818b07d23fb439080c510224d146414fed8c164b521b1c04507aa0d84164812306fa0dec1bf8e951d863c6403586a504b620d441d9007112a423c6ff8fed0a7e0d8c77a84bd1dd5423ea3394af08220aaa7f6c3631dd601dc25b84c3014e3b7c783803120993b4e12681231c1b085418543e987720efc5b1424d829e0bec0a78427049a340c1f48d3d1c1a3b4c5cb841b06f2111430e880f1f523e9410591ef21ce05d4628874328513b4e29f818b0e06106c1bc86c123ce20526a2c0c526c20de2681c44b1a0611c2126c14f07d234f421382fb1a8a09346ff94af27b24ffa126c18b02464f441268e711c76049c3608ef509aa3c1a6a2c18b008a112c6f283db24f635146ff93ff011a106c2218b691da6517a6a2d27b024651846a28e3b0712423c974471f83124174342879c87d3053c17d871f029e109c0228fed07460f4468193c3282246249ec83e9278223d2681c3d1089645246818c7b0eba423a7f6c18b08e2469476b844b074e5042706cbb927b2313238fc14f05f638349e1871f0c06110ca1e918b27c938360c5814f084e0114091844b08e20f6c93d8e0d1bfe510404693ff1fc6512c5b64e0d87b635141c28e751d86012402590af1d6209bc7064e5388963512672d1a31a91233e221930a849b4d44467414f829e08c60918455061908be8d99235215a09348d69490829f01140a78c5f008a302c5ef812328fa31ac0618429290a52fc72986c11e0e3ac471d90f70d0608bc11880e519ca144476186c31dea3b7c356917f1dd5394e3d080e51ca53836a3d8f0685bb08b4758414f82460c340c58e0d0d823fb4214814f182a1d2c16e94691e0e3c643d086eb21fd0b76022818b1c1a0b7476b414f9c1a3fb4214818b0d82011422391dd07a2518c59b815f28d23c1c6ff8e7f0f421bac02490f721fe053c85283a0a3bb3834a5e8fed808a062c16e8c2b0e5e3fb47f188eb11fe477440b874b26da4b44a4bc3d11dad38360c58045045a3834a43c4291d6252168d992350f3938360c5822d008a3ac4a42923525223832a42ce3b215a3ac2058c6cd0161517614483eca87f03ac365514b8c4a452aa1dc1ad042d50961608308a7874f0c62a53c1883a0b32391c6b70e45207e9de881f10ca4f02a0ec2890832211a9e0c74b06220ea49e0541581d614c2a06c445287647ba365c6250d954f96a068b4486470a24210884d108e0c8c9bb532da65a32443708c2aa65b1b749964d3d885e34f29d8c3bb2626462a9d5c42f08194ea620d94b4a6b331fc6839358a6634cc47e753418d1a1bc2981c0f319b5487601380210241035610981a301a90dd61d483748e4f108c90e455f8e4e157c18f4235874a115a0c5c18b27524eac5f4821516f2111411a842f008a2f7c20d845d10ea20449a09302a7570bec11a53a9808a2f7c20d818b046a2fd417d94b717d14e867d091fca6e33fbc8fe428b97422ecc1458bc1083610e422d88a707d14d665e091c7192545362ec914ca6af10e4a4352e9818a3232913c0c518c9487e6aa8c6a9f7f3efc3d54d03a7ca49d43ae485b8c0646d2395c60d20111c8620d837919221cac5b4418b83165052284c4110671063e301921f2059062e42d82350316063c0fa80450a121c8461a8c590d1f10541d8868f08ad1c86a61842f08221c8461f83a508ae21d4408934126ad1c8620887810e42117430788731f4a10441de93c51a06))))) (q (q (q (ReplayFast.packedGroup 6 0x496c9ae54df8c1614628efd1df242953763028576a9b7185c31a8e6321cd3c962f585dd0aed381e7928e071c2e09ac7084f25a9b609dc1388f24a9b73cbc1368f56a85b1854a1654d988521e72a6bc5bd0c6d53560bc843d05593ece30285c11f65534e301862f20023f2aa68d36921c7438c10554cd8a964122201c40308bd4e8e20b8f471b2e22fc46488f710fa4e8c3b4845a91db23b49d154cb882e1b7c4389454a98f1c543e888c2a98b45fc43d54c388220ef47a8513b8dca44ea39dc6eb0e761e8aa60c44523dd52ce20894b2a97f1b0476650838512420c8f154bd8c2616dc31954bb883607faa5bc07b206152d62218d96a787098c130865322cd4e1e12282470026194c876532b82de4e1a950c03725414a2620a93c2840f10f41034cdf8082337a922c41b2511045e08b92448e0b1c1499548f1808223c28cbc275232d497e30e925ea47710fc91d4e4780da391a29ac0790a6932562fd8c94a95f10fc61c512f882a44baa56c43908862f4a75bc6151d6e18ca8d1c5bd234552862de8b0ea92f107c100548f90224d829ead3d51f3151d6a3a8200a787107c9e15487a09e2e928adc22522b552068dc8c0ea25f44bc100415582ca0552a3ed20f11793fce7f99224a8f71e3447f889f1e8d51a621b8dc4a8cf189429b512181e64482a31c5e70be214caa30c6250b5546262f191889037206c31a46bb8d7619ba55ecabd07922a42a2fc78d11ee517621c903aa8af185421c8415206d512e68380e4a88317ac2ee857aa87b085418151dfa3be2432a16cd730c6950ae30a9214a83347cc9398264a823185421c8413206d4ffe30a8439206d4f9631b93e18a1a117a9e8c5e70be214b29e5c7771a514f0e2118c1e970349fc5c043178aba0c5a963c1f5258d4f06241866b0cc21d6c2d453738c2a18d29b6c4830cd619843ad85b2a6c31054100535d882e50b29acc41328594d46342868906ad4cde800878aa1df107c8774d978c2a365a999c60f0a254c9e2228d88a6171054667530582ea0ab297ec0c313d505562ae8154a5eb2a9c8dc8ab08413185c3ea8208a5a346e45c1517b81b200ba18bc31722f5466e346919a82ab0c5c0aa526182de07aa78fcc4306f22b62074c0e91d39159e73c8ea31db23c7c7644015802a004c09045618ace1582920c42b26093d5640891b89997332c6954f238eee38c278dce5f1d92049c7154e15824e04a46f1481b9036082a156c617055a082a702c4371f590d1e1a392f49c07303c9378aee9c03381470a8e0304de09ec7004e159c0a09f41398e009c07380c13a8f1a9c0b381470a826b04ee380270acf5504da3852702cf2d1e4609c4702522982d6059484c52278336171c2d5521f8bf617e45dd521b8bf64e8a8fac34d0af947867f493270819477e44f8634a3bb105ca0c93a2a3a7185c21b83e6a37b4b0410651a38b6e2cd28d0c617086e49828c4c5eb0a6d2aee1e283af157545fe44f8636a23f043c93b508f821e49e27efc4e901b615247ae4fc1a3723f7ca2a4f5188723f048f74a359ea248a242ac44f1b69208606686e126b91c7e2208dc487db3a748d48ecc86475204485424da11e369c19183ed17be2e8462c844504991b5e9de882110ae1c0c12892fd10a9093618082ff181630d43818251051209321f6d08f1b4e0c8c18082ff298628d41f68b97187e300430e83a7045a462436b8c5487db106c8478da706460c0417f94c3146a1c0c38f861d07da10a4a42917f223d0fb6a6183ed223f30541d391de946b2f2c5ec8be306225074a15471f971251745d543ed8e06106c38f828907da31fa3d6cbd90f5a2f8a191d08f06462f7c6d38ba10c3a111418082ff181630d438f8c6b085222cc88f91a5146a2d4288fc70328e928d63c0841f223e3194683940d18d11c7e381841f24810c8e8478da70e3e28d48d28429084e0bfc1e08b7917962fd45ec84450c3a0c8c7e7c90723c528d651a871e91671784459800a8e3f525c38f4f51a982212a38fd08f05fe0c047e78429290a46845938b37168a08b438186c11ea21c7c7a651a19f9e10a48478301290a0bfc6d391a123460b7460087030d823c4c783860d031249428d1c78108360bfc1808bcb17b21c0ca0692491a722fc44838d071022447c5f651a1885252145bc8b89172e45fe11687030d823d447b78f4c9f9f423c17f83011f9e2c9c59b8b4522fe2dc27e7d08f1b4e0c0417f91a10c3a106c0af8fcf18562fd41168eb1235a39fa7e7cfcf101e20647d2890123c63f5460051a196f22e245cb8bc122ff08b414491d2a15f1b8406682a88daf10a4a42874b0d823d4c8f88f4d0e521b5c87f4855888a05e442a508f800e2b0c575908f05f62b4411690af290e2c2a857caeb15861e24568508f800e2b7c3818ac30d823c1c7898f6fa0ba1aa47b74f7ba3c63fbc91e481f887e207a6d3c6290896369a769c601231521568fa93bc8f5b1c0c30e8311087e50741448907103a21543d6820b06de0b5a706cfef0f19340e188941c99cb0e3480b4a35a6e62f7c1e18b26871f0e3c99948dd8d221d023eec0390fb91c86178839283634874390866e803f007c0d84839a7c2322a1c7d48f266d05461c78150864f0c9ca6647f983ba084a012c04b014d007e012801f02411f4e0958e3a8f8f09ac7514721994200a409046d78d061e720a8c15107d3) (ReplayFast.packedGroup 6 0x1aac3b78da0994300fc6b786890c961e143c18781044619bc65089d70dba15144e44ca184461e0c3c286890cde006c794802d0052328401f8d8704e2356ca9790f91d02456c6718ccd05fa140c092893e97c3533c290cbe10a420e1a5f7c0732209148637485211a612f861c3870b0c951ba601f8d1e8c9700fca8a88310c9651dc6e1464ba8ee1ba432546f99ba61d942d18f0a8dd351dca9c464b9b721dc4a998dd2870f00fc6c988311b520e1c01f8d93106236a423f87850be2102c2f385df04461a4439188dd2a1d0e1e6d787650ee236c42d18da4807f341437c91930df2346c1c3952d007e1b546e186791b223584374951b17c2335201fc6f91b220e1ca9686d5007e126c2f885e70e22358c13a8273196235ec325852e97c3220c67e49c5aa5a1b52466c6a90e121d46177852e8df3126c1c393d08dd3126c2f890908dab1e143c093408c97012c46681e709b100fe01f8d1a891b01a489241b98d524f4201fc3872a5a11dc3c287830f02088c01f8043037219e43258689091a13ec5f789c9138a122c33788810d2a1aa4355870d0daa376c3a288ca891b192c0dc8679007e010c0ab83870dd24de424688dd111635c43ef86f909ae329a37cc06319d91ba60ab950a8c9700fc0ab85df0bda4a740dc8679007e010c1c3952d08ee1e143c187810446192c6d484fb17de27244e2848b0daa19bc440870d0d2a20cc6e388cb20d61ac46b08dcd0ea24362325c1b90e221a640dc8679070e54b423b87850f061e041118e8119a21c2c2818cfd1b5a2fbc4e489c511021b5433788cb0d621d146d841b9870e54b43c2878103724d046d541b9807e055c9bc803f02ae0e1ca9685df0bda15fc34888dd0372170c46e869109361e142f887830bce0ffc202864b0e861d244e5874b17c20e64835852c8c971a443c287810c960aec37c464b9b8645c478541b98f0a1e0438786f11baa35ec6e887b10eda192c8bc8f0a807f0e1ca96849b0be2179c2ef85ed19820d4c2bb8d05037200fc27e89c90912170c2e4888117d62fb441987491992336426e85410dd22afa66cc7850f061e0411186890cde1aac3788f0a99931c446948dcd2a3e1d74a768d608373341466083530bda177c2bb83872a5a126c67c8cc909ba173438881b919a93326664914506961a348d682b919ad33261a98cd919f2351c1628cf51991351e6bd87731b8533666e982c519b133e602a8d290d123a0467c4d298d121e143c18781044613ec4e485c30b9219bc5f586ab0e921ec46f04d05870e348a0dcc2b9027e06e267ec03f2a2533e696f8cd699eb1dcc66a4cc1870e33d4660952d0bbe17b42bf93790d2233f46828cf8998313ec27e8cfb058a330267ec5c317d645c43a48cfc9a0b1e143c087110de233ea473c77111cd0e1e1c385b52a660e1c2da8d018bbe17b42bb48e78eee36021c3c38711ce34a468087731ae9340669488e7070e54c43b98d8499ff018c01a8ced8392024a473d53b0b4f54c469d438791ce23741c395311bb90e1e6808d3711ce54d43c195311a8e357434c8d8b0eb21d6c2c185a7070e33fc6ac8ced1a0a45d403690ce9b17239ca9886b91ad6239ca9a95311a8e357467fc8e711ba54c40379125111e401c67f4d5d9b1a33e48ba888120aa357435c90731ac135763c187590eb6160c1c388e51ac1351ea9a8783228a0d2c0f291ad0ce2194c34683db0eb20e1c2c184d31a8e36346578dc31ac200e4472888f200e0ae4245850319a9351e65f8d6b04ea5472473cd0109361e0c2f385ed1b16370446e8dbf11ce33dc8a286530eb241f43ad48e789361e0c2f685e711ce351c6ae550b8bbe17b42bf4d29aa6a34a26c8c78505d242fa680cd012a7a542ca9b4cff9bba36448ba8cfea28b01548a2553d8eca54eea998dbe9a0354d46808db6aa1723743a1950b2a1954dea9a9536aa7354c46ea5537aa62373c3b28ddcaa6b13442f685df0aee54ce1a993789b47368ca98c6472a5554be2f885df28ee53a428c552d8be2177c28a82c50a2554ae3c087b09a031e046808dceaa53087438d836f0ca2549e41e825aa99f34a4418c2230d12533a35bc7830d6e20c2a92c05f038a4592a91cd810ee235d2721c0391c851aee3c2878308fe1aeaa90c7db0ce7401c339551f8f061ae43ac45a38f061adc2d187588ce719cc86e48dd8f061e0446e50fb8fb2415487d88e491bb0d3446e5123a21e448aa8ec7830eb21d6c2c183612187430c47254cf8f0a1e0c23f94ceaa37014415c9519826e4222a8bc1cf039233daa8ad4771b3500ce019812b0121542e3c08d012a15544e281848aa8ef1e143c082bb28ed54463a48c3c94971d24525550f9b621db46b8550d9b0a1db46f0550b8eda1dac6ba55098f0a1e0c111847d0d2619ba6c1c7770ed6360aa83c53b0dba3252a82c6e10dbe2c12a81c6890576091a8b6d16d0afd54062378304a9ff37dc13d82751d3535060248d40a74710e42fd93a2a9fb1c0c76354fb8a8203cca7a54f9886e185c81b54f788421b7c64a54f58c2e17ec1f354f38c2e325222bc3b108ad53c6311844b0425409e2749026a9df00e433c848ca9db0d8486c4101939e040453054eb86c220cc86c52cf806e4b3aa74c2b9262d539e2c188e4a9cb112491c48e58d4e2392759ce9d1d6609b46f754e3920e23dc96154e1a69a3e6292dc4390c32)) (q (ReplayFast.packedGroup 6 0x473c2de861714e225d491389a28c7f18fc0ab93691022206445f89010c6e3f2c2da87291c1d18fe23e84830c7e23fc44f929f0c6d18fe23e84830c823f2a2c7c6430d2a11f431f86451a3634647ed41d78b1e11fc23e86d50a9a136c26c85a7010e029435e880b11d626040eb89d28dab180c3c386590cd611f44a787f7008a3fe43a088ff0afa205c9e4458f85aa1e1c32c866b0b1e1b542a6894f0fee011439787410b9a00b400d847d1302057c0b98e868dab0b54321c47d1db118f6330866b0eb1163e23e86e91db10b5639188a5119a0b5429c86d489ef190c31e8fda85ab221446687830b8621d440e89070b6a14e421186030cce198432c847f0cd611f424185cd0b922a044c088e711ea23fc40b93691aaa0de48dc918b02ae13dc4a7932f14762f844368ca10afe1ca46518a6505aa115c22d946911da294c2188435135a163c18a8a1d03ea361c7e84ca395024f1417d8a1c994332841808a64994317842ef8ca291cf14e43018ff90fee239c6504ca385aa115c22d8a53086a0bcc50e4ca193022a04a0689ac91cf11fc240862911cd2f8623f84810c22186c47389ac919b22142da8603119a1e0c4e2c8bf1e8d239e087852e919b221430188e7117e2332473c8850a72180c23f847d102223dc6aa92c301721b4c28d88cd117a170c37b8fa514e2382c84348dd91ce419a391c8850a72180c23e8723114a1b5446688bd117e3e9440888f71aaa4b0c05c86d30a36170c46e8a7091cf03ac08791c91345237638688b6919b16d47a348a58b92221236aca770c161b52446c43908b5075e1e5888d02ae4da40e881d7103205d42dd890115023f2c94587290bb2383a446c47f08fa120c2be85790e5217643bc877f0e8616ec2d48a80910b14e4441c47d08fe1364418c6610cb21b0a3fbc94f008a28ea3c1c423102223dc9dd8d548ed706847f8473d8902120c85d949f1be5169e40888f70b4d1c6e38d85768e4713f427d86b68df311f424186050df21c6e9b285788df311f424194dc8def11f4241881111ee4da47e581570c831ca42bf463b8c8e34e4323863b0c8234ec7ed46e98c8e1a5236ac48108fa4a0c28a86d30d7702e435bd37d25851a5623e8ede8d23120423e84830c1615dc98e85150e521b4c05c873c8b4f3f2c97793688b470e048a0458980ba04a4048457b83ba4f7a2a1c4210dbe17ec3c645218cf233f2264c4c91d1e163477444c98b16162474943878ed63b520dcc883281100fe29081b9070e369401f95091d0a150c6b8834d1b5e1dc43b384c88a871dbc3bb84c99b621aac6d44387807e3a142a18353069a15ec25884c7099254249e58cf11af2328c6b78d830d72355c2c38275070d15ee2a183530a4233dc01f8e85069a35d4a8486950992131c2588cab1b6e3654a8b803504fa018c4464543807e14842a18693228a177c2f6857a8a87148401f84c70a86548c6bc4543807e131c29085a30a42150a2d1c77311ce36fa2a1cdc90eea36da290c5a703721e042e487b11b6512ce21187f7258506e601f8cd3037234b2205c62b0f610e1e3ec94eb21f506e629c803f2a120e1c41881b8870f14e42f385df0dee00fc29085430b46102ca8487810f620e1c35884b28a871e0426687b1197d12cea868dce881700fc290869308fa1e142f8840b0bce177c1118723096612dc65585a31b0632ba290c543010e14e401f95090b461c3434884e10d661482348c6a90d56376c6de876f1afd168e01f869300ae177c2f692cc8a8700fc3c084cb0b921ec43888dce8a431c443868dc6870f14e49e8403f870e14e4374803f257e020c5f040518b7a4e8a01fc0510dd220c401f83870a4236346b080390cf213ec030848b110a222c45287df0b4602441388d790f02150c3158dcf08de1eda2d1c6e9106200fc1c385392a5a04a40958ce72a363352290c0510e220e1a028c6e9106211fc01f83870a7254b43c28783044614844e28d8f1b8600e427e8cd700a2168c6e886b30cde1a446e986b71ac609d4030951b057233a4122812901221f6c80391750ee633ec1a58d7a8d6f271437485a31ba2192e0418e668b4727141c386e90b46358c95f86fd0a721c6a2d1c9c5070e14846c784fd19ae1ba44188dc3007e00e429c952d04ea434ca8d8ce88a430e1c29c952d0a421b546c745218dd220c41c385392a5a168c01f8039010e1ba441883870a72138c82688811066271429086e9007e192c6b1869b00c209641b0874b0d6e3c2a325c6e904461aec34886f88a431ba401f83870a7254b413e86d51af6237437c403f8a4200fc41883870a7254b43c285f10bce1b546cd870d119a3672290c03f1a3e0e1c29c952d0a42192c65086d5196127161c385391389328626083870a7254b4a998ca10ee21b546e94ca188fe1e142f8840b0bce177c1118db91b7e1a343b287231b81192e29083870a7254b42d1c6d51b851486290864b0b452f86733871b85ce518a325cd3104461e0c3c2847f0d6619bc34884c11a01168e290847f0f0a1e0c1118caf196a1acc337869119721d943b88cbd0b4632aa290c70d070f00fc1c385210c961c6c6cc84bd195d1c6e41884d51949192e29083870c9600fc5f08d871b3211d433c86891942451c46e8cf31b3e45d444086c30d2a1aa435586af1b3a36846ad86c50e3608744654ca1807e35bc6d18d951942) (q (ReplayFast.packedGroup 6 0x11cc0be85b50dfa22dc28c4947a98e18da45bc5410246120423e8ced0c6e22f47d2924919e226b227bc0050cc2199c384856102fa1bf423985b509ee22dc48e92490c3a243444f8ef90b96146245bc47308fe1204088852f0c4a188428c85b5116d13de23985b508fe120427b81110a5e18943108519116f251c4d388b71cc63cf24a3c445112317f475b44f7890211f448e9249121a208c27b93330dde33b227bc91d08fe120427b86250a5e03ac96444f7922e2474330802d004619ac3ac894703661d240bd8d091d32342c27b87b08ea318843a846a38e96292a2bfc4451d6d14aea9388968943199c32c86f526522782002c6670cc215fc31085190a56189438482c902fa16d437e847f0cd6334409185fd19ea39c47a38eeb117a01a47d287591e321a8c25088910fd649240024cf58cce19842bf862119a21c2417f87b899a315fc3108cd10a3115fe33086670e12158423f84810ea115862a58cf4890f120423e8483090e15842bf4cf58a3215342a28cd09043107c4104cf388fe120492f898c88e711fc2408629023e14ba0bec4730cc2196423f847d0a8a05f2678c6ef266533b63338659090211f4a5485150a3633a630786f288e7202c28c847319a32f8433386610e12085437e85fd0c2a3b1c31a83e1088a22fc48e92e5134532e621b93a497c314ec5f046318bfa18c2546d4691f56333a540c0bb130929de3338029081a0c0414c4a25944a270411689e494cb17f420a94f8944302ec5104147845a051a286c50d08b5294e4aa9271140128ee7aa88be945b033471d49e1945a46e44f04a07a48a281a50ed1c5117d27ee8bf88fe93a717f447146318c62400c92249b3879a11c24d6c0bb136526064dd898927b224824a7c5bd0b6e25ea3fbc45527151be623f8627033649ec9b646958f0218347ed459f83fe2044a2e459d902221d419c45199972199c3308659090219ac23e859d14ca105405d8a8d0b3e1fdc4a783bd08be21d440881ff03f60de42fb80b9018629dc28c86ef265d167e2ce8a6501762a3420a8cb90cce198432c802d0046006c33580290d2a21d42cf8811265e07fc668860128991a5622f83c713a5167e2ce8a65082a32e443a881103f646e405c869514ed16762ce846f0df116762cf8a1d0b3a28ec33386610cb21c2438189d30d860f043608f728b3f167c37cc59d0499167e2ce8a3b13a60f0432c801b0496198436186c108de0bec796822d13f516764e983210fee1be423e848302de260405d8a8d0f021834994873f0aee1b4c005859d1b4e26b22cec481090617d495e940d14a62a0418a83cd088e16742cf839a99cf198432c802300360bfc13283010d8609247004cb9997226040ab815f14761be666a86f899c710946554cd9885a0d6266ac47d09061cfc2bfc60d0afd334e3dc800681e30c441d580f09973173465c4cd1890211f437780db1ff50fe621283d3249e0fe418094489993105c9004cb98cc2196423f847d19723322666c627244d33264a781570cb219ac23e8045198315f465a8740997b02940f94cb9814a1b0c26f4cb588fa120c658c60d0af132be7c085031c9d32ae18a83cd06b1329e18a83cd194b111c1cb4ca3a3723286801863697c3150449f4a7188863ada489cdff04da3b0a476c123018652a471348e7a8023aca46ec53d0c6923369df8598910b398c317481b8c0e151c824480b8a96421239ec6e11c651c8e36e86df13d91c6e22591688df302ec546436388fa120c1b146f788fe120c71e46e9818a27b236ac617087a206a239c6590cc211fc23e84728d7b11447da46418c424aca31ec59f0c7918fe7f991b88b4f184431a458f843e08844234505888253ea16ac6030a0a4b0a0ebc63b1a42348c27b8ef4817702ec2e486f8817702ec0eb87f705aa163c2e6870713010b5605d81d70c7e1b520ebc0bb05aa00b4011801b00521af42ef85e10c16513431f81d70b4e241c05d86030cce198432c866b236e294c3748a1d0c8223fc40b91b905fa4cba374d3c51502153439e463f83ae006c0168029004602ec305944d0b4e241c2f085df05aa17342e191b713022a0452993c50c7e287235ec0bb05aa1bdc2c789070b862a043a493c5242a287417f8a648d2b120423e860b0aa61452348c4250c8b0c541e690748c7f180c33386610cb219ac32088ff102e46e48c5863e8c83199c33086590cd648947fc863fa65e0bcc51d458f88fa120c38d42d585aa02ec2e185c90c322a0216ac0bb0df21b5416a8a810a9a2f8216ac61105aa18744d642d5a51611fc0d693c081770b542c780bb0c7e18dc2da85450d2118fe2c780bb08fa22fc40888f71aaa4b0c05c86d325e1163e0eb858f117e169e40888f71aaa140c961458f85aa180c9b944738a9a05f636184d881770b54301864103ae11f445e88bf11823ea440888f7101a4da46aa92c3008614842d386f7110216d42e685c312ea29c405d893f08fe153446e40bba6d205646aa891308e602ec3de8e5502fa4fec4e441d785aa11f476c81d70a9a18fa0ebc2d50b1e075c3018d55102a204444e88bf0c6a175428385450c8318d430886408c87151449f463f85aa163c0eb863f0a8a24fc21186032a0e48f436e85d50a0918fe062854505aa163c0eb863f0bb2180c23e8641117e169c26985cd12ea27240468df08c8311fc24186370c6a) (ReplayFast.packedGroup 6 0x18ec28c800508fe14e48998be083bf17f44974023804600a631d85fd0a31008e014863b0a32077c011894f0b7a43044ac40238c761464014802302fa52d417d8926805318ec28c802303be001423f848103ea18a429b811f0d2a2a042fe8a210b7a52d2011c6610cce190c3358659005206c43a181df000a11fc0168023090211cc45b85370c4a1a8c0d98487888e244a239c95927b2258a014c1df00521d2c37b402983be18ec28c864300521d0c22581f508fe120c45b895d0d4611cc31385a90f02121a4aec3cd205d22de31d85190a82535c45e88bf1f4a204450387638c2a478a37bc7430e9222da374c61521d5190e17d817c83bf05f417d86e90cc2008c13286430cb21b0c3a1898103be1a8c3a185c70ded077e22383d1073a40bc9b181df03b21d8a321c7432292190c35149338a8224be22194fc8dd31ba40be82fb005300b4011801b0052456a374c6e9125e198433591490eb124be0be82fb0dd21984333866b0cb206c4002847f0902519c3ac49278c7614644c885410bfa536a374c17d0cc2196417d86c30dd226ec48bc6c11e091ba6330865902fa0bec00286670cd61ba40d888dd9d823c441698e6e8dd318ec28c86610cb21b0c2a091490c863c1436086e88b4f185446e44f78b7a49fa250c885241911ce2fe8a810b7a49fc05d8a56863f483452b417d8c76146427b8539063e05f425084730bfa24cc45f8811248a169c4978927083e07fc476c15719a9169e31d851909ee14e418f817d094217f449988bf102222f47d492330b4e189431489f311da2632320c15703fd169e31d85190bfa13dc29c8933117e204491988bd0c82001423f848119e6047c29b44a1800a11fc240895d122e17f491988e3102203ac45f85a70a6d11ce31d851902fa13dc29c847282fb18ec28c84f70a720c7c0be85fd126622fc408897512ba49142a484a092eb18ec28c85fd09ee14e418f8933117e20442a9817d0bfa107c0ff8157196a16d48dc84a10ea225d2499c4f70a7218ec9b9851882fb17f433386590de602ec500898502fa248640888bf29ad05f68dc949714f602e40be4913879a44c2476c4451b892346044826d04f63d8a3fcc9131d611e4e2d0840c8ec71964335847d19810c7e18f801b0cb2092427b9149089614e431d85190cc219ac3148fc50ec6008c016801b005208548ad86a30dd23abc760826b04da3b543fc8dfc8dd3272c4e0947d239d190e1e88199073913d671a8eab05463c22239c6150c850e1e0618e3a863f0c7c27b8539194218ec28c86610cb21b0ca5487931346112421489ad08e20e1c4db89210c2a030c9378f231c550e1e28c89330a721e4c33086590d86006c12490b109a611cc00d8659049234540748ecd1d9633941c344738a3217f485884d30a72268ca54848108fa23443c88ffb0dd213d430a926b08e51ba6a5486e90d8238c227ac8ed018613d2499c6610cb21b0c00d82490a72008c33590ed0eb6262485880e909a60ed47ad89e5126609ac4764989931227042fe89c58e96536a4d6c3d107a611bc330866b0eb6006c32c82491d623c643a58a24934726b430b86429063110c84147938f2617f4320891d088224aa3c9c5fd0c8253f4495476d9ff216dc8ec46438bfa02ec9358a528c83185431a88bd117e3e94408927123c62772239c9272372190a18fc4f70a7218ec28c848108fa050c17f8141063e11bc2398ce7136e26ec30a91db0da61b847fd89c888e70c7c2378023005a006c01482ff22b613dc0a18659049214e431d85190cce1bcc3b68e070aa611ca18fc023005a006c01482ff22b613dc0a18659049214e4650863b0a321984361831f136e26ec3b6861523b610a436986e10f42272218fc02d0cd638046af83d107a60c7c320476d936e275c4dd86df0c7b18548ed44f788fe11f427b863d014a15862e684da89ef18ec28c856109ee17f44ae800508fe12046f991330a6227cc4c680eb0b724c9a2b0c4f70ac233b405c800508fe11f43c9876d09b51e4e31d85190b6a17f4a4b881113891586240847d0a2a158428d476d826a14c231ecced09ed140e2de863289ef196400d89a309ee092475144f78cce196437a89a314ee11fc23e883109ba268c002801b005213dc3b68f7f1f0a18f44f687030a06277472585310222038a31ec01b00520a8c31e8e4a8edb13dc23f847d1062137433386590dea268c002801b00521db42378f6b04f226dc151863d1c991db638584f68c7b04fc07144f788fa199c32c86f5134620c47c1847f1a5613dc26c8ca1195e3e1c3c98fdb08de3db43b6863d1e1532be3b9846f1ed929de00d847d00523e240738caf14ee393a668c61524dd13de27b863b0f6113de33386590dea268c27b86670cb21bd4a6446e98dd2249a4d1c47f000a14c407584810a5a18a466885b50c7614642fe93270a76268a668c63b0a322f84002847f0a6211f409d84da9943001423f93d10a8a1e0431d86670cb21bcc23987b11ba929de15189ec8c83118c23482ff14ed18ee405863b000a1902525c51913c3172c405497b88720f24897496d821a376245bc47f090625b44bd8627035a16ca3a8cca124891af608686bc8e47383492445618cce196467486f489ef3e24239c72314021b8453d417d890211f4a6f40058cc2199c384856108fe12043a884f7000a198433387090ac2)))) (q (q (ReplayFast.packedGroup 6 0x640108223004e1d044da89bd01be389c714826d1bc633d405349bd9a0a26d23a0c231044e08a46848cfd198a330c4de89c3088e103421484250e8126f61188cf719fa38ac6618cc51a12048c331865b0cda08a422a8303089a03fc4de842d23562752685c87526b926f61de89bc9a1333dc11881231a0b006401380df1a0308941118e271c5209ac7154cf78462048c67e8cc5198633dc1864741937a275432d866d0e821cbc71b4cfd8246006401380de99f710d47e64cf9824a37fa679c97314da40a452c4ced9c0a117a118c23119d1326e331866d0eb115a668682a31a5508c62b480c3024600640108cf319da33d4053895b011a326c64c8cf7046227a267bc44708d23fa267ac12307a20c32679c123044a00640108229044633cc7598d69014d33ce227927b0cc60894336822919e606643ac83a099e707d409180190042029c4ad808d19363fa4234943c8ad3030c06289eb04460894a0080b919e6088c1129401017209ac13c85691d7933ce74d82731d4e15a626184cf09aa146c0c4856899e3113417c4ced8172048c11280210446009c0748eb30986133c76284d51e363b2409084fd05de15a497e4ce9818626d21bac31106e9339e39f8f3099ab1d2c57a4ccdaa0a2b3436e8ad299831bbc3d846a98cde1acc35484d8803b007400980e0996f18942528cb68f27112c311942129e23e540fa8781085245cc3d7847121e21e4a65ad2c1041532be302848f201a17242f5857886b30c541e7835899431804062912e98cf10d47e04be1886e4d248904bdd8a9244fa591c10f22a92c863db8f0c95134edc29881750dfa50ca242c4850a9a4e42540c5b902f611141564a7b84f63c1a53bd267026129a62dc863294bf18842a3864e94af16e479e4a539f8647ba525c5fd1e8d291630b912090e3030ca1a92708acb105c438845c8ab7183c39d878103ea18a4813855b09d214cc8538a450d6615943d14a4589d214cc85386b3263928fe25294608d2b10e434a4a338da64ca22cfc4150b3d28a67d48638944b156485d485b8872104442d4a218746117a503c81111ee4da47ec878a940310e46cb42c3856a0b0c20647258d561c9433749ed8f02177c4f649f38146027401749ed8de21bcc160904a93cb0afc7f449dd9f3a42ea4ebc03900c24a5a002c0af009e00124e5ce832336146a4e4c35b1d0652424e0c15f07764c4c0fd46a3837e1a8a4ddc6810d46418c68746b38d921acc33749b79de639bc0948dfc935b105c99149a791ea23fc7d48817292a08324d1c61d1311267640788f513212636301912f131a12ca4c8cd552586263605c86d31aa126262228fa91f4a4b243d580eb0dfa407a4c2c193033a05f24c0c6b505d2168c131413982724222002c0051f6d25d6002924084ff001413f4971800a48a24b3c00523c1258e002946e92b300148ab4955800a4e5208ec0050239253e00290988227001408940ff800a03fa1f9c00507e524fe00292a6835700140d5493b800a4052495c0052501249e00292068a6b001429a491d800a41da489c005207d19be002866e805f001401748ed85825462452c061232e1582441c7b1000d202e0949060900f015474f47dda5ba463237cc5fb0c2a365c31983e1266d1af62fd947a8d4700dc02f80928c8700fc35186431a851a8e01f827904e634fa321c27904de355a31dc63b0dbe1b74603463b98ce1b84606459da25a418c019456180c24b3a29bc603225d14669a6820089070eec546447f8a8240da1b1c0ab22190ce611682a882fb0014069917a817735040b9402d805a2c8c1de8b20805b0f0c1e48bdc8053005c4034023879e3ce200dc5b71b2d0016014802d0c76146430a80050a7218d445e8fa52856232443e801b0ede117a00dc63b0036008c0be401b8b9a006a002c02d087218ec28c80bb0036220c2da85c71b2e00148d08749134d0016002847f28290c7e208920a8177006c525802d017610542fe836300361a8c45e88c91f4a21f429b831f0cb250ac19c844f03320e8c3a19131147d0d8e2da81f5005a105405d85b709061e043068363196a3f6c39f81570c4e28cc2ce8f988907006c23f8483199a2a2229bc1f50f021834a58447d882a115a016c02d0036029423f847d0a9a1582240c10d24f1075e18a8a4c805b18ec28c80231276006c2fe86150a8218d445e8fa5005a267437c8a5f209e4fa4522402d804618542fe85410c6a22f47d28fa9000a11fc2408445259203ac29b862523de297a00dc01b0a32202c0eb801b114a146200dc02300361f7445f8811005a1af44b886591f3223b432146bd8c56008c92286bd271628a2016c023003602ec54086bd14d1006e2da801b0b7a2a0200dc02d003632d41b1873f02e522de3dc8d3c8fbb17f4351c00508fe120435146f78b7a1af61e486598bfa1962351c6330c6e184429c852c8d2b10441dd845a8cd7105c85546678c4e1af232cd3e11e8d190e321802307920f0c5144643804625c41de896688e709dc3ee417d8f723bf2011c17d060218ec28c80230cb224fc2fc864308e605f430a8635117a3e948f182fb125519869928de48cb3008c32181f5017625543c0860f2961190e011891d02fa18ec28c848108fa19642fe80bb12aa1bbc99985390c851966011891d0c761464011893f0bf22f840be864385f624ac22094fc88e7) (q (ReplayFast.packedGroup 6 0x22fc4088229044608040fe841b02ae4a9451340e18b820e6445980e1141a26642fe83ef8c2e29142a087d481c322cc2e089c5086a1704459878101c2048c4e28a2b0bfa089c111938f07de3e7c4cf80b9131610bc6b74a2b8246487411382290c2e03cc5f08cdb1ce2103c6b6840c938b344c4c749658a8226a2459c8b303ea17041cc8781138a10c421c8fe914b210bc4b249c58a8217f44d48d81141926a62fe94569167048c1cc88b31a7a0c22459c0e107321ee22e0c39901c21e0453084150b82286421a938f08ba29cc4398fa91f4a26a40fa93c5116526a650c8123243a26a407992ed19b622ce6838a7c8b8303841cc8a610f021054112822708724e3c22e8a7310e608547d489a9053e0ff42268d07149e471c53e439987321e0417d81230032009c06f842908923fa4331865b044a088c6868cc319d21b0c970439994be03841cc8a1927b226a21ccca5f01c2048c3348663073210c422387090b8222cc52085391a7d22ce52f8399088e1704091921d01e6119c73845c1931e282c2fe854113890e6652f8123243a10a43c086690cc608941148fe911661c242a08d2f13ba263c2fe94db0e861704237839893bb344466d82d31a5d22ce3c084291fd2048c52f921d003200844598cb32606261a4e0c41529c125ce208847e8a4f17ac29385a892cb27a493886151037204445f91368e83106c1bc464f894a27722e0c74b0e06282a070cd851b06193c3d780e10032089c01582230b8205cc3a0842f058e1bbc40d8a588e8300ac00c817304620f644b28e2b1cee030c3a0481b882a1ebc113822319e625cc51589c11aea10bc16387911f6517063d78609103633cc2e094cc903710b411482231aa2206c80587910ada0d726c2c0e1018a14fc2a58e2c9b0718242e594cc8c9f1884304854b0c9d33c6112822719e1297e0fa878114bd03860918019004e037c07086ef1fce13a440d85470ad64cca6c0c54129f935be37782c69adb119c3dc4d3f8bfa53f2689c54114c9326e3778a58948300840138121044a263c48c89a90a82399475c82d31de127c60798fe087df105422e887310ea3ea440882010b9e17f44d48a192242252a080c6690cc641c41f7822704460bf408082c7027e05044f84a379386261c4e788df138d28be0f083dc93e3198c32d86c313e2288e7848ef10e223c024f8c6630cb61b0c11282231a1e153e38189b8892f08941118ebf1d5609bc78041018202119c24b85390a9e050c4f889c3130e29944e744978582125c334866320e2119c0a2914d0a6213041af87b89443105430081fe91bf14ec5324101889e0b04369849705fa19a4331907108ce10c45108a230a72153c0a18a2f0e0635b438a861511be040443e9056945f27c44dc4a23a2aa008401581450a62129405281b69443089450689c314821c0c1288ebe892f0bf4233843107de04ec09b822704460b1c075810f092d27c63318225044627c224bc6d3092e28344e189990e061b04191c323249127c64638d0e892f1054331865b044a088c361845d1a1e21cc24b8986934f108c2fd94e10666477210cc219144d264e1128227045234447618d132305256e2378ec29223108c22e88751022355405c88f70bf615943698613206e4eec23f8fed1279086630f8a370432288c479c47d0ed3483c43942198c3e28dc51e8993044a08a410c844f0ed2256c0cc83a10e86326c4f888731f4a50aa3b4c61f146e014451e42198c3e28dc51e89930bfa1da430f8a37147a264c69f8617086e17f44888415043235bc89794e1215633b40a485bd00ca23ca3b4c7690eea28024c9c5fd1222105410c8119243623d447f89011f52227c43e94bd08ae28bc51189f1132610dc30b8d5f041a18e40328149134d27c61128229089e06b451083968c3f27c422a861e9aeb030c06289ea9a63089c1148d2f1a6210326b8c435299529b667e887494a721cc43a886910220a74a4b49f194da10e433686630eb2089411489f107460ef41ce839902ea06cc1f7844f14a6264c51791ef1f4e529a529c22904464d6a4f8c43913e2294c54249f18872105422a82290446180c6b88d610b3e44bc394872f02ae02e4517835b06ba0f3c21589f121de32bc6794d718872294a536c4150452088c21c8d7108be21cc43a8fa5102223dc8f78a85096635849b48d551fc61b4c3948157017228bc1ae8d51085629b406689f09ae30ec452a8a470e92496a30fc7b30c3d35be30b8cb49a374004a5e49e39a36278a6b4c61720813586a05845a9abf185c2de8d5d8bf618ca6adc6150f553566144870306d5351e06181fa9a8717ec8ee49698bfa49fa4b2c965144629041dd89689a831084a834d3f8e5e264a324c5c90c9129e653c89ff1a531b744f545558aaa1bea691c7ab0e1a18d268fc6630cb61b0a53cc6df0dc229e268dc6df14a9297e22584291fd1181e3038a5e83670894010802b045206cca2281b69a1f53fc6fb8ebd04da3a9a67bc22504463ac4761826f04da3c1c26a8dfe865b3ac476b832d19ed342640888f726be4cc474e4d058dbe262a67ec81111ee2642652c2250452329267bc32f02311926310854b0c9133d6423903a998b106c8da496f8e063b424b2c96507520e944b7496592ca0ebc51349bd8f7240224c1c5fb2979256e4b2872f13051d064ef815f12b508c61188123044a) (ReplayFast.packedGroup 6 0xd40db8eaf1e52145c2658efb19ce231482f88e4905b20b42658efa905b34d44168eaf096a3ba450a8ec100ae39f42678dfd006a072c7948517221e23160308d352412023c76a81231e8620aa416ce7d105a43e4760482d905a229625a8ee8905b133c6fe804100a63bcc416826d21ad20b60e584d11df506de2678dfd04da00dc03c807d1d263ba495d8efb0ada15ac73e8f15037e0524416405380a63c142678dfd04da00dc25a84cb1dd23bec95d8e93114a39f40db85832186467c1b081bd2032189c8ac41b780a63c142678dfd04da00dc25a8ee909963bec95d8e93114a39f40a680611a6a34dc6c087d90066024c71c81bd1966231484a81b7089e3fa26c0c0531e0a12d46b7cf491dd122960298f05099e37f41368efb00c2448a029c8a51c7202bc09b80530e223c2a452c0eb1ade37f4095870f114935be09d870f1e220bbc2668efb0eee3b548c88f189adb15ac3b9c7731e29354e2948e6e9aa345f476e4d4f8eee3bea6a5c13b1a7f1ddc3b88f191daa3c5423787c3061a3abc14d8ea099e71ddc76a4cf18b3a11cc71c8ce9800a39f2673c07900fa1322659c1cb038e39f40028e928bcb17942f190432732522a3cdc6850d061e6a64dc3d10eb916c601c85b086cf05241b381c103192fbe210945e94fb49148018a5694e710e430a8fbe92c7258c10b4a61882a174a1ffc3bd07fd297e20b9348949f1bf436d45278bca149a161c03f0585291e2e28ce6890710442414a41807e3a2a515c615242d201e01f8806944f09f4a9246b589f21ad2511c03f27d5285601f9152873310bc1cc46498c0a1922392c2290e4928360248bee92bb111c4ae473b8c1e1cea1f9c3fb07e5282e01f8f2a940b00fc6a549d7807e353a36bc03f1aa510ee21d86d686fb10ec1be49cd889e273235ac6b52831241600c94aa867b00fc19e482b807e3d123acc42126ed102601f903c868f00fc1a343f388120fca39ac5491a0e0d240fc81f7095e05f4017849920a51b6e2748549251919ee2ac85c3147d14362a084f5a39e125e45e84079f4a53021ffc50d0c650ff618d8193212d0f8e226893086531e049d542db82ea0c44a5240e7844e34ec69c8229081a088c2128a0508d20cb2015c6630cda039c3ac8f1900561d2450a402b8cda198c3ac8f19044a3b0c010802b08a211340dd8e9506de1d2452340e787fe0ff468380e70dfa19a4331865b0de21b0c20342a18c2a541a073c0e71e26119c07087b2853b19a4331907a81cf19a4331907081c319a4331907101c2347c24b40e1922a3c4c08080e71bf604fc71a81431de20b6c09d8e6d0156088c755803d0cf61b6c070878708620a7427a87911e1e0f8c1508869149e1c74194873487c700f41f144f5844613d44da42db8cd2196c41540e79e26088c75589150202282c0708019004e039c50689151416088c7558f13020209b414e86db08620b6a415c4f30a021bd478442db85b6105443443e39056414216dc2231d5600dc505826d1e2619ec36d8853122a040421883eb07c6117443c87d113ae39b416d82eb026e276c71a82a3149e1c4c41388331209275e1118eab1e2624540708019004e28ac073ce3501ce050401b826d0cf613cc51389d71db6288c25a90e51dcd28ae78982231d5628ac33dc67b0cfe2904784429d853a26d2515c2231d5600dc1368f131456293e11d823d1e120ca4520c7911e1d28ae417839f224d283648c8a0d1386198c4638496944f13cc09f85111bf63b6c13689d6941b24547898101123227a41118eab141613d409f8dfb04da270a36dc9151e2604041118eab14162464070843110e62354513845d13d2283436986db0dc213d452c813f1bf609b44eb848f1db528361118a0d1d55289e48c8415083e27a2506c71304de270a505c6690cc608948388ebe938b1a044eb49199232119c33189190cb6271436184290f0208941138229044610342378d251a4d271621489150f0219a433182270452271420682ff0e1226e43818d2e938b119c48cc4290f02089c11489191a72103248cc225044624647618eb104d6118c76b499f8cd2198c384865b044a19b4111875b0d86267c3a58f531ed209bc7c7499f94161c0c7c64919922a153e17f86690cc61c242a745c1937226fc38185c08a9f153c789491581c2245449b84150872267c22e88731f523e944e28a0d12324b24873924b01d624a4678874b126128360708451089e24a46568930933f038448a89370872105422e88731f4a27144cf89290e0634c42178308933f0894113829f133d271633486630dfa1c24924899f842a246248ac0e10f0219a43318019004e10a452f8919122a252c2fe8445133e3fa42f989c50dfa1c2476382fb0a7214ec06f904312792716111878108523fa468680e10032009c698870312520bec06f892519860a8c005891e933f19a4331866d0892111c83d892912621d6c78149158f5e038421487810cc6089c3368229133e245492989310eb61d2c6ef840d089222cc494499f81c21ebc52f891908521e041138229257a34e49238930933334e47f448b3859219a4331870327c517063ad8f9283fb3f0c92540e181c208540fe4399844e088c6b741fd83fa25942e041fd8b820e6411382231332185c2a0926d13d210bc0fe80b9018a326c16341fd8732170430b854124da27a421785fd0c6a))) (q (ReplayFast.packedGroup 6 0x24c0488efb1cfa06f40918055029a06dc4a7801e836f021c26889b6810b010c462405380a61f6c80380848253148c05dd0731dd102160208d5080fb3b0478888dd2231016e0208edd228613cc0218ec100c200e42ce94091c723c2c027809511da3c448698e6e80a7010c760806100823b742398e7d04e200e49048efb097e3ba40218ec11d5244f42b78f148087010476e80531cfa016c6fe80431d5e43e4737805d00fa11cc76a407d80863abc042805b1bfa014c73e903500fa11ac74988871e2a05243ff8d328087010c02d8dfd21f253a473781251c71010e042805b1bfa010476e80531cfa010c87c8e6f00ba023c3ed900700f9021602d8dfd00a639f40e481bf1daa40d4749405ba1f2016c737406d89ae3bea02dc0411dba34d45058eaf0d02014c73e84c31dd223e4440905521e645ac78840538d5e08940208d351a6e016c2c1806d00a637f426b807527a601242618efb20621134264814d03b228348c3838b005e14d47da82950bc6176420690450175014e0368ef300823b7469a808700720214749805f00a63abc8a3880706a63b5403d8f15038a26dc33e808f0fb6401c24580a989f613f478582c51c71014e0428e9300da3bcc04386af1a6a34dc0548ed521f2014c131838106f63c64a809111232102a60208edd038a09dc4dd408580da3bcc35782251a6a053481a807f26a63b5440382c905ca3abc0428ee9097e3bec0e7832f00823b7401c805d025216740498e390fb2013c3f39115005d021669a807f100e3abc81a8ed50d5e4d4c17280411dba01b47798039010e08940318cf1136e024478e87da80db016c35780411dba13546fe84d109763bec77484c900c640d49a98ed505ca446c7b08f1480b701b402d808509aa37f2042d0351d2601f444388af09a23bec0e385bf0c563c6423787b880fb010476e846b21be3c5202dc0411dba01b48a38eaf1de6021481892bf00b601f477440859de6014e1748f110e1a014a036c06d1bfa3b5469a80851dd212fc04192bf1df6201c1728eaf21f2010476e86811bfa073c737805d211502160208edd00da37f401c8ed50d5e126c0318085296e40c49a982631cde3a4c93981c5036e13440f885af16862c64079854d153d021687c8ed500da37f417280a901090b9669a8d3704ee3abc02a8f290a2e0b941a18fd0815301b46fe80631daa010476e84d11df6127c4478897200e1f7c86f92a11e2a0d4c75740859bfa018c0208edd007226dc884809080db089403a804920620b24036814d141a130c0178123020a3ba40548e6f00d2440c24f406d9a6a282c7578e9309aa130c7798ee900da0212197d0f91cdd02160208edd00fb127c44790072812014e87b8f0a808301f47828085008201f4782856d00a63abc8a38efb1daa15d4124c7751e29014e01b804100fa3c142b68efb096a3ba42638ef304923b0413692bb0d4e3a4c4058e6f00f2014a124c04100fa3c142b68efb096a3ba42ba8f1504923b5401b90351d26071c87c882d06c9092633f803725420cbc13b882880fb01042ba8f1500fa1dc477d407d8ada010602082491daa01f46b68f0487071c3c788424980fa3c1412486990b163ba2124c0411cfa34d469b83831d8213346fe848d006a3abc02b8693203a29042048e8104923ba403d807f1c720abc7378e93130204940df88a4891b01041c18ec1099a37f403e8f05091a399c78884c50c95123603e8f0504f639f4020807f1d261a8c3ed902509610e0e1c18eaf099637f4020856b1c721234030807d1e0a09bc73e804119be20bc1cf80330c8d15ae1c18eaf00fa3c1413784cb1bfa01840208e7d0ad63c5466f8827105e20cc1cf82570ac20b240918f1908de509478587110c8f1314779456b8ad60102265c4cd008112c666f848d8ad63c521c1c0570d26092469a824b10564b7c785804100fa0e0c78244658e223bca1c1cf190e223bcc3238464808301f47828efb09963b54246807d1e0a0e0c77484cb1daa162c77d80411bfa39f401a867504f612c476080610b0e23c43ed87d902ea409441981eb047a0964190836107b211bc78c44b180fa3c141c18ee90106399c78884b10c971c3c779458b8d361a5c760864b1e21132e03e8d4f1e090e0e73e80411bfa01f4782806307063b5413e912919fd0e0e03e8f051cfa3bec0208dfd07061236757805722c6132a1c1c3a300c61a6424d81cb006a19d413d80930fb61f6478c902520aa11bc11e84a307060c8426488f11d820e141eb40419df601f47828e7d009a1f0c7578675096e3ba434c87771daa3c64246846f111e224c44b902507e220f40208e9303ba44ac1ee8ec106c209bc86c40418082086c0a4806d0b16158c723836101520f741eb80a5064208fc14d80bd01be38e2246c07d1e0a1a6402683831d2639d409d848d1cdd1f0e03e8f051df633cc3e184ca918b41cc76044cb8ee23c5203ec4cb00f922967a08f1080fb01f4042c4cf1bf901f677d807d1cfa00d40e5808506cb131c7378087136e229402e808f0fb241548398f411d82434478840859cfa3bec0e5803500fa39bc02e8087010a3a4c040807f1dd23b0426389b706c9021673e8efb039600d403e8175010e3bec41684b5010920b6737805d010e020c2638ee9099206de4db910a80fb39f4416801300f201c403e807b1d2637f47748ec1037e) (q (ReplayFast.packedGroup 6 0x118c234846f123e266409cc6630cb608946b586d704de1b0c6e740bb844a00640fa8fe90bce35ac36b821304da39d465f40a980420e8c48a843912a6105c22c887511ee48f449e861f0152252c1fa83f71a0e24444a140a992a6105c22c88750966254c408822704461b4c36f892526760b1a010c91f122a254c0108937082e088c18680a9085624b41dc8d09268902a648a802101520c2c49b80bb0f66198c32d866d0452088c36b8f3501fe0eb41f140bb922a0084054830b126e198c32d83c7017609bc09c86c31eed04e648a8021061602a449b83c7017609bc331865b0d863eec6bc8fe88177198c32d82250cda08a46ab8f591f7603fa054c22504463434688826b1a29008648a80a908da119c010892d123e02ec17d8929025319a4331822504461c2438180e31fd235f46b2826b1a99038e4eb8d7f04d6359a05dc9530cd2196c37989250dbe08b46958a051fd10086233846d122a254c334865b044a00641138021004e02ec37989250dbe34ac4b38a051af6358c135891e8177119c23686690cc600641138021004e0bec49487090e0602ec6be8d7f12cd02ee494891f0452088c1aa86690cc61c0c38480bb04a209ac13889311c12283465240bb844a00641138021004e35946b3896681530894054842508e20a742238449126224a43818f6704a2247a054c91f125a198c32d86c30d820f047bb40958bf61592042cfa91f4a529c03ed1ff21cd01b62de90aa80c339c467c8e3a80b73a0c66340558c1e1e8a029c74923de16ec145404387220e2c2064041829201943de403380ca02ac3e2401f80823b7400f8f05008637f401c80611de6015476a80330fb6401c8268e4320fe13cc7858e391e320b0432a87910ee500ce00f80410086018426e8ef31bfa3c140198053070500ce00f80410086018426e84e31bfa015476a8edd1e0a289c74985a50072016c77985891cde024c01981bd039238e40d98ce880ab010c6fe801f0082018426e80551de63b74782870f1e22548400f80410086018426e8edd1bfa00e402d80910a5226da030c0431bfa010476e801f1e0a54840218dfd00b6007c78280411dba018425c8523094a12a477d8e6f00ba44748b28e7d037a071c7eb8e9280c3010476e80431bfa007c7828ee900c64494339888e80a701746a94043803e3c140218f0b08ca016c00f8f0500823b7426981431a7e3bea021c8891d5e010c788916b1d82014c00f8f0500c23c543b88efb098202ea030c6c900823b7402d868b1e321e447fb86f1053613cc64e4043803e3c140208edd11123abc02d870f1de6134c25e8efb1dd2352c737804321e5016e00f891680ab018402f8ec1200a3a4a029c0411dba010e78e888e803f010c76080531d5e007c6fe80411dba45f44409055098602ea029c01f1bfa01b40298e7d228e0152029c01f1bfa014c00f8dfd09863ba40218ec100823b74839888f200e02a42c240559daa0d4c124405389aa3bca00fc0431d82010476e805300aa007c73e805b23263aba02dc0610d0209b43ee401f80aa014c00f8ed500863b048a38eaf220e016c0c48f0a80b709b40208edd0d02018401c8f1521be16c4750888b037a071c15187cd1d2638e411e814d009e0c840b9405580a6007c76a80431d8201840208edd00aa3c2c02d8085228e196c3428eaf1e2a09b486f85b11d4222040e382a310663a4c71c800500f9021678880551e161b140208edd0cf2010c76086a100a6007c76a80610072087423a805b228e3abc13680851e2a437c2d88ea11102222c0e3883311961f3412b82590e3a08f4168941d10c60dd2042c0431d82007c76a805b228e3abc13680551e16010476e867900c2021432f86c2810b0d3c88b8573211606f41ef846f24a1016e0218ec100a6010476e80551e1619e473e918d1102415403087dd04da3abca748e390072072c44587df011e0494737812b02523bca02ac0530b6a007c76a80431d82010402a826d1d5e451c8fa950280ab014c00f8ed500863b0403080411dba015475791471cfa1f7433e8f15069a540a02ac0431d823c443508053003e3b5403080411dba00e469a8d370d021f7473e80551de6016c71c90cd1cde148c878813d1dd24aec74981db010a0a6c7549050810b01e4183830d05920bac2348257081a20ec2d0889529cd016e160804f218e050428783070272112498d80e280ab014c0218ec100c2010476e86810fba39f435080390b3a434c71c8e6f058204dc02d92db060d014e0218ec100c2010476e80391df6014c757826d09a23bcc2ce8e3900aa3c448698e6f026e12fc7748c9f03720b2478582c1060d015677d80431d82014c75784d11de6010476e81891e16502425f8d6f1101014e77d84bf1dd2007c76a91471cfa1a240218ec100823b742688ef320ba3c44839888f0e1a401c7858f1922ea11bc82d8f14803f010c76080411dba00e400f883b073e22549048efb097e02ea00fc0431d82010476e8039003e220444587df24123bec25f8d6e803f010c760806104e2010476e8055003e3ba403e80531d5e12fc77d90df1e2a0d4c73e87dd0b0a19e42798f0b0576025202ac01f1dd2014c75780411dba148c77994e91c7213f429085851e16338473e401f80a63abc11180431d8209c403080411dba00e419f919921b23a4c1648361010a225c3ef920919fe) (ReplayFast.packedGroup 6 0x1bd411d8f0c806f000c07f854f0031000e0a68919029a040400c854909e606c407f81230cd2198c1128223037204dc11e90710a62038412480031bd637b46f386a100ce0b4c12b8835200e450c12c8df0800713cc112822300063a6c72e803700ba02443ed900722863ad412cc70d0e1e144425a8efe8007096472d90d3000648fa12cc4f3006e27148698e610a2212d473587111cd1092611282231d4637d47328eb90ac2019c35082d320d108f60808019037204dc0a687810a9206c4091823d1fd21e5c911423d89e60d2411282231a2234346908c990ac21f6c80391431a32325c25a87111a4d06e60a68019020206e42a481b1222506e606d8398829b1ecc08080ff003219a432d82ff060211b423389b513aa26e4379814d0dbe10841448bdd258602e4851410181fe00640808da705fe0c0448c89c7136a27544c389b9084248f40dc88f482031ecc07f81011386271c4da822988723f02080c23d003219a43318225044e08a4111810105fa0ca421789b9058e04dc38489dc847b0064334865b044e08a437886f50602040417e83291372270c0fa8435082a261c22e887303733e9492541b1803219a4331865b037206c437a82fd0e1208f20d8c019027e04ec0a180ff024619a43318225036217a482990fd1a22336c66184cf00ce02ac693869b0e120b2441b41b1837206c400c813f0276050c33486630cb6092425b89ed2096183c8a686f320e22792124c6690cc614c485390710bce18848a88fe88373006409f813b028606e489f851b096e419a0dcc019027e04ec0a18227044606e41fa8349096e0b1c6658cc30ad227aa0dcc1b1003203fc1138229037204041948db51386187c51b423d8362006409d814301fe08f413b8a36837303fc0dc823b938e1b844da41b9803203fc09f8e33138e03344da41b1803204ec0a180ff0cd2198c32d891905fe0c04236846713aa1bcc4da86df1a563fa4384946281ff0064334865b044a08ec124813f04b203fc48c830108da119c379814d17ba29e469581b11fd103fe12c8019049204ec0a18225044603fc2f085e907ea17cc69286650a6609bc3d191071a4d03fe11d80190492096409f86630cb619b41148263060a09bc3c0828b01fe1e643cb8bdd0d8608941118d0101d20f1c0dc428b803204ec0a186690cc641c43dc82778a62130477b426f8f6608ea131c019044e08a408083290f65096611d846f0032092409d81430cd2198c3dc87b30f0218241af81e707be130421683490a6241c47f44255829200ec0194249844a088c68f8d0e847b006410a8db502020c1211dc2250446347c75882319e0e09bc761421d842a369c182421984d63d8a0e3cf771eb209bc79a41b993d2033452c408991a2022479382751e9906de30a8138836718a487e41899f4a1d8a0a6c5df0bc23fa203ecfa51f52187403e820a82731504a7b402b8e96007a010c749003d00660158915003219a43318021135e085450f87090e061ecc78940218056245400c8a670872008411282270452088c9ec8a1f13aa04e452a844d053e21cc22f845d063e0e8ca00840f147a0e5c5068354827318741128227075a372ca038ced10e62a140758fa91f4a0a7c31284a5294e48541769189017705d4a2340a98c2a009e2a0926c803300ac0108915017634e469d8019084e02a47f440198032009c4ff80df070d02ee237846d1326198c32d82250446275436186c101d209ac753402b922a02ec3d9802a82531b742ff80e388721592015c0e30176008448a802b0c3e1c9c3038a588057001c2a08ef519ee270c77a8cf704463ac469d8d39044a3b0c331865b0cda08a4459802b1fd20af44ba82bf1c760864786823b065a269c41383a3086620cc22f825510f21a6c35091e681cf19a432d86f11e1a1b744e340e381760c2448a802101c6187c07340e381c6039e94c89e881c74a644fb854114ca06ca05dc9150176109c212846d08d2196c33486f304463c3436f832d13bd02ee48a86690cc6196c05480e7029a06247f4870901761bcc071898f289e262a071c5e70bbe008400c8fb501c654646ba8cd70dbe34a2071c019004e037c96a40bb815219a4331814d0e1202ec4dc87031a6102ee0a680a903123fa42f380e7025217c42ef86690cc61c2448a82250176190c071813903621b7438681b70e0628420dbc5f10bce177c2a2852d0a2612d46d441398cd2196c11282230de20b042a285150a5a12d425b8e00817711bc05d4129931e261c094846f027106260a680e701524b9c0fa89870252263a0a6c0e7122a19a432d82fb0de605340fa8d051a55053648a865b0cd20bec37980e7015208947f4814d031206c436f81b3842a262a0d8ca051ac609ac6bd4189842a261a0a6c9150cb619a417d86f308de04e46ea86df1369039e48a865b0cd2039c17d86f30152008411881891fd234e4695846f0dbe278c0a68d148313196c33482fb0de634ec696846f0dbe278c68b814d876a26d20a0c54b0df5039e10280a90042245433486630cb619b40d880e701e6336c66e8fe881cf0894113822301ce11bc0a08a190bf6150430b863529ee22fc46189db11ee1fd44dc88e7010e04cc05c91eb058d050633486630cb61c2480f86f114221b746968d2b1fd104f62a58532815319b43318449088e0a74233899f0b81008601080a9126e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x47bc3a1874b14fe294427d8334848f0e1c0608a6313a20f1c20a8439196a117c0ba88731f4a48548f78743285229fa0b9ccd3129903061c389d105a60e1c13b86031516180453a826f12fe091c8a489ab0c3a0b4450d91e312161f4438185f7148e28e421485c502e61b0406087130e2e2944369853903424adc02a81f1027e4992169c38705a2286c13b8603151617dc123826f12fe291c51c9149135618741e88a5101822742168c38704ee180c545860114ea1e04123856f02e509de23c847b070e09bc4bf8247229226ac30e886b121a05cc17f91e31435091e0b98247070e29fc137897f0a5a11cc2da8175014a07c41e884c314a1091e1c38a7f0c062a2c3a4860114ea10a439d817304de25fc070801f14a24e3417f8a390602286c47089f9048e2744381827684df05cc1c38da7135609bc1bd8a7e84df0e1c0b9847505a2180c3008a8b14ea1e0413742d1870e05cc6d389ab088a187423d84790bce21ac219880f121a05d40bc918b14a214d451c42bf88f611e42904173870e2534168860114ea0b4c4bf80451472057c0b98387008a28e40af841b0c062a2c3c0860114ea17dc23b84e91e4229fc2b085bb281a294415f89ab115208944088d4713f105ce23a81f71a3233ac24c817285a70e1c16886031516180453a878105a629fc2e294390bd2143a169c38705a2180c54582d314a24e3451c841b0e92180453a85f708ee13a49f489ab070653048e685b5120e03ac408854525f6179485390fd0d92129c07f42d3870e0b442e7843f209e12f448481871ffe1192168c3870c3e29fc23c847b05a621b440785d312fe0b44454864308cb26ac1c3844b0c52084c7e2817508ca2942321c47908f60e1c169886d101e48cc4fc85d7104a233c17d8a1a8c3f0e1c23c847b05a621b440785d312fe175c41291491356233c9198a1b05f627e22e9c387008a174a169c3870c22187430c89ab14fe45242ac897f008a28e42e184a5217647943a18175035a294421f82d28bcf0e1c2628da713550d6639483588bc710540c3861b1969178627786e711b5177e2e2850e8bb310d49c745d3a31628e22e0c7670f15143e305850e8b7f129427485451bd1131623d8479098916c62a9946a8b4f151497d45a58ab232dc274948b000a410a2d0d2632519167625794608b37123c2a98f250a29165e2db8a868b2b1b7c5f744dd88f611e48dd844509b9162e483840f8f521eac3a186fd081d16261448fbc8b0b2874319454b8a7a152a2bcc72919c5094e2e282528aeb21cc9ae45738b8a3bf2293c5c30a4d13ee0d681a112ad09be683826f03f207dc68c810b09f515be088826e8adb3ffc46086368ad717ec68d8ff88a9f1d242a745698f6e001a2b0c619087e1d4c0bf846507520c44433455b88f611e430c886c8a9f0f0c3bd454b9b4e251229ad39f090d11ce23d84790c3222ac239452d88f611dc23c86190e9222d2295c8a1103246e2290d3690c064612288c6090f5e1932287c4e91e4215640fc81f70a1e067c25791e48a1f06c401784990af113ee24c802e89bb10cc265c58d21cd132639783bd0bfe3322262c61d10d903861b080e0898711ec23c86192376413a258c5bb096112f630c91ef115a11ca25dc495250912e61e48ca0896310e425840e18eba0382258c47b08ee1d248f7861928b5123637e811f01f9122e360808d04560a1208cc48f02321ca49578f250da61aec82140ff891e4bec07f86eb25e60922239c47b08ee1d242cd446b849e1b04046828288cb11ec23b87530b3510ce23d84790bae2094105440f894a43a46f9437b88ee16ec1c1847b08f2186c2dd884911520dea1fbc6d325f50fd67d4882310e62434667876f24290f8e23d84790bae209440c820d024e08021cfc0a5028907be05281ee87331b749614391894a2a221c3c6050b9253321c1c2bf1ffe2424a60437b88f611dc0bd859686eb109483743658b7a4f921a9c4390512104c67a434d9eee38741388f62868703144f89120865f0c5466c432d853a0bae801874085cb17fc2d342d3a3164fdc1ba42d188f211ec42442bf8ba2173c3a485948547108c64a41198c1604647e5815711fe4fb48b741d58e2e240c924419987620edc1d58b4a82631b0404683cb23da1c5c0ea8131050a0a0c3bf877d0d8a1c04032867f2a51042621c8417274617ec22d876f0eea4704a154103833249e40f48103021206c214ec5f90b4d0a2e43d889f10e63e9421c86150bf6348c04a406f80de14ac8394277845a3aaa09ac135283d000e001896284df000c39a400580060012131c0030ab5096600189f284af000c4c2424980061aca11ec0030d5105f6001817c8477000c4b8422780062562112c0031399088e0018954823b000c08e41b98006253a089c003022506ae00181aa8363000c49d414d800624aa080c003124d03fe001891281cf000c337402f800600ba070c74d003d02462de85d2806f0a24a0140198f3e183c37a4003800603fc1128227044600dc0488607003234f44e189cf060a26d420a85fd042a3ac421c898708ba21cc5298fa91f4a0a7c1b6844d137d006600180ff13aa0064334865b116626e417e86f3252226d2048c00301fe024407389d4812308940018ec31a7634e401b80ff003202447f480e1216e28dc08784511ce20b4c4dc4091800603fc334865b085e) (ReplayFast.packedGroup 6 0x100c584825515ba492c486889f120e20440a5861d08ea2ba423d8b01226e2c1c3d7864888f7106c38184451a7a1ebc58385fd0afe53f4a5d82010b6a14e423cc157017251aa23ac4031612095456e87032496243444f890b0fa2052c30e9385160244dc58391730da61c4c3608ac08807095456e924b121a208c96480f501ee241c47b88110e0650cc0a5829b12820e8600484230c064da4100923d029200ec79f414b84aa2b7430e8445159e0a241d08afb082651544398fa91f4a21a41b694a725921eac0a580eb01ee03d437e800928aa21ec44f88751022104c4a08c671602407c58389c10bfa292c2b18201100603243e043a184aa2b7456782890c3a11149258703120e242ca198fbd1022215c07582d7049e05d456e841f104220c4580830f06d22bcc2238ca7072e0e8457483d111c22a7c80f9245160d0f8ea71924a86db11147d48fa506da21a202dc2452366016a16ec74b15e50b3e58080e51459095600483e315d20b2422289410836095458382cf15f6117443988751f522044a5392c913462c043008a2126c2056c0b08032859f095458383e3059e2c243d782fb159e10a45748ac1290a0b72167c61d05f611d4567425587c62ba420d82c9088a25042fe82cf15f6117443988751f522044a5392c904aa4d82167c3e315d20b3c584840308ef2bcc015c75d0055100e30e82fb159e11cc58090eb153e17f427484290892106c1e88403101e22f41008635017214e48214403888a01f452682e905be097c18e913b0e76039a167c5fd08360b2430e844512820b3c57d89c126ba350c43a83311022100c897825519690b3e17d8acf0c7e2c047f19001059d1196315938a88670a2c9ae43e38c3a11142198acf08ca2c1c23b8b0907c62bec7e094551602262443943e3885a11243d783e308e111de2198acf0c3a11d631f8b011faa262447a446588662b3c164861d128218ac2fe8465161211cc58088b90f7211d49958f4a88eb111493f82ad1b2e0cd45794473947644da232c0090bfa107c2a186df11ea23fc35b8fa9102e0324a5392c908ca07fa219c009059211144a082fb15f6105422e887310ea3ea440894a7259210cc12a8b0713462c0451080cb08cb05240194255801209547cc44339aaa4d845848601270a2c021f1c3d3079a2a7c95e8af286f7207448390e7294e0cd63a18175090d0b3e3018615057f18cc31a82478b6a14e408c41ef8dba091c0f78ab2848f0c541e684250c7e4b0c56788ff102e4da40ab8355007e0abc96341efa57a4b0c3838af311ea2ba422383cd03ad05ce0ab815f19c62ba2094c5c70b5d03062e1800f8a8a0462006c5cd03dd002606085fd001e0034004847b08f21854943812905ea241c40e88bf0c6a05cc12381bd057e0cd492484dd088a4b24a5390e702ea1d0c1bd920d1492063422383d1271a0e6c4028a31061e1fac20d886f07c60b3c07d437b88f611e40609287120e0cd48738743103a529c0ba92490c2a17f445f8635259203ac37e853905ea16d42d04335857e18341238173018217f423d84790c2a0bd42da812910324a1c45f8907066a45245238995241a52ec4cb815726aa0f4465e89a1053a246a19ac2bf048e05cc06086150bfa11ec23c9287117e18d429c82f50b6a04a440c8907297a48344d2854b14de29249958fc51462106c2f242bf848e05cc06086150bfa11ec23c9287117e18d429c82f50b6a21ac47f812910320cd41bd91490b2e108c15f8d551f961e349dd815701721ca436994411eba52f45374335818218542fe847b08f24a1c45f86350a720bd42da886b11fe207448392492592529c87386fd01d605d43a185a1066a165a1bdc247018218542fe847b08f24a1c45f863510d623fc09488191362108c15f8d551f964eec0ab872925f2268219ac7671f95091e19a80c10bfa11ec23c9287117e241ca5e920d12f225ac12384450886255c27d821712c1091e19a80c10bfa11ec23c861505ea4a1c45f94bd048e25e219ac0c10c2a17f423d84790b7a0bd2123c6350a7216d42c5417382e6091c06086150bfa11ec23c9287117e18d429c82f50b6a2074483899b2492137496494a721ce1bf452e80eb02ea1d0c2d0417382e6215406086150bfa11ec23c9287117e18d412385411271091e06086150bfa11ec23c928705ea21d4483824682e7030430a85fd08f611e494382f510ea241c0b98247882a10e4a15876f08b505ce06086150bfa11ec23c9287117e18d429c82f50b6a241c521843f0986103c52e4129818217f423d84790c2a175a060c3870182298c123897f087204a453a860b02e62a2c301885b147201144a683c912f612cc168c0b90da62f720b9c3870182298c123897f1dca0b442e788731f4a0e1c0b991e3042a286a169c629021e152487e42d18f020e1c0948a7502e607d40608a63048e25fc21c8cc514724ca437789f928aa21cc683855b14fd04a61c380c1048e25fc53184390c02331451c812927162a2a094c387018204a45314277819a25ea0b9c387135618740608a63048e25fc20a827714fe0f24772935710e61bf47d484c5259218040758a750db605ca13bc387048e25fc06084b114c509be2ac914a848f0e1c06082470c3a18644d58a7f223e05ca123c3870182298c4e883c7048e09bc439845e84df0e1c4d580c114c606f421c8fa5242a)) (q (ReplayFast.packedGroup 6 0x144123848d048e192c1f2864d016112e625c8bb688d711ac5f5464d851e105c301861f276210dc9c7845d0aca318c43c86d317d60f242158843011a1b0497f912e8c9708541f2c24700a212341f2413194da40b2004c00902610106004804080670024019464980125252323c0090f95004600480108c7700243de4623801222622f4c0091161143e0048650891700243e443e5848e11541f28308881710dc21a8b9487cb180c05884550c861c9c81693b1086a21e463185650792210c21586d3225e02e45f5848b251d091e058840b16c2091c17d92991669091e20580b100a22d8412386230a1e2c62123cb4301622d9c30186dd0a7e091c58c8f9501d60f92123c0c5048d102e20585e88aa3268c5c3440b80a2154420546238c4642d2205c0b10c8e085430f82fb0af21c1c408881912024b0c31d837b2532102a323c0b100a2190c9ec861f0283188c0a046438e4e312a30fc727176d0f9638186dd0a7e40ac38a83e507c23ee22f4c05101621c9c640854709d217a405c83f70d6d17de3b287168bd31c9c64084e90a8e410a2a8c5510b9204622cbcfe1259103f607e855d0239091e079812f0fde1fc47d4889b23864482028c0b1048e01442b44365882e17ec9ff41b7836e306a028c2470162165c2fd805116c2105c2a093fe80a3091c1b280b10b2e08542fd80510bcf24cc62240918c2a02422ebc02b18f5091e1238c9316da02c4301804520da31a2123c247042a0d922bcd2a326f63082123c5970162175c2cb80b10c2a17ec2bc82e50c6618d41238b668af322f445f8fa5102223dc8db93691ff23f2c5ac81570af22d3a2ebc541001218542fd8635118623043fa88430fa220343e785bd125e04c45eb45d38c2a18d445f8811125e491461945a18a8224bc5ff459781620d942b88595842a314a2b8c54103bd12f60158c7c86cb02c425e856906ca17ec25e80b10c2a16542b884370b2d15c605884bd0ae20d942ca86150bf62d843db8d391a76150409c8635183622f445f8fa910224ef463782f3248a31722cac6150bf62ec458c8417012310e40484365897a32245b780b10a820d922c5d45510ea20449384571816218542b885fb0b1611142ca8597882e11fa2cac5051889162e2fd8bb1082e10e42b293ff0da614e429e9223176d15c630a8bbf1912314c20a8be0897b02c425e88828a6b324c0228c69184e1e245f844c588de3a7225ec5350c2e02c426284bd16de04e417d8b34897b131429a82fb0c2e02c42ad8617016204e43938541184212f423785618a8a3bd22adc0271851152e2de926e8a6b02c42628bbf0c2a0bec23d44c5898a02c226ec31520e9131630a852d08ee143c2fd93d90a82536c31a8743117a22fc7d48811294e13748c58175098914b65df860309f5148693f8ba88a23185c282813917fd143e9ec8b4289f724cc5ca44dd919e4ef461e44c5890e30ca25ec4450bf618545e48541011a536c31a8ec70e8622f44618fa91086529c9de817518263ce41ce8c09049e10741df82830e1653ca23dc139170d11de5df93d918a5102e95e8c12867b3fe461942dd9eb24f0c79a41ef9faa229c80841738b9e175439f93290afa1b4c8d7414b8c1e3f9c27486ef0bea15c43f640b182e6052c5598615160e102c0b982dd1612052c559878103de2bec21c85cf0c2207d466283c915d2167c216815726521cfc10a8477089e0c5490192c71f6a0d7419e80b088eb1cfc216887f0372098a16ec1730c2a2c1c0a58ab305ba102e54f91d508ed0b762058b0103de2bec21c82dd0dba12ca205c1730c2a2c1c0f78afb0872052c559898d05ba2a7c8ea83b115e50b760f78afb078a2b020f7c17302962acc0f784bd081507be0a58ab308f6085456e8b0908ea241c0f78a9f23aa32b457941ef82962acc23d8173042a2b742218703161211d448387a70846173c2628b01247a23fc40b918b15d207bc16e44c588f605cc30890b488f705cc205c615160d05ce0a58ab302e62c1c20584bd15f6105423d84c388723e8c8f144bd8c46112c21487af0f26198428844b18076033a253c3c90b29123667e8d0a88172c240b98b0702962acc10a8add08ea3f3a1b2c3c906c9100e95888c885170a2c81642cf886a40da0b9c14b156605cc2468b0082e70b3c31587b90806102c567817308364e14574440b82962acc31485fd083e05cc57d843928aa4ffc43985391f4a478c3d58add0dfa047c87e4173880617f40a58ab302e618cc7a593e908ed05ce45e88bf1f4a204490681ff15e64fa454f924502e61cfc574440388160b3e1678403161234f4580814b1566123689b84a71179100e21184032a0e2c02201c14b156611ec3b189071f4a23dc27492c30da6100a167c2cf15f62b3c2fe8439091a2c0487791b9101e20447d288bf242a1dbc319448d859e2bec21c8acf09622c243c0841f0bfa052c55981f50c1e51549ff88730a723e9431484e923c61eac2fa848d15b90b3e56782cf09622c24214814b156617f423d814b1566110c144870329fa3ef429c80eb04c50b3e1678ace8963052c559854311ea129e7d291e308f7085456e44758846204447b923d13222c0222dc06501ea0e8640888f70741100e2fd880f117a355431a80b90a723d7212ac873117a23d422d8d5d0eea486a0a5c25515ba492c487887d088a052c9d28afa8297) (q (ReplayFast.packedGroup 6 0x2cd48d18541125e535c46188c10fea210c3e8880d0f9e00245e440ed80560bec028802b0f5e02c407681310bae4fa409e4131805611bc01580510f5e02c40768b6d008a31a41e1815f0bae04f462887031cee3b4447086b517e20e740468a0d1bdd03b6098818d0a8218542fe8361037a4e3431a80ed27d213ea098c7af0852063422381d7079a04c20ebc541062504c60eb93850261075e3c092c705664ca2077c7630a8203ba0c6c75d0bfa007c49983f681df398ca6b40ed8bfa22f445f8fa910224b2452280ef01da284c61994a7297605240c681610021062e7d48fa5148a483461e4131827a185409885fd031618d411988bd117e3ea47d28811148a1d04619920d03ae30f2189c5fd0ba624bc5a14283a5d204c42fe80c5046724bc62541d5878208b426241b7949a22f20c5cbb70bf213ea09ecc5127b22ef2015c02b0af2151c8c0413387920ef45a7402b827a00ac0588133036e062c5b341b7882a10e422e8879108621d440888731f4a3ea45358215176e4b24a5390e7249203ac07780ed02ea1d0c1f287450e8e1bf437f80231fd6318c5f5824f077a1b041418281024a08cc0fd86470a1d062e20a843908ba21e442188731f4a3ea41e48215097218749de8cb52592439c9248c7502ea03ac37e874308d63faa09ec0b1005601442bc8133082a312c21a878108ba1374439887509863e9440885cf195a07fc2bd8c7502ae10bc8ea8b67198a318c963831526521cfc15a835c826702c40c5802b86762ec40db80b1190214fc2bc80510056306c06386e10c0246e4471881501d622743e8850b09ca188438a86fd0279022e1608e3a8057320429f8445051e0a6c31082c914b61824062859701d603bc0768343005611345f386c103aa1bf438082f904be1bfc12e850718ba106c3a0880f102a3e943fa87d121ce04cc25e8745011617a4311848b108a0c4c4344507889a1e041798315079e4d9c0fc85ef005e178448243438b2e03ac1478b61005611345f386c1079602340ea81330dfa1fcc17c884126290cee10a81b78162320429f8c45036e2ec430e8342836f3114028857919021c0c22180b10a7e031430088210bce317420d8741101e20544098fa50fea22743e8885f026606dc5b083c302be02348f187a70baa17dc2838ea10675179e30080c51466475a2cac81110ea142228cc4150a3115ee7cf8c208af302c466980b10a8226a402880b10c2a49b460d8579116e32022bcc6150bfa18d445f8811117a3e94058926d1836179c0288781065a0de462e83e10f521ee43a592f718dd0fc60c6801187e200420a9c153288515d649092708ac31bb437380e68ab71854261455181ba052a291d0a51ced12f635f86d90e3111ee256847c86ef1d2c637405188f60142049c4390b1501460498051192602c430a855a80a312f417d80930162014429184bd18a60ddc9ec8bbe86ef53c48ea817518fa2fcc656874b04a20ed41bb8908897b024c6448523016212f421c8415271e11746478873042a268c5df44bd8126322405880510a46314c20a84bd177e03cc21a8faf19724e3c2e78875191e20440ff936102ae02e465744bda3aa12f229ac41b040114b680193828a4714b417d8093192602c42fe85228a5b024c64980b10a8226a464445238a8224bc62945118cae4572282c6d30fd90b9607282e51c75137662593d9176d024e049847b93c201420dbd1d5005700ac6374093836e115404941b7836e15a405841b78866024a0c2d0a111b1024e04981b70162061417d8534830b02c417d854100a206f40588215030a185c94c8b86830b17ec23d8635117e108c936881111ee1e2c7fc89ef26d21ca4604815719c6304c21e86d50302061432494f488ef122c2f441b7990e014405881b7190e02c42a085fb08ee31747f188ff113e4dca23bc5fb085605bc30a8635117a22fc7d288f7236e3f2c1ac8c6e867b17ec31a90012449091e2e6811884471d2c60940938126014405884770446220c12385fb0a824f64a6d851107ee109c1e885410bf6185c2828635117e23dc26e833c894709f470942238162220c02880b10bf61ec411192990b41088e2258223002e18a410993e9084e03742388e3b0af637fc095856088ef02c464385fb0bcd0ade15782b708190fde3a5951087cb1d2c63a42e5818a030c61041418c2e1f54522412da6f6204445f82e4812702c4096809302821c9c6464093816204c402881bd08961ec477a862927d2088c7da875d0062028c2928523003e37fc7898eeb0d3a128c031888f112e401c3ef8093060e49343fc82bb00ae3c34a778ede848f14b45de41418c86141430f41318a824e4a096c72719010146098812d191201445b7824702822efc30e898910e6117c1e28bf2825b04c40588051048e2dbc1f28215177e18742a3898911aa04b4075901f0dfa2fcc27486c107ee1c4a096c61d13121fbc5f9808d025a0bec0618c2887cb04c40a084770161091e098824719120f945df843701624e3c64743e5826202c46478247191217642ca42478262323c058814108ee031417d8c2901ca195439e414182820142098c3e501620144123872716ce04c45a182151632268c2ba41318e4e04c45b3448d80562d621f2c0b1048e01441f2848d0c9646ac9ae855110e512361f2824701624d7443a88110af10ebe1d78ca087cb) (ReplayFast.packedGroup 6 0x24fc03780d58e3600047588231094a15040e7406984c24afc1c6838b093d018e14990bf00c500f614d85831c763ac401e84a5047e3bac413905500d1018e15782b300de0004213909320ba1cac2af8eb104620502000c06f05f601bc03181510002147c2e3862b08de0354955818a82a3018c0a881a10cf50546000853900de018c8a484a5039e18ac3d8846f0b8e09842bd81d7032a156452390bb02a2432c36585f309e208d419fc25911cd073e2fe81ce835f17f4287418b8f6201e63c0833e80c718ac000952b00de119c2378063035e1ec403c924d296e01ec400927b04ca00548238653014e0dd412590b080f312942378427031612ac03c80710b3a16bc47393630bb6440415d87a2895711bc0c5851f0a4a4aac25588e726c60aec1578689046a1b443928a248957135401280e8835f018c252862b000254ac037846708de109c0d7826104d208cc26984d121620abc24f92e30725127e13091392262399c8499166846718942d785ab04660e3435c85ef242509a613084a50c4a09a403f8e672062462436585a90be6134c15041af8c561ec4037846f0cf6062c037871b094a189421385590c1a16a424f81af0eaa1d5c2b087a3220203a40129362893f503c46988e706520aec994418b89a613449b14063800201bc2378539031603ac24f85fd00c618dc45e8fa92592137224fc00100de14e4237818b0a3e18aca9581f50f620cfe3068f208317129431285830e3617f403184c50ab2170c33d85a91d963b8c13483b70315075e25285db2836432c85d41cf8c2a18d445e8fa91f4a1374a6d94a724921d0c0eb40978ab232c203bc4ab0d5616ba031c5bd0989001627084db0d0e4172000c077000201c400284a50c4a01bc2378063039e452405985410af2464c04b41cf80e200140128541012f3ae43e38ec880c701bc2378077000201c4043800501d61294312858300c6452405985411dc23ae41898ec92186025c1b090cb003d018e03880a7004a013402485410acd000603b800500de11bc00085410a8d0016312924d24f613e2000c06f08ce11bc03b8541094a18942c18ee11bea3b24031849f112e20f43ef8cff1cf200041098e9109f20cfc75c4001800a38b400081cf0b863bb227cd2bf09f201ec059426ba2d64fe203bc4a50b8609aa039c07300ee47922cbc6250bbd15ee25285af147e432c8c444ef8c4a0d342988f9d0b661d5c26f434d894a419a135c6250a6214bc87484ef245906e63128213034a06e2074c0e904d609cc9f7426b9d4e09ac75e421984e63b0a0e3c1c7043209cc13c8f26863b0d3418e8e1904ea3d6210cc2191e9915e67778ec904e63ae22afc71b00dd05062a0814084cf194c13345479d9237d41388eb88a1f1374283c44507cd05062fe84dd02822f6c0968bd489f717ec2fc8b6a84c3403c92691f304c249649dc44df8d9e1c2226ec92f16e9131658f8141161912f62f6855f08190a869b190b1257e00fc15780430b6508e69b193c3216108d601f8427055e460a0d3c1a7123a010a045c5c7147d01be3df806f1172022c11a8aff2972108c1508af8846b1efc03788b909261efc03788b90ab2022c2fe8541046a08e430b85c30c6a28fc45e81751f52529a11ac627011615042fe8559042a49ec2e184a50b521d0c11a439d8a7624ba1b1c60d148d0bb637e943e84732ed43938bae8117160c4b287bf00de0c2c69d8d3905e612947758069111e409414782c90bfa10ac190829b073a05542e38a250e860bb478984bd1e1a0b0415d808b022e3ac401e836304b208e473882e70ff112f638682f685db3fc4176930c893b05bca46439d87ba3b5c55d839d157905a60b4948a892718ac3dd94b8872b150431e42f78c2a477a11ac6150c6a08d46b9406f8c4a160c2ac87bf00de171425290bb147e06540d08d3b1a723bf47758069111e401c17b83951e2e08dc84d86ab0c1a17d427882590262125426f43958eea0f5c76b42f78ce2124c76f90dd11f237fc0ec8e7e80df156431584a30b8612947758361217628fc1ca8ec30d4e01bc164830a80d3127c839849d00d23b0c34f8e7105ee3c4a25cc1f728b1128e1ec8199272d122e20a82ce88d710dca5943e78c2e0f9a0ccc46b03320f241de8b4888d706645aa83c318ad0e761d68a9886fb03ac1c841d782ea075a1a1d3a3156d0cee50094b515b10ca628b8e8509bd0c76251834c862729dc31b4283887208d622194ae84674624a30419f882208d2098c19f0261088e18d832883af1bf489c418d84de22f20c5d0c31d75044e31384511f6a084c0d28112827b1d2c1be4131832a00ba076c02b05f600ac058862b00fa014469e82830116532203ec051005602c43d780ed00fa309c0618131184e011463485d707a22fc4360822d07823b3474e93171c5504c6058802b00a21ebc03e80ed184e030c20f8b6d008a31a40af81fb101e20547d288530fea213c2eb8131177a49245f8927d0e1a0ce2098c447042a309c09e8c5080fb03b4028802b016201f4098413d91de00da03ec13d08520f4422385fd0a821854497926d0c6a2ffc45e88c30fa22f248f686d327d21c145c3844500fa293412f8315063a3024073832d0e76308209ec13d042a18542fe854124da088ca6d8b86827b17f42d09233101e062c27d844b0a82238c965926c826302c407685fd0152)))) (q (q (ReplayFast.packedGroup 6 0x112c0d281ad00f200c427882990356103424a823f07d20d142bb429381d64ff2134c53b035f012c30a854d0bf218d445e81af1b4e0986180824b8bf21854497847316f9092606292a88487110c588423f8c1a12ea11ec54d1de908e62e185a4846f10f42f142358c16166a031d0c900c508ce223837481c3160c07040ed800203b2118c4151ac10866364823c83bf10dc65a41d9876610ea0ebc41f10e102fe20a84c2809702fc37b804a832b1c0c0d3404b832a012c8608b16809702fc0ca8b410096150454e810f1bb22d5c23e81cf831221ca00ece73003a1ac432740b5816a0a620e0cfa5081d06e60008acc835f111425286251f523e94106820b01d605d47398f9d0dfa4f742d941a78b7a3ada0a6c42d029a1e7a05fc04b017e06548608bae832b14ec02540bf8c4e150429c853b15f2043c252801d1ce614bc3588526809717f42c181df034e012c21b80bf0c2e18d445e88bf11923ea4408887d032a082a05fc4370c2e2d044af85f905ee18d48e988bd117e23247d4881110fa082c7cc936108be05240328367007602fc008404b834e077c0258b93162217e430a84030c69069e0ef804b18862e4430a85f90c6a111445e8fa9041605d422285f9285a1d0c76386fd07ce03aca414195882a3e640e08cce83172be40a8d1b915950506252854d069213ba09ac5f9125d048630b88731f52082c06ec1750cf5035636e809481672d7c8208c6c814f1534739408ba98a1172037c33d244a1b8c2ea91b08097029c037804b021e376421c86f7167a17f404540a780de17f430a848a80df077c62185f90c2a18d445f881100de46e45fd406f988617e430a8635117a3e94037810f1bb2483461c40978c2a1282045c74b285901ce9068b2e80d31c0c56d4063a1260922025c001061100f62e19032800301bc17d8000804b49fc54c401595c2495c56a400180de00542fe8427007a46942e293b5000234e476180251e0e08c413982751d623b5c6ff82af009500060378015229200048608aa4807b0054000806f0c5618942e2803d0bfa1ec43c0860d0bbe291c031867b004a0684237823901d207647428096807b109c13084470342098495f8233280a16ba012c0150b8e12943128f6f004a022c2d481a126110096252806f002a452400085eb231237cc0758539004a111401e401580de109c00a855900e6098403493da80e7156400a800100de109c2c180a71d8612942e1867b21763bac77e88e5111e225c80387df00e6035423880b30896111ca0740d587120f6c1208243069639d487f8e7f1bfe161c78340739d621fe4118917d099e3b7a038c447136501a61308625257e44d41c285b2802b000403880a70c561ec42ac860d002a39042e1929a802b18ac037846f0f62109c00a90f90d5e0074134867a802b098493d862508ce11bc3c0842721620aec15792e3046a0e4c1ba8069054200542ed8f3b0f4501c6000806f0c561ec430680a708de156431285c3217602cc039807081674d8c47386ab2329029e55c8a91013b110c03dc7030b7a2242038d29b014d018e55c8abf009b17e41ce40498e0629c201ec3e7004900c63c2947e804b24bc554401d894a0d2425286251ce60d347ce84de800301bc17d80010b7e32dc252854500de00748a48063013a423496b401d800232dc00e942301ba4b5a00ec0010b7e12942a2804c800301bc00e8001084e189406a80eb006201c425280252292419409080b303f2135402591a5249a050478382191dad009603780d500621294038801d0002109c0538025002a0124225927b08e20f6c01e84d709aa37cc87486ab00f500f603780d5006201c4053801508960004213802508e249ec1ed8321026a00f203dc75b046e4c1a01ecf071d6219d401e4031806201bc03d80d521f2452400a80eb0002054203dc06f0062452406a80eb0002109c0a0807b07a24934094cf07024f37fc13a8ec280f7005418e8a23249a01ec40092bf0e42069c094403181aa03ac0378001024e43e4018801502a101de03b86c282a334e46ff8ec3028209c43fc8ed7055e145c2318346828315040d7403180de049c25280d521f20004213829b089649ec0dc847107b600c419082411d863bac3fc8ead1d61049e06a806f0002109c0a090791a7237fc3e98126828303540378001084e0a6c225927b037211c4926803107b609046878f0712b63ac425288bb1d523baa093c0eb1a7637fc78381af04ea09f47618ed7249a0bc42d140d5803a189436585eb0bba0354252853109a2131c2d491010aed035600e86cb09e217ac06a8127014604c6098808a824f0354037801d0d9617ac0008625084e1e3c252853109a651842d4871b26de111c1c4847081ab01bc00e86cb0be217cc2f58001084e157c73985390a3a073c03082b90562189404482610b460e4c150404d8b86001200ec01d0a5201342e386252192156433d876b0b51012e1e883d308c6077402540638b8e0012026cf6f003a14a429280eb00c6021c03880a7009a13642da85410625018e00e85290a4a170c270404b897a022a00ec06f2126417402582b9003a399c06a404b80de424c82e804b0896111c231826100023b5c7388f071d8638ec2528273024e073a025c06f21260004213806308e234e47388e3b1056092c092804b1bfd018e037909320ba43240318427058e) (ReplayFast.packedGroup 6 0x4862dc8749140102462088090802b04bc2fc804b0242005401585b90c2a18cc45e88bf1f4a20441bc815084d315ac624412f8096048400a802b0bf218542dc862b0c6622f47d2904f117e20443b0812f06f207d42dc8aef2316113c3a48ae51fa60cea097c5f90c2a00ac2dc8633117e204445e8fa515020de455740978ea6484200ac121025e14ec1258015012e09a42fc86150b7218cc45e8fa5209e22fc40884290f0216e430a863123722b1c56483cd062a4b1c39f932906ae1b34810412f8242005412585b90c2a17e431988bf025e14f4408878323722b4a097c121049617e430a85b90c6622f47d2904f002a04bc134c5f90c2a16e41508632825f17e431988bf102209a4651812f0d222b4a00ac53b049600541a685f905f618542dc862f117a3e9482788bf10220ecc318892f15aa0f34172832f83fe055c39f832e802b14ec12586150b7217e431788bd1f4a413c00a82fb0bf20ecc096892f18810ece4978ad6802b092c00a834d8c2a16e42fc8261854218ba00ac42705f618542dc85f90c5e22f47d288bf11ee09843228014854322f47d288bf10220de2130d3c515c100569e280148497012c13040978c2a17e402582610b722a0431988bf1186230440887f510861f4440687cf012e4bd429e834d0495025e02582610bf216e454082a10a7624bc17d809686f30de4172c3e123dd0a862fc853b125e0bec554872717310986058807d01da0b92090c2610242369c2dc86130bf218cc45e8fa5209e21543b18215187109862fc804b0c2a0a846d38121809618542fc826115020484239853b125e2e0c17e8b90824314ec09042618c2a17e413082a188e614ec4978c1b05fa3112130c61504c216f42fc85210bf2535429d892f08e630f417d8c1284c3185415085bd04c10a862fc853b125e11cc5ca82fd170d09862fc8633117a3e947d494a721ce05d43a184870a7624bc17f8631186504862fc8a8105fe098205dc75d004102ce3a494b4809702ec15080b316be10e40258001153a162c599404b816602ec1508b5f009623cc5ab404b816602ec02582a116be10e4a1d82fd162e2ccc09087308213105c21c86152746042412a88751f4a23dc2e0942a873b17eca6543938ed2115a059c0bb01660e4c025806d042a17f40008ab1170a10e47cf4393854202cc00080bb00962be460c85fd2466204445f8215073a2eba036c4150bfa01b2086d18b18b502ce02580bb054202cc0868dd9072502ce15080bb071a0a8431587b9016622e401640b3888a0a8431587b90c2a012c05d85fd073a22f445f88c901663ea47d288f710fa0bf410590e702ea1d0c0168f390746117c6428fd518310e7630b85028167232443e88bd1f520a8405d8617016610541e48cce872717f430a8503119221f42de927f1dca31b21c6c6f7175d0a861c680bb0c2a0a840008a9d004e2cca1c6c04b042a18541508001017643045c2854b15610e2e6af8389a002150a1bacb85083e07fc1b3c1570e7e338a1a2c4f7174d0cf68c58ae685db462c5ce423f8c2a11ca05dc04b042a02ea097d18b158d02ee05d823f025e2c542fc82ed00022a3c587853d28210bc620b950685db08fc05d804b025e14ec58a84390c2a17e431a88c910fa515417e8b0e825f08fc05d8615054200045478b0f0a7a49b205dc33d05da14f446187d10fea22fc44d85f9025e012c178800111861fd442187d1118220343e780bb05da14f41648344869b0b2429e91b9068b52840048b7285db02ec46187d105e20004553853b0dc247b4552412f818e1b84285812f0e2a139417640bb817622f211fc5f90a76129411f431d889a41ba189c63f156d0bc61508345069a0bc4189831c869b0d14150834d05e30cf445f881125a20f24178434d809611341a282a10c561ee418e802d062a22e445e834d074629321a6c8c910fa22fc47b8811251246e46678399183d0d1617e804a867b185489b431d8c2e17e42814313917e20442de92bd29020f2430b85f929aa18cc45f88c9102221f422f948085e316f430a85f90c6622fc408865925a100b61ef8ed7005a0efc85441c18a760702163c7870f610ace37e8111014d0abe30b90ea85430bfc02541c18c2a22143d240b582ea5342037c4431a0500c63068079006202d2025c61500de012c00081c117fa2b6c2a58b40838317f4037804b000206bc54e844316661854919926f24da203c2da853903810a662a089fb0a8509263818eb6826b462c603404b80de012c6d3813521822e4a09ac5fd0886012c6d3806f026a065458b41358ec624bc48685391046227c09a41af888606520d2d18b186101be29d806e826b185c220820d041618cc0758175049101be0d28135053206bc063806f168e1b842fc85bd29ae49a445f894701d6226c37e850b09ca1b2a037c5f900dd06be14c8135035e069431f8ae0853304d40d78001034a2b143938c0284d32b2447d8af68177129405d42498b6a524a0d5c6dd0dc22ce204bc4290bf2092c58880970ea22e3c5c6844726521cfc1e6831506ae1b4c65d82c2834b14ec25285f90c2a18d445e80bb04d2000412582690002012c0d585b5034902ee7d28fa90c4a497ca5380bb21cd08fe30a8635117a3ea4312925f29b6529c05dc5eb017506ae134800101ca04d412485c31c5d06962ac90bb0cf61834214878103ea)) (q (ReplayFast.packedGroup 6 0x152431284b907721286083810b005e05f424c8514877318942a486db214e018c25783b8876310541d88437066f0cdca2a449f89862d12240d1ad1d390fae1de849e877305f489f427788aa13cc09e83b90c0209da1dcc4550f7213cc09e84390c02331445c8c0a87630dd4628437f8c0233121b8c749237e4f1219cc743286d0ace3ae8739003d05ae21b84ba827b04f464180c702d62ee420a908f18ee447c64682ab075a2fb20b5c13d1906031c30e82b302d631dc9d0873082d718740b582b39846105426182fd189905ae30e843708261cc4261887310ea21e46268fa91f4a213442181110416439c9248bed02ea1d0c37e80231fd6319412783b9045a0a04385833901720e7a09ec0c7027a05ac6458423247a23d47d2837117660acc7bd8c4727021204643904f18e10dc609e816b1916108c30e8f7b188e0bf41b8437390aa447c2638c7f0556324a1b8c13d09790dae88f8c26863f10e462a8bf518d6492c7d0831e85b3042c017413d818e05ac16c82fd17d2311c1b58bb305661c0c8f1813d211e31c21b5cbe9188e0b6421787030f721b041bf832285b30c14988830517d2307437087b90762044416c833909410b6637086c106461bf4425884d1f4a235ca6091ed190e14e473942b38c32447c643416b818e0acc17e816a820336d459183fb0322065c11381012409084643088531f4a1c0c8f1825106d6184416c83eb01d60dc40ba821082d7048c0b583a3077a4d3c27283c716f20dcc5ef416b8872137c27c816b082a11644398fa509de0aac65684dc89df30fc9e284ee8a171c0c281c13d195913e6847816b88722e5c381841508b23d444398bbd1f4a1e9c3a1816a89bf048c27242ab88720aaa1b9c44f27e50ace1b984df082a0acc9a78481078e2de2159c2150872116443c87d117122de437086c11ea21c4c1598bbc89bf0dcc164812309bd13be88f8c7a89bb447c628448b8c0214621b9c4dd0916105426186110c323f1488f85d685970b2c1b940cb882a10e422f88750b1e032a26fc229179627d426f44e58c3a10542618a1717b2137e1e380cb8c3a1054300843908be44bc0ef859f10e6032c0a48fa90066083226ec48b082a130c30e88211711122e2458c0089b317340f944d38bfe47ea263cc7f075a2fd2262c099005d12f6996949a82d7153405285c7094a43a4002416582ca05ac017439f8a9a0e7a25dc60329950a461489204895730544108c3e871b1b041c644a19172317a1d8c0cd183908de1d88236893f0f1c5ef4221843e0884434448b904208a4623447b9f5a1cc2121c4450485119e120802e88c7514c16b44618e061c8a21dc6210aa904f648588571212219409e43e98846281a1e4d3c507910f6e439935886a70e941888352870f53045b640c7870e0f6c06383e905f62d121f4c38707b60fa4550804516a22da49ec8b1b089618a47da80eb05d9031e1c383e9154201145a88b690a7e2cdc37080c7164e47b4428833887d30e1c1ed8b6907d20c0459b43f1883648ea1f4c82105fe2d121edc38707b6334c55043db870e2d8c1ed8855042a2d6c3478b4487b70e1c5b48b1b16c60f6c59b8b6305fa2d1472b81fc87b710dc7e043c9a94e4b24873814901ee1d2c1f84005800a37ca1c6c7130a023f921bcc74b08f50dd630e84c284470a3c2268222867b138c35684da866b110c1c642ed818a3524230874085870524324428b8792462a0d2c5d10fad04d609085d129a904362a08ada812f16e430a843f0ea6025c2e88d968123069409a828b002a012c31587b9117217f41bc8091200604320d2c135002a012c37b8c80826b012c00a8135017631d42fe84f6826b0cd4176828b0bfa00546d3844b03ea10a43c08135079a0c5496393290e7e1b341ab82c3204104d61bc88bd1f4a1d8c45f88110b7218540d2833d05f649bc09a43458c1a408a19ac04b002a17f430a85bd0c6622f47d2876318960bfc17d80b124de3082176c01500960bb419a80150b7218541a285d1281a025c5d34335976e4af463a42ed8516005419a85fd15020de445e88bf1f4a20443b182ed17260bec1ba4335802a185402585fd07b50a2e2fe804b002a0cd41458379117a3e9482788bf07d2118c21d843318d9118e37b8c84887723dc40881f50ec6150c219810d1886306418a82f3085600fc0a843e98096005419a828b06f222f47d2904f117e23dc1f48c791faa1d8c60882fb18750fa600a804b066a0a2c1bc88bf102222f47d2843b08c60fa43b182fb189d118e00a8379117e23dc45e8fa50ec6150c1bc88bf0d220de445f88110c2a04d487582fb186110ee1bc88bd1f4a10ec3b182ff189d10ee1bc88bf11ee22f47d283010ec6150c17f8bfc851701446478da719020a2c10a8c4a871b1c0c91743358bfa005419a8a8106f22eec45e88bf1f4a23dc3b18fd517262e1417d838c866b17f430a801500962edc0368335190105fe30a880f102220647d288bf12024924a368634824310f43a68dd6812f413c0bf8096812304840488c62884f10944d9440395e2030c60843e9984a48cc582434595020d121edcbb7066b11142de927f21d6365c1568c75066a318a1e4c15f28a10ece1168e2686f3184c534434d8a7653e2150c53b054211ca19dc08d27f50b96a838c1e85431b848e1415191ee2044990412f852a0c7200ac6f70029) (q (ReplayFast.packedGroup 6 0x6fc13a8e97070a3d920ddc02306e5005e00b80130375071e14581c704e609f470841c79ebe09c470d40cb838e032a145cf711c2e09d47ab42818dba31aa0e3cbf50dba2fb20a0c1c702822fa2132cb8907b62e82050c2650279026e050809b005d09960de83de838f0efc1e28c5e81972fd45f48bdf17da2f6421a84170776134a03ac6d30f76032c19388c71e6a3ddc0e3827b04ca01d470c40cb97ea2fa45ef8cfb17b1008e01180f100460c043dc88b901960c0401140cb80460bf414080cb037a128a065c0cb051621545d9428b81960a040de832708720b5c1458c4c85af117c4398fa523c64f142e793b121722e82065c2810246032c6238c5f1906492c48388111da5032e0de832703fa032c626428b86fe30d2140c0230602008c45b813c84a301043f040f181b61bbc078424f81b61bbc5ee4227813e089a0e9ce5903d10696216938882cf0c6c0b38ea4829b12b422f414187762f7a02bc15f03a6015c1454103814a1362078c60f17b9029e1e6831526a21b0c86d86ab12b900c618a8344805b187491d4023804600b40188da7183900c60188da7005900c69c5802d00620e948a482b324f20f4409d8102806300b46d3803080a71b0402940318046317c1ef803117d1015e0d28808805b015c0118c1d005a029c17f8c0107a61c0c5c4861d088210a43c0924b2866242c486817510ae1f44411820d01d62f2c0a08fe5076a14e460a8447062a329c12792bf05ae0d2499c40a780ae008c60e82ff00ae302c0168023183a2e243c080a717960f040a083d1182a03c424c414197961b046008ecd1ede25ba053c0571802302c5c48c230e06492c483890b10221f445e586c11fca0e3419184ff0a69015e02b8141005a008c5d982ff172e1c0c5bc938d0761015e0a0802d00ae0bfc0118be9037a04f4360860f0f720a9c36986e50646053437e81110a924c6202bc141005a09441e9938d0566055430e80a70c1e10b420f82810a920ee4083810b026e0594017904b00ae0d52140c30f063220c461f8bd90d820ed43a58ecd282e007a053c37505661d2c00f91cd219603ac05342518046311c20f8441271a0da46384141805a008c0a08bb304a20bfc5cb425197422de4360822d078200c41e88bab04a20a049eb883e8283050417f83a58046317c5f4822d00462fa436087b91d6246a478342778aa61734957414182820c1413b8445083e0e9462c836918690e9601887ac828300b4182844707a2107c1d28031028230d21d2cbd90283111430e82890e06492c418943312160c3c0ba885708c500c611683c10d820fb2016c02d1712008c60e8b3705fe3004381940d28f2492ca198c27121a05d441192c901d60502016c02d05fe0e940188b97005a1c0c5bc836b0763140c5d543a5805a00c458d8ba107862e845bc824d08de0ec2018c02d05fe00c42068781074a183c95e861d187e50341448703098e31ea206c44516b62d1420f83698e060a2430e8cad286620c4485836923a10e9695e8375895631da018c02d00620dae18a83cd068900c601682ff005a09341ba802d074a0dac223878108de00c45ef83cb1a2a341a018c61d00610dd601683a506d61874223824d06ea00c6214846f078610643c08d1500621034187883107622f621bacc65104230d21b5c445088e0dac1448703249650cc483890b02ea05ec42b8c6905ae5074126824f061e0dd21d2c61d088a111c5a2841f049a0a2438194330f5620c40ba890b061e215c16b824f06eb11bc1cb436ba81a314213bc46f049900b69c58023005a2d8a011c2770f0210540118c2306d60e9460a837503ea114459b8f9710e63e94a13445188a249d4613939d05550e961b582770046308c307800306eb0dac13b80231846105422a878117120dd49c58c0a86eb0dd459b84830ade309a1bac61d086e117443988751f4a204408884de86d709dc0118c230c1e105422a8c01092230541ba836b0902302a1b5cc01074a223415588731f4a478c2e7836b27622cda24cc597184d12460118c0104ee308c307820f06eb10541ba8b8882a711442b7815289030a9c031c10f0c52152403141a9821e15243148bdd00c743f403190a683471cfca3941718c1e1cfc0b8849922d9000e10b85490352068c0be811720961244001420f889e043c314820f09d2152429981a90346429c0be806317b90ec60af822d090239da011c0230fee0ec21edc22d16f10ec60de8455005b1ee401642d197720dd462642a7885a26f2152c2a705a20a9219bc4e90979008e0118455027a0cdc10a83b082a718a40a943b1887251544398fa50f0247bc2b78bbc866f008c22a813d0c1e10543c0849f07620f6c88f843928aa21cc26e8439066d13766288d5918f50f6e5a28b5b1ab20f6a1d8c415211e0ec224fcb97087213a426194550c2218644398bbd10a612e401b80eb07710ec624f8b1b0c324eb20a9c1f509d2043c10785490bea054c7ce402380460ec422a813d0f0215ba23dc0eb149d0e1e3c0859680470ec421b861d08f651544398fa91f4a082c0ba87a90e860e1c01184ee88f710dc23d80eb08aa04f427284dc89df51544398fa50e721ea2272c415086e515443988751f4a204426fc5490f561bf487e85cd0bc913765b694c316a1131e7de80eb09d2189425ec4b907710ec61d88455027a12be307878109d2) (ReplayFast.packedGroup 6 0x17f49368635165622f445f80ed1f4a204400d920d07c22cf40ff82010c520c541e68157017241d40f18b47007e052a18dc42506920b7419780ed076217f452b831b117e0c541e69075270a2b821d8c2dd074a0d9e46087cf101a230c3e888430fea22fc0768425270a0d9c18a83cd20ea2f6c2a0800886cf150404b800917a10cbe1978349084a2b1405885fd14ae107c18d88bf062a0f34408907503fe0d9c570432f869210941d288bd117e3e9440885fd24e20e345ff8315079a47bc83a83e1065e300a1d2c5410c6d03be0778c02873f003c01e839e802b2cfc00a8c42873f2b642a08b3f0b7a535c46188c10fea210c3e8880d0f9e00245e9438d89ee2fe218dc4f715ad01ee54a926f1655003e03d8da7001d018e2de8b2c801f01ec007803d00c60c6c6028385821e040406b839e8637110c18f819118b5018e007803d0886185403d8b4b01220c6c63085fb00c50c6e007803d169602443b1890d113e01ec52b831b18b901ee18380ed00f600049f480ba86d317f41b4437f89d2169a03dc07b06ef0b5c076407b801e01ea077c5410ae901ee22180ef00f62a5a077c61501de009c59642998b7a0a621bac6df0d790dce00d8b4e86d315044714355876a47e2181cd55258602e4282400f807a003c1818da704e6447c3ae801f0e920dda181c00f0606112c927914905ae01f2181c44306060a4e07681b38bfa006e3a4801a835328cc1ca41a791ee20442118d5526d21e3405c81570da62722007c00f034e369c23241a7801e00f40d380910c2a369c5b28b5f08463dea0d3c00f007a069c22186150bfa369c5b285490366108c37e87ab120e23dc3c686d31fbe150c59840638c16152403181b303523f7c37e80b9251251d20d3c00f088617f42a481b30dfa069a124d2fb0582410a007c00f012217f4499892f0a762a72059c2931a91003e1a485fd001e22e403e80b30c5207d43c090270aba16d42a28474801f110c2fe824900a216d42dc8571001e2a8a1a4c545047308e433d42d78b6e17f4059403d807a0d2414582d70bfa447c8478191186630b461882f78ea614ec17b434985160b5c59d8091087200f420a81ad066b1bf416941b3821e06ca0e0c5b70e920702193c5b70165089e6da83fb164636ec9028226846b02e411a431f8c2a1c0c3708ff48637183c3c08627021e0cda16bc03d05160b5c18d8273223e0c6218dc04b01220b741388b4285af064416b43198eba0fdc00f42dd8b7a16dc5a142d788aa18ac9c582a78bfa1bdc0848b4684e7113c18a83cf27e1070638181c08423154c08c41cd8c1e1bbc1534197882a17f424585650a0240da0c8c10f164606440cb817d073d06b62fe86151d6e4d5c6ad81cd27a900f61458211087200f4a2a827317ed00f6145821108aa21cc7d28a2b285648340158743185a189c0d6803c85a310cc61b42118422259414582ab88662b82138c2711e790a2e20a855a85031e042a8427388aa000401586130bfa099c3198271917a3e94515426788aa095e2db802a8423115423241ef913e52f20ebc3ad055506fe14481d6837717f420a847e832717f4530416784ae059c0be40758b8a4ada01bc03700461ec412640378376043c01b80750376064c5f482fd00461edc2a48629214e018c79b92bf096a3a1425b80888377064c03a8141006e064c17e8c471766008c1f18c8a832700dc62f8c1d17d2008c3c48c8a827b064c42c406f891e06fc8214037806e01bc17e8c35004631ac03a8603086a05042b2406f80de085401b8c0b186a10d401184bb18d501be1f5806e819710dc816887310ea3ea4106845b041501be01b8ba1086e008c635841708b201bc09e8c0a80df00dc5d08437004607bc6354037877a008c0658411042200dc17e8c5520b221cc7d281bb16e2478c2e793b0806f084410a84110046032c62a905910e6214c7d288751856084401b806f278a03ac9fa42118046032c5e0821105fa0c7a108c023019630ac2088bc100ea07f462a8bf5045a1edc36b856f1ea2324a0dfc4eb0a36522411a41418da63f7a09ec87500ea038e47b80a0819710e4208845d10ea23dc40880750a9213a49618d550da64daa050d1eb1fbd01d6011807501420c0417f8bcb17ea2f7c5f68bd908323dec30e8da716f1028601180a118d6319462f85ff0502038a050c023027a01d405082fd265a2f2c5fa8be917da050420c82708143008c09e80cb00eb008c0df807506020bfc6158c0b1846300420e8f7b0c3a369c5c44075804604f40a0807518d6319462f84170bfe0a04a2f4075827a05040df802300ea0bf49968c2b1846307420e827080eb04f40a081bd00461edc182807504560aec050883904ce21541ea82dd04e64f1a050c13d0282008c3db80a11ef101d609e8141004601d441c8411111a21cc1338855087209cc626821118ed09ce21c8411111a21cc011827318aa084463f426790721044145843909920b4203ac13d0282008c3db80a11ef2028409e81bd0046099c03a428b99162f040fe8c5484e717fc9d841bf80460a6c32a932d037e0bfc139828b18d6319461a8421066a4892145c02305364cb432a822d0f623d3a139ce45234e09348d4846f038d06fe011829b265a195409e87b7037a05047bc83d5037e3d3c1168c6b18ca317c85982718bfe517a0dfd1ad235239147448f8b1c3e))))) (q (q (q (ReplayFast.packedGroup 6 0x19407a88bf11ee02520b9c09116c10356002829908ca18ac3dd80d50b6a52e402581318ab21894252854d014a136c24a813109e2041c29740d58c561eec00684410bfa36240758cb7031902567ea83a0802b18943c0860f066d0016007800d053200145d885fd082a10d44e0845d02ae21d44089361017200545df94cb01aa02545c38141176d005621a845d10f6227c43a889b002a16d42de873f16324c7c5db853b02e644da00ac43508ba21ec44f86370a764b5c5db4005801e003414c8465002a10d431587bb04ee16d41a48559243e105422e8875009608f41f485dd094a15340528004847b2eec29d823c84ef18ac3dd8493031b15cc02540158c561eec5da8423002a04342da816f0ab20294a458baf0a761b74a8385d5090a0b52086c5fd00910056a5c804a801b0434006830104ed00360068c2f05a20034617800f171a10dc0868123140617f420a80150b6e52f48d082ad117e060c408820100f607fa00ac00d04ee18ac61988b7186200542e2800f001a2e3430b818d226d09de006800f171a2fdc2fe8277186e18fc61880c1027230ca13bc00d17ee17f4007800d171a04e4007800d171a005461985c504ee30c48dc826f101d09de1c38014821b00340078b8d15aa04345fb80ed047317f409c410d801a003c5c680150bfa49c440788111f4a22fca5e8c33241a439c19c8c2c816b32f40528157016a07c204cc157013103be29d810c801b005400680ef02970f4c081c16f020504d639481a681df003c00a80ef001a052c2fd813501da04e624b94bc826b003c00a80ef001a052c30b83d3084a17ec0de813513b22b1421185410c6a22f445f8fa9102241d418a8bf9087a1b540d1820c826b1e1c31f8239026a16dc0284135827253dc09a8ada847317ec1c48632829708e40a5823908420f4c2fd854311fe205c44f81ff297a055c5ca85c7197908e655483d3084a17ec94c8b7d01da16dca5e88bf11821f3c83a831516ea0d545c741a380ca0b0c0ff400d801e0054077830b0346185c13b85b5047210dc20b8a5f04160834a83817502de0a9c1e7800c854f06f41088065082e30ec5078457030221d44088648847308e421180c12a0e310a13bc6170bf618cc45f88f70cd60e649618fcb18861b4c3948276853303b418441a38bf604245c840ef802a03bc0d183d3084a18ac3d891a51dae31041da8bda84e701f445c41a386c64e3418c409987a61094105820d02ea03ac0f481d30132027c200915f04fd03be00a800f01de068c13985b72182314a139c363047216dc9c683791879093e30b8fa91ffa18e4106912f0b3e060403d41a3973216dc1b18b9481df003c07781a308ca312462984370365068e2328b9881df005400780ef0c2e068c6248437032508e62db8c4483470d8c00a4159988611cc5fd40ef86c62e6200ac01501de30cc00a8b3b001e50345c64151860203b2077c015167616f4048800f171a11140a885fd01dd054600a8b3b001e2e342de861700022b549378bf6826b14e411c407b807600ca00ac00f002a01ec58882430bfa006c8608b4281df15fc23d8d8880f701ec04885bd01de185c0ac8135088e0c541e68150826b185c2de8123026a17f4a6a86331882038c45f41598122183c127812306d604d20a8c5fd036e18ca09ac6170b7a17f4a6a8633071a282445f841f088a20440ff8201055a36240ac815d006503be0778b99026a052e1808b7c826b1b7c35b854909d202e482140ef8bfa16f430a927f0c662e3c45f8811270a1cfc5be8ce3083e190203dc07b0122092c588850d152901ee03d842501de000407682dd0c26052c09a8a95168e150479e94d3117a22fc3948fa91022471c9b48b3d02ae32aa09ac14b00f603bc00082dd01da10940bd8135062a0f340a88d5f074a2b820a8c8bf1182203483a8ae106762f6a09ac13502f606d456b85410a8a3a42077c42502a2185c13985bd01de17ec6af94d5117e19140d140ef81de2b82139ca95165604e45a3413582f616f409a41a398820e2c5fc415197322c44554829916f901ee0a5938500f6068c16e407b8c2e01ec77c84450c2e22f445f8fa91f4a20446b487a9294e1d0c0ba848717f249c456b414b96222aa42de85410c6e22fc408927106ce2df200ac00f061611940a5804b002a02445a18b471682184c178414b88ca0a9c0a580db085611945c88b3f189216f42fd8d5f29aa22fc61c88f7062a3f2c83a815125861ca41a586d3041f123ca48414b88ca09cc0a5843700da083a139cb91167e2fec1c58c48841f2d1c1ce8b2a82972e645888b7d0bf6129a01ec5f90035003e01e800f0296083c18d8da704e630e42fe8615241a447c4868c45113e16dc317853b0322310a107c00f007a052c107832f185d0d563a68354841f083c197d14904c34fa418c420f8c2a2b641078c430a7a17e4197800104c200aa197c61515b2083c621853d24da2fea107c20f0896493c31587b1270a0c1a107cad90bfa1194624816f25322fec21580ed0e9216dc00d86f906b20a0a0a5c03d001e083c0a5431b9b4e30ba107c20f1b4e0052107cda7167e17f430584f7041e30e20a5c00f02962b542a08b3b0b7a535c46188c10fea210c3e8880d0f9e00245e7414b873e003c0a5804b01222d045a18a950bf214ec30982618b6e09820a5c42503ea0c6c54a86150a82) (ReplayFast.packedGroup 6 0x24d40c58fcb05321ca421e81a7079e2bba095c03902de17f455b8aa7155e18fc21283d315623964202812b117e3cf40dc412b91ee48640d340dd807205bc02f8035042a037421283d31cb20c540958617026a49bc09b41b98b2e014209bc969182d04d630b85fb0c6622fc45e8fa9007205bc21283d31cb20c5409a843d238e0ab40288175282504d647b88111aaa3f2c09a81368257334410a85fd006a00e40b7805f01ba10941e98e59062a2e0206ec5fd0256185c06e926f0c2e18cc45f88f710220c8401c81bd13ce0a649bd8fcb087a30643948e03079e069a095ccd1170503769378c1e80bf04ac02f8267086e105422e88731f52037431c405f80be17f410a8109156d017e689812b08aa18ac10a87610072095c2cb805e82e31ca49a1412b882a04ac2fe90ab042a0d0a095c415258a09c402884550072127410a862b00bf039402f87b51c75018621c819280bf03140618b84806b00e401a836300be16d401a803902e20f4c1d181b90c2e05bc0f58175037e0184153849d15f101862fe803902de07ac0ba862b0ec2165c3da80e51bfe018471d80eb025608220dfc41503bd06e601a803902e20f4c10a81b9176a2e0c31f849d175d06e601c821502e20e8c1e985fd006a18ac3b0841508be21d440885970f6a039497a8dff1c7604ac9ff405f806a00e40b883d30c56094a01ac171006a463c45c4035864200e40b883d300560f3c164862b0f6a1d746ff801f0b6e06f477e8a2f03ca3a5473f814900be164c01a8eeb0b023b0c1b786a521aa096a0d5c315203604bc0b2417180723f242e68038825f07e4097416986a2453a0a8cbc708fa2f1209bc0c5080500e601c832101820bf406ac321018200e431580d505f61d8417987b91a71035601c80bb01d902b631988bd1f5222fc2228eb71b2e4b24a53858f0d8a1a743a785910c460bd405684e6813717ec2118170807300e404d809109f6054406a94bd117e23dc32a862b046a06ac590809b0072024427d815101aa52f445f88f7026e22f47d491c702d20c5419080c1084a0f3417f81be82d32d5c597922516b904de58b8b1d244a2c3a06ac091009603545b38b3516de185c6a0409b81361192082c1ef10f5026e01c836b0642030417f80bb0495020e05d848c80bb107ca1a949680730c8406081b9016e00e42da805d02d2026a02ec1050372154c01c85b500ba04dc45c806e80bb04146ff80390b6a06e419080c10aa602dc09184f31ce2051402e80d9091e05a476f84e309b600bc65494e901061fe201cc1050372048c19080c105923bf401c813f0276135c2608e3b1ce23c1c95a8eea8073041477e81b902a20c84060848f0b863b7c01c813725ad00e66ff803909e6122444587df1102415417f8553024639c40a2805d01b232a404781c503a63c1ca7484bf0ff23bac17490f31e2507161ee81b51dae071474a41d39a72074c13a827b1dae3b0c758825d081105a62ae816884fb0cf427186c30d0a1a0c95741058c561ee419080c105fe06e205bc295020a13b406980b684f351cc1a7948c837306e445c8321018252e413c844d084e0c3213cc0bb00a106e631587b1037211bc1a28315069202ec03e4273996e0bbc2df41ad887206b211acb331faa2daa0e9c27904fa3ac46ff813f139506fe0df9075154506fe408927120ea2ce205dc583017506e69c587b48353107c2fe81fe830b14ec2a08a9c82ff3554a4b8ad282a7000c0a94151864208540604121a38e061c7d488bd239e52f42e8862d0241043630584e9094101c62128070818301a416b800c816b0edc04cce9508de3a3204ac873252901a60028151001a0134007800d000a01a4060810d012a05fc6104095a656014409183d30882185c04c89ef185202542da80b481334cac02885fd07a6110430b80990c6616d40528fc882ff0f4c212841f0bfa185c3818763106250cc483830f02ea204432081d2821b003403482c302fe043402885b50aa604642de8b6e82ff17f40bf91a3009105fe13985fd0ec6012448385b510221cfc11a9496818303040268bb681831094060817f06022e1a0bfc17f030a2efa0bfc10d0b7a1cfc98f8b18818302c4028807d01da2e1c41081bf27ce2eda034c069009a0032034c00502fe0f4c31581a900d1026645f8811117a3ea420f949703fe02e404c4069818200340d785fd0c2e0fbc03481b90afe0a2449785b51f7a14e41be41af893a05fe1a4804a82e305fc0ff40c1800a003400781710181027e04f84c482e305c41e9862b03530d8c2e2816f1f921ec404f83f882e312742b88ab08183003400780c102e2012c31587b1297105c6025860f0f0218942748549002a12e4085810702fa05c401740c1809600040d481af01822e2a0d7c04b035e030455b41af835e061613b8184835f15042ba8b1c835306a42fe81af151d061614481850a850b0e0488b66854f000457f863f15950a6621186171b120ab43199003034509de05c92d6847b05bc2e2937e81ab024458c40bf8c2e02fa067c7030b1100160068299000a035411e84410c2e048c232841508ba21cc43a887b1f522044426889f041a18e489b80f501ee17f403689c126c2052401d81630ff61ff431d87e504362a0c3ac80ce847b185c0918a5b08ca32242119507190215240c6c0950b6a046204ac5fd0882185c1568d890c66)) (q (ReplayFast.packedGroup 6 0x44dca6d88bd1f5209bca53858d183503fe30b8473218203f62db8c8081830374037c0b7003a16d431580fd0f6e52e407f80c1014a123c2a984db02ce01ba07fc211191103062da8211018103f630585b50c561ee4052848f0aa6138c19e81ce819322f47d494a7117e20442fe841f0352525c06480fc81bb007405b85fd0c2e18cc45f8811117a0b24091803501fe037460240ff917e204445e8fa90bfa0b24091841f0352525c01d94a701fb052406c40dd883614d4a5d816102b603667d484450442037205bc01d00d62e0c2fe811d016e2ebc295817e816f02dc5c885fd01a71d8c0698906816f02dc30585b50a9213a4052848f04224b5c1bf833d09b62ed406c86e5036e03fc07e411d80d6007409a806b170617f430a8633117e034e4088277292d00760b8811d0b6a00740f285b5014a123c2a984db25ae12a4069817d0aba06da00ec11d02e2063c20a85b50452299429c81890b6e185c00e84c31895062620a8617037a130c0c441cf8f361b0a0c7c171023a063c0e785b503cb16dc09888df1841073e20a85fd059210dc30b8123037a03ec39889c1038b21cc43a816102b63ea44088639041a4d842c78032831f0b240b8811d0b6a06f43158189031e1edca5c85b7042230a20c7c1bd059206242fe8437006a1e042b785b718120ef413b912e831310542fe860b086e185c09180fb0e622704439887502c2056c7d48811109a18e410693610066087c10d82a482e304740e28189006a01ac0b884110bfa16d40c78b8516fa14ec16786130405063e0f2818980d600d42fe81cf03de06245be818f171506262fe843928aa532c4398189173107be5bf800d1ae22e8a0e7c06b002a16dc5c3840b172a073ca2a41c5823a01ac01a81c502e217f40f2843900d62e1420885b503de080e0988b8683df14ec81c41e5845216d403585b703a704c45db41c5823a07140dfc439037d071603581c508662e2a0e2c7810b6e15bc5c341bf8bfa51540d7c875102206ba045c03500d605c420881bf170a2df429d8435011506fe0359359045221ec44f8f3d03722eda0dbd48b095206c20b3c4a902cd06be13b9360834f17342d841a38da60dfa0c3cb83175e20845c8417f97062ebc06682a082573ea47d280bd8996529a008c12b082a17f421b861726b250bc43989c104023ea47d2822102c2056c05e8639041a1ea42c680f70022158a095c353082a067c095887282e32dfc1148b9c826b2e0c09a8bae82a302e429a4059892a15f48d98058826f15b42cc40e187ae07b2035c0e100d50416175863481c3064488f80e1020a085442a8c75182630f4221831e820b03840c88105042a215400785fd026e16dc6d3841b0506303c61c91ef019a0a2448388471022080c195832506e104de6d38c6c820b0854a61800e81c3447c070861511e608540078da7183604146224121a4f600aa082c28907e10306a038c72806b0c8401a80c080f711040d940358072048411e81d30bfa00d403d821502122efc0828b7a8243074c01a841500f608541c985fd02122eb201ac07b042a00d417f8b83083e04845da863f175e06bc5d885b706e9048631581c480f70c8401c81a7024201ec9c683cf026e0b240f24105820a0a3209bc5fd082a10dc30b8321007205bc0de81370c6616d49a1872902a21e2c0b881ef11e90546a5e8c28826f17f420a88bd117e23247d4881110fa18e40a8930b078e2f3203dc121064200e416481bd01f604841908039006a074c20a843705fe048c30b82c9037a17f403d81bf026e18e42da817102a310dc30b81a304a904de30b8ef9119221f414681508243069c01c803505fe048418a938d079e11342fe813702fe061c2a18a4d11e905fe01c8121062a0f3c22681b6826f17f409b4121834e00d417f8617024217f40e9817f0c6a18cc0c385390b6a18fc08c94bd1901074e31581c50069069e1908039006a048c16481bd06c608f40d381e503a507be0d18a2882e300e40b78811103221d4480930b24360e8c0b841e5837a03ea0e9c415086e185c2fe81bf0c7201ec30b8437135a060643988751022068a03dc617086e06fc10686390bfa305c4fe8bcd075a0604897807b1381069e01c803505fe0d8c30b816f034e074c210854311ea23fc40b8321007217f430b8fa9037a111410581a39f52083411081a283a711cca468c84834f185c60f842305ca069a0c3d4bd191105fe45f817f11ee150c644818718e5048660781211835071617f938a837f3ea4439841504aa11f460b41b98b8a04c20d3d48d183105fe30b88bd117e3ea447b8639041610f46398fd5181d058e0f981e90b6a4c1209bc139183504d629d8ca2825717f46898437049e087c1b640fb9a2617f421b861728aa270443988751f52204431c820d292e01940a480c9017a058c07d87e70ff5047630a80608083068ca534035807200d4020816f11724ca439f919b231e0d6a06ed4a700664b22020c041006a00e42db805102aa017e0518259022e047465b80e48083037402f8035042a0c8401c81bd0bfa05bc09586170c6622fc4088135084a0f4c72c8315026e25445698af702fe06a421e80bd01920ab46c4818100824f3209bc321007205bc21283d31cb20c542fe86170c6622fc47b81bd0a8617f45648923087a0a6209ac5fd0c2e18cc45f88f710220c8401c81bd15fe) (q (ReplayFast.packedGroup 6 0xe40258091021a2d34a618b66821b020c22280050072012c04885f906e617e404184110699041e5af803d0261020e08382ff000a020c0488b170bf2012c58c82430035041e0028083012200e45898b150096530c58c4101809602445a1804d020d03065a1856b168d020e002804b0122215404140bf8c5621543dc83d903321d247be40b7a26e2e72002c01105fa001203bc41b117e3ec4464403386660a12002c01106020014019800d047201a405f81b918b900ce002844500ee00cc00880c1009a05642fe80b68183430462240338836185c0de812308d60ef40b3887310ea077c408803280ef08e4002c0110182003403b82d7000901de03b828b173503060608431020210e46da810c8183040400880c1070a04365c88bb5021a3f8a060c1010bfa0ef489780b90a9a089c0604101820210e42218283211e2e42080c0110c561ee469e841b0366153406b81710c2a130c0268bae81af040406b8226818306e42fe80c117220c9c5d840c1883617f421c93a901822efa0b8c1b91729059e30b843702cd00ce7d28fa90bfa106c29a94bb044202ac01d815b079200ca0b3c3bd2379058e06782d882b3036c96b4153879e06aa09ac19102a504c60258172814f1094053411d830a031a083c04b0585041601f82b681cf07dc11140d1801a30d2034c32100d1033e0688290812306f4048407785fa003a00ec6130ed9004600e80770bfa01ac01a8011019e1114860801b023a3022067c03516fe2e141968aa68023004400e80770bfa033c2e6813105fe04e4610804d17fd033e008801d00ee17f403585cd02622e1c17f8b8503822df203bc07701ce033c1a4805080df14e431a88bf102223dc03740e780ee17f4305806b002200743c084290e76165c067807d170e02c43cf90090a82123c2e68545088a1cdc372821907ce528c07340cf80d617f400e8035297a22f445f8fa5102253045bf82770a690076067801d0c2e009c07ec5fd088a430407f40cf802201dc052801d0bfa173430b8131088a03f400d83d11936007c23983e480ef02942e68553091e09f2037c30307d1016e2a180cf01b90076035805b003a18540138ab7026a041202dc06b002200742e6803500b6185421485cd08e6009c5558aa5156208b40b183c10e761b0c355806f0162523403b81db1d3901be3a4916080b3009c554401d80d600d431580a50b9a041c3d8806f00b23ac4116801d042205c202cc245215a46b402c4107802201ac01a84290c1a0564915816702e208b408341718c2a11cc5bb4167847e2e72037c06f04222e8a0b1c6c102c501fe03f903082c708b492a8f4c82b302942e681498e76123c2a986c6823b02c41968c20821b3fbc3b1410783aa3ac207ec5fd0c2e058c0f8815702ea438c0d440cf825623d2060c6130b6e0ffa00ecba3045a2dea008c01100d60074060811d0222061c30b80eb02b211042fe8d890b6a0f9c29d80fc8183033c2fe801d002203ac08686170182041c1b48aff026b53dc29c824681830304008410d80d6004400e80eb17060da40608aae819f17f400e801101d601ac0678b830182041e56585410a0d033e00880eb06d21e042cb85fd003a01ac30a80cf018204e401540cf81d62abc08880cf172103062a48107021604340d8848f0b9a1574809408b8b9a07c200ec01101d6105400e86171f5d0076035801d002203ac01a808b01822e145bf8aa7018a1d0429e8f9a818301ac00e808b0bfa004401a8135102221d407580c0826b48cc97a40c18a120302082c313156103065558b9d0a7a274a045c06b003a06fc4b28aa6803b004400e861701d610dc10685fd2342105430b83f4803b007420a85fd002201ac088808b170a2df429d82cf0c2606e45c3408b80d6004400e81110bfa4d6443a887b1022227c8dc808b0b6a52f40e9401d882a00440358111003a156c5be401d8bfa10e4a2a89c110ea055c40893610172069a008c06b006a007400885fd018204d45c18acb1832301430b853d020904d6035801d002203040728035026a185c0a480c324da388c29e8e1518b6028c5f282450765052630b85fd0316203c4088fa5117e18d431985390b6a53041c8802a826b00d45cd8aaf065a2eba08ec035023a2e0c5658c19180a185c40d8740823b047430b802708e62be208ec5fd02fe2abc4508819246502f6483881d117e02f431940c18bfa0044035801d006a03045c18acb180a185c20d85410c6a22fc40882770401030600e80c10c2e009c22285fd196e03fe00d80b081830044035801d155e4a640138bb50c261e04060401180d600d40088d1301fe024c5c2832d16fd03fe21c84150bfa06bc22e401181fe007401a8011158e03ee30b8415098610dc2fe89c108ba05840ad887310ea0364a474011837a03ec21b8617082a17f485589c108ba00440e240fb8c2e105426180fa81ff01ac00e8035155603fc2ca92f481ff01ac0df8aa68183165c01540b7888a006c0dc8c8080df2dfc5ce863f1745007603780c1016e007409180ff023a30640268bfa823b16d430b847301fb04c407e40ff8bfa012406e8bfa80df01bc27980c1016e007409180ff0c2e17f431988bf102200d44f38c0517f614d4a5d84410076362415680f504a103fe09180b701bb185c2fe863300920322060c0dd016e007406085b50bfa185c07f8c190a76) (ReplayFast.packedGroup 6 0x203c0a8403b8b7a00142db809b0105009600085b700b200aa010c001003716dc00740018002003417f85fd0c2a18cc45f8811248a006c000927f000a2d540cc86588037000400682ff001a0b2400081230c2a17f420d8633117a22fc4088535297605840ad80d9248a232443e8005003602fc4b68b610266196200dc50916290006000801b004218542fe8633117e204447b92451ff218542fe8633117a3e945518b5d24de413c0768b388043003400882fb001e15ac0078f3d117a3e9482788c910fa1424639401b8002006c01085fd004a17f400686150c6622fc40892450a6a2a8c06182fb1671009630a85848043007400dc615003601842fe86150c6622fc408924511ee000420d800d16ca2a6c09886bd025a3f2c0768733015a08540c4401b801e530c007856b0002003c79e88bd1f4a0034a60934b1769000630a801b007600042fe8633117a22fc7d28811248a0094937807b00e5000600880010eba0084007403b8036185401d85fd0c6622f445f88c91f4a204443e924500b649bc19680690262067c597406981da413c0248b5680b72a6c0cf8a9880770044007803b0bfa3cf445e88bf1f4a2044827804900d205c201dc00f0c2a17f431988bd1f4a413c5158aee8037185403b801b0bfa106c31988bf1022491429a94bb0076055c0ad805b065a1854937842900f62ccc2a0806b291a2cd2035c6150e92024c035405b8c2a18cc45e800d0592036402d8a8e813b18543a4809383ea1e040068217023e18a40ba8263204e14e42ab813680f70bec006401b80ee185403d85fd0c6622fc464881110fa4914049801b0261024e2fe86150c6622fc4089245119221f45499359153501ee03b8615009202442fe8633117e204403d896502b101ee04886150bfa18cc464887d0a122a6a03bc00d00220bec2fe800f1e7a22f43158077065a1ee40088049001a0a3c217844d0c1a1e7c80487370ac2097c14f934b00d22eba03bc011001a003c79e88bd051e10bc226860d0c561ee43cf90090e6e158412f829f298600349a58aae803b0074006401b8872515400d845c80d713d40b3405b842a0032026cbaf290e398c14e403d8272003a00ec2fb0021006e2088b2c802b0d245b7400f80220014076400d801a007430a8015012201346d3800f0692006c076802717fd006e006803d0029003e006804d1b4e0054048801b001d013600a8091003a0034007834914fa016c62240158c2a003400e800f002a369c03b806b01da000403d804d0a8217f431a88bd1f4a413c59e8225018101ee00680151b4e007430a807700d60004130406b80d6062a03bc00d1b4e112c314801d001e2a5403b93e91572084c56b83a705b5005600a800d02460164015800f298601ec006801d01260124134800e812701ac5958093167d01ee2fe807a80d31854034407b8246185400e800d001e03bc31a88bf102201a40b94015803a003400a807b05562b6203dc00f000a020c1698b3f0dfa040200ac01d001a003c00a80bb01f9005600e800d00ee0014041810f002a2d0a03bc01d021a2a5201eca7d001d007600e8615001a43ac007401d8ae20074221800d1b4e17f403b803d069203fa01ec443007901de00e800d1b4e061a00ec5710039012631588b6803b0034007801d009201ec03b80bf05a61bf4539809b86922d8203bc00d001e0074024807b0bf6110c30a8a9b00ee0afa03dc4430c2a020c54e81971535012600e800d009201ec30a800d001e1044261407b801e2a6c5b280bf021e00545b040498886020c01ec04b007a02c200ec443000a0a4c008401b94fa0612006c01d000a006c024800d0dd22c42024c09d0091016e34a887510224912024c01b003a020c00285fd064e0d2458c401b803a006c024805b055e003202dc0050bf6020c09183491686016c05e80e31655012600d800d0c2e43ac00d801d000a2d1c00285fd001a020c091854901e20d245958b43017a204406e94bb0a6a16d423c401b803a01ec00d85fb0e06026c02481c32865006e0418549069217ec220801b010600140918977031901ee00e807b0bfa11040ca407b80f6001406990c116dd034e2fe8083000a12bc07880d31669062658a8a7d1735061e1bb8010817b185c05e40fda9862b6202cc349009500f6048803d15390136048800d065a2d0200ec615003a03b402680fd0ae201645be401d830e013407e801d03122c4453e800c8313068c1ca401d830e01342a080fd031217f4499800d003a2e620c4c0110dde0dfa0c3c04d01fa15c4006832d172501a621c8972809b03f430a8aa9009a478c558890d113e061c555803500d24e144c18ab6830f185407e8aa923c6241c408818701da00449228a8e830f03f416b8aa881fb17f40c480ed01fa15040c386170c6a22fc4088011001a49140c5c0271655062628680fc830f4f6407e4185869202c2097c42b079e04bc0a9831503c6406c233417f80da2cb205bcb9d0a5a02da0bec1bb156d05ce20d8f1e82e31d04636416780222c3a0acc74116bd012e0258001002104c6008926f166100762fd801c821b03b400840d581aa2a5a083c7810c1e04d205fc3211b4e160c00280be820329cc5a340bb90aa02ea041c10705fe00140808083000a012c09c874909ea16dc1c191cd0a72126c075801f11c214c2083c005010602442228107000a)))) (q (q (ReplayFast.packedGroup 6 0x362082c0d90092051c01184370462025a081c30b00461eea06bc7b71bfe29ec75840cfa6d2047a020c907121a473440888230081002600480cb8206008204fc61b0195022602c8061009a10dc245408180720e6407740178dba00f2004c02105fa0f3c004854d27650026011830100421eec00b81e703c22c8c04081b9079e059400480888103008400b854d03c2079c15c8241028a0c5c0b1401780460c0401087bb079e0bf40dc80cf013e07740ed92370a9a035c00b81650102042c0b1827f03ee04a43dd800908a60412004c75f00123d4c7b4826d1c41020601183010f76008421580cf028a0ae4044818b0d0e1a1426d835d010209fa0b2c06d00c2016c11b8058813f00840678165013e050c9304165821604ec0b2409f8042033c0c38317013d061e01080cf0312062c343818709b5062e361905d263106262708187895205960b281ea823f288408f4185885a0c543c887b9079a4b62000c001267d008e0008022818f000406341818002220a0bfc00119a905f6000838e800f0004003417380024cb20b8c0012461059e0008cee82b7000472b4159800216b20a8c001261d052600088a2828f000458d413980022cda09bc001129104d60008af48267000456f413180023002097c001172d04b60008b448257000462a411f8002324208ec00115f904660008b02821b000461f410980023162083c00118ed04060008c7081ff000463f40fd8002309a07dc001190d03c60008c9281df00045dc40ed80022eaa073c0011741038e0008bb281bb000455a40d980022d8a06ac0011915034e0008c828193000460540c18002319205fc00115d502f60008b508177000463440b78002317a056c00118d502a6000897c813b00045b6409b80022d6a04bc00116e1024e0008ad08123000460a4083800230aa03dc001171101de0008c2280e7000460e406f80022c9a036c00117e101ae0008bde80d300045ec406380022f2a030c00116f1016e0008be280b300045f4405780022fd2026c00117d9012e0008ac280930004550404580022c2a01ec001189900ee0008c46807300045e04037887214da01ac3c300ad009e00082b2804b10dc3018415261606040ef4021800200da00ec00104c9006e0008aeb077a2bf200ac0010ad100460008044801f0eac166400d8002334a004c0010e710016000824c8007153c47488eb1f4a217491087a88003003410a80090bf604240088001006a00e400682fb000a000c00485fb001e2abc01d8ba48023002400080390bf600f2004c001006a00e400682fb0c56001400786130006002400881cd175a2ed421f817c8023000401c80030bfa003c3098011087206ec0008039000a000c008800f155a0bdc5584011800200e40078005006a003417d804d155d002600080390472003a001c00d000200d4147803905f610ac31580030f6e34e469d831c80071e04073812e800300240088da70036108c00a80110012020c000800d05a61bf40d6860b0692000c62e809718ad005600a801b801200446d3801b002200240418001003a318420a83350359007600880090106041c006401b802200240028001001a02ec3338b4e8023004400682ff001100560008009000a10cc5a540118002002430a8083001a004400a8b9b087210540d686fd02221b6c0c985b9173d00562fe8009010600040368a8106923172008c0010012001430a8083024600345a58b1305fa10e40bf945501ba152443985b502563e942078b4e801300440048015025a18542fd80010a824a6431a82a3180e22fc369881111ee4da46aa8fcb02ae02e4394820e802301ec0084015802a0044004800101aa024403d8ac70dbe09dc35b4015803a004600485fb00020034008861508460054096804b0152018407680590c661af445f88f71f9619dc056821512ca0622008c009002204b400786130bf600042a089650c6a316c45f881111ee4da47e581570e524be2008c0090846003c309800115ca0d94a838539048e2b9a004c001001a004430a800915da009c17d8c0c8013185400d800100420094004802700c5002600d8021004a18542fe8001001a0b249378633165a230c46085410fea210c3e8880d0f9e00245e1402580f60042010c0110852185400d85fd0002003406a809109ee16f4571863305f60084555809d2876009200dc01d00230004008801b002a012c054806101da01242dc8b528037006c008c0010022185400a926f00960184024805a80c32594602404b812225945a540158002035437b8ae4802300040078f3d117a3e9482780150096004402dc96518c1004600786130022003402484072696000405b8b9a80970004007861300c22b92012c0b124de3022010c001001a0b240648ac6802b315c4b28ae2800300540108083000216d410840158042009400085bd0106001400a85fd000a020c05d804b1639016630a85b50c1617f4247806f0231012e095805925ad009600085bd0042020c1a48021010600140008553001a00942db82fd2346183c21485b5029248ac5928111028d008601080010b6e1854076805b0c2a03b41a4804a80b702c401391a280970244025811d016249b459a403b887e1d4c2a0942c804b00ec01280830c1e1e0400080830b6e0d242fe8439198a020c0028123001a03ec09a8b188077009401d800080b3) (q (ReplayFast.packedGroup 6 0x55c1a587f900b2015ca56803e808f007c180815b00461eec05c80db05620ae476b80230f760f7442a80890ff234e43b085a280874afca5b84e0807f105c9ba401f803e172c00440318afa0cf47b084e2803f007c3028008803f0d7c004401d88724972009c0230caa1edc0b98f0c8017002c009818080330854073401380d2002c00c82ff05f6007400f806f002600c4008806a8063018c061805b0756009c03b8e2a8027001c17d80630f0211b400c801305fe01540358419042a0184018880f1f4a021487382e905ce013a018c0c303f6055c03a806d2982243441194a702ea17340f6401f807e00c42248019000e11b43c0804700260bfc17d8043003e1d0c3a4943700f9007e00f91010d561b0c341939a809f1d0c3a4807d0342520a021c0070d8203a48588d2719ca017c00f874900f900c6021803f00320bec1e080310179010e01f80070f02006400982fb008604e4360804f0d820bec09c846d0032004c17f946503aa02f405383151aee405c700404f818638fc724822d014e02f2021c0430026006402780a311ce37bc71582e7024a397a027c007089200642368781008e045c0178259033a022a023c1f707fa339409e404380320bfc17d94bf21ea001c17f82fb01ca183c3c0846d0032004c224807f008e037c0fc829509da010c26a84cf0a2643dc68e40438116010c473404781ca013c02381e903e6134447390f705be4b4c021407f8026006417380af067d00fe00c801305f600fa03bc34901c900fe0038011007e0f0406481d5076a042201fce9d007e08b49d78108807f4ebc048401d80d2002c00c801305f606f401f807702ce01fc0088e9d0192024440f801c80ff06f403b816700223a741168109257a007610a801c80ef018c02d83b70022009c95e806b00c2057c06181131cee013c715403f837a01a4005801900260bfc17d803f00ee01fc035806300c20f0c0af80c31cee38ac027909d214a45da03fc007011a0f2c74e8def003a1b0493d8ecd00fa135c7e340778f0201fc04681bd079637bca3286c11c563b3406180c509aa133c03b860f209501fe03580630786030ca068d151c56512c036403f80320bec018400b80d20bfc025800b007e01fc1e5804880ff002c17f80190026012c03f84290f0201541e080be807f01a400582ff05f6024c02580190026011401f846d019a54ac3c483cb017e015402440cd809601fe1da8134807f006422492390009002e005803f08da001201fc2ff05f6024c025800b017e061403f801900260bfc17d80930096002c05f822d1e5e11242388093009608b43c8925525d61a0c36194730d563ccc03e400b85fe012c03f8019002610940058049019a078c1ad8729021a1b04a72879102fe00fc8808f0a821b0064a4e40cd85fe002c0b7804880170bec009801900fe1094086800b0199043620287810f0a35eca448356819b0064009842506b61ca417f81e3026a012c36091f1042a187406e400b884a0bfc025807f00160bec00c80130892033499a835704660c3c09a817f087e085406e81792102439a066c04b001605a414b873f29123b3a03fc2ff05f61b4c1bf816280ab054c0f1403f826a05fc8f88f750c3a1d749c080dc80330bfc17d846f08d2001c04980190da6058c36f87a10089006617f82fb08de001c02584690892002c00c80050682438445c94891e190066237800505fe0bec237800701260f3409a8019008a3f5447a8fa5042a47f406e401985fe11bc003804b0d820bec04984690f3a1e7c307811901ca4bac0668e5080270bfc17d8449007e04342378469233a001c02580550016047c91a868d24860d1c00982e105c60a5c00c807e823f024c741822b29b205b402240558da60152086c2fb021a48d48d9812f000e11b408f939b045e05ca08fc12f000e0bec08690ad246a11b48d68e45023e061c0618e32830f48d46958e45235a46a401f80630272071c0f4938705be010a097c2fb021a46cc91a82ff00aa04ba0c2c7890089015604981630dbe01142148054825f043417f80bf00960bec8d98e45235a46a491a803f038e4e1c16f812f1ef23a241988f90825f34ac236811f008607a4024410d825e0bfc008804505f6024c0868e83045605b636f92c311fa213c15490af01724bc408c412fa652043621282fb1d0608ac17f84490da60b149218471042a04343ca81850022012c04980dd02fe439c483890b109a1f4485791ed267a0462086c01105f60594346851107e60bfc36994310caa08549218013007e012c02280dd00164b0c03f823311ea03ac09a8fa9040e09cc058407f889214440b283f305f208cc876406980d201fc6d3812e80ff01a403f80230f6101fe034802302560c04098802100e204349b88fd480d304cc0038133002211bc0c581870262034403f80690782106c09985cd031a07ca03fc46f031605b40688069078211bc0c58069031e1734045807f21624d8c95f832880ff145c03f88e6831f11bc068841b030e04c4099818d810e063401e8069031e13a4124418f89aa52fa0c6c53f1a89062e0998069025a023400880d102be0efc0c4ce771bde1e3c95c418785360c1a0b2c6530cb9058e666917302321b84049411f88de047a094c12d0b1204e208fcecf1bf2072473d401b823e003400d411f823e00441e3804a823f003408e410ba7d2) (ReplayFast.packedGroup 6 0x1ea01cc05701fe00e40ec8096806f278401b83d1014a00340024037801e0294002400f8246003a009c0970026015a016c30500020c2a00ec07d005649440284007800e001200cc01d0032110c005401d802200b40568019003a039c01d80bb0b76002c008803b017647bc48587d112123ffc3a486190e0600dc060853f1fca01aa01bc6290f02112c0fa860f09d217d42ab88cc805b004400e80e70846180c01680d10e4e030401d80bb278a241c47b81a30f1900b60338018803b00cc00cc011016e007421a84370032034200ec011016e02149c7845d018221cc7d4801d01ce51a41a480ba803b00440428123016e10e422e803b042a21cc01593cf01a1000e1e185bb0e92186400140098012003c00587030016002400293d905f60f4401b801d1da23dbca5f401d803a00b402780e6803b4fa400e4037806e452401393e9006f0024002806100674f64005402d801200960088004803b4524013400f8102009c00e80ed000a0044073841b001a003c4078741069203ba007c00f00150076002801ba7b2002c0064005826e007406e8025026a0014190801b0c06108c0bf91fd257a010200dc02d0066001600d802d0009009600d802d004a0012019c8b90089009600d802d00e1006e00e80dd004a02c400d811d0e920532012c11d082a007406e8437003604dc30e845f029a4d5c0ef887310ea1d143a38fa910224b240328033008a4ea42598231006e00949b486c50e5a02ac0bb815d08ed00ce00e80dd0036047420a861d03be05d40a68743005a22e405f8625218a010c024402d8f72002c00e80dd005a02fc22081370c3a478c3818909121a472ca1988410f9e208c07b80f5008e37143a4818300a6058431d87d9011e012c1e086c100660152029c61d23c6241c408841b03fe07ec30080b925ae0462023c1750cf602c2016c01d01ba00b409a8315079a0b2422387b10e060deca19884d02ea0e5c1cd86b92652022c84f8d2e805b007406e836100160b1c022817f257a1874a0391e3239a0124058890910ca011c21e841b06220eac165802c808f0d8c05f401d80a6011c08e8415003601fc00e87490241014e023811d082a006c0414047808e04d4044805f008e04d404880bf0786110c93d80b100a6012a048c07f03ea002c8f18907109a01a4045c3cd084a0c543c0932911721cfc1198357050e0ad4049841f0349011e023800a81134fa40244087882e108403940858836105405b4083823a05fc00e807f8c3201fa040c03b004d01fe01d80b080ef06f40af852280eb02340c4406d88de001a034c7b100e1019e164800a80ab1b041e08778809f0f04030404d809a0f0c1e0806e809b01ac1e580bc802b015c031863f0099004e06a801301e2013c01c84370029013e00b804e802b37147d48094802700ec01c80d5078a015400a804505fa004c06a808308260f1402780170072333c4398fa5151a03c4312854909d2019c08894710a65019e06a805583fa04aa027c015008900ee01d80750692002c026850b24f6041a01fc46f1c5500ee027812309e6019c07280c5007e13cc063804f000e015410a927b00760244064813107521764715846f00e500ee4108229001600ea033c06700d203ac0364075801a013a036c2ed009d01a6027862727fa0032033d27b009e0154062862700ce0bec08480d1195a242c3fa80b280cf0154084803f09e6031c0278215016e05441d7404f80aa0084027404382be0eec021405f842a04ca02ac0170022013e10a927b026604d4023c50b0095010e2cf86010692046201fc5c524ee045408d81b124f600fc0cd914901c100fe01f819b24ee08ec0f5403fa4ee055408a8258803f03140264017843a000600085c90086005c0108315004600fc00f82fd0602040c0ad87611a723b5c2a6804f008e0e0441582bd028a52dc06b404786020bf408180430002048c3fc8ec3024e153415c82bb1e0e3bd471d8f0d097e14040a48eea8087000417e83010246050c09f813b04d6040c77a8ec31c7613042668eeb1dbe13f40a440178086007c180801680871724000403f8002172400f830110aa005e1ee802302e24e9a000c03f0286421401f813b027e050c043801f05fa0c0414d81230046010c000820510aa2c8c0b893010f6e05d400b8e3b1d863bd4738845f00ce0564055887510ee03e420b88f7101a1fa49dd81d10fc612c200bd30100760164949810080030c0401182fd009e011c01d812b0002180c2b286d31fbe005a027c30100460bf402c80570002180c2b286d30dba3f7c0264047860200fc011804701aa038c2118603009e034c36e8460809f0c0401180d50c06108c021834901f61c7c40e88f723d23f7a023c03f00860bf41e28001008e013c1a4802301e20504259404fa52a21d447b881110e63e941e280230276050c04080cf02ae013ca388530809f0bf4000802300aa180c0274055894a03c2027ccc90e5212dc2be40478046011c1e29295082a21d454688f70101011e011929510e621d47d488f70e3e028401c4043804604ec00f82fd06020a6c09180c7012e02a406c812d00de32dc04e8043013e051a021c023012e105c42a81d7013500fe2a6803f210a008201fc42b0a9a007c17e8301024647dc01187bb02b6011c0a280eb021e010c6ff8efd1dae00fc73f81cb028e04143b391cc807f))) (q (ReplayFast.packedGroup 4 0x4c0028023004a013400f808d00da0622017c0c702721bbc0c0402d805600ec00a402b805a004c002844f003249ec01586190b761d240a78034805b042c009802524f600ac9f494c30179008e0af801880030004002402180f6008436986e106fe03ba010c07b0186002c144841f00ba173c51a40178002389400540158026005c00a8e53000a00cc0a34017818e181c009807d002a1ebc0638749002e4734873890719fa031c075901f0dfa2ca436081a30645005ea7887af018e2a3c58e899d25323e9458791ef05f6090a00ac013018e005404e84e9002e1e043078619004207d422582150c5204b47da94211fba1c0c0758115005e0a040944021813a18640ba8147088a42f4a604017802a060400240158c4242d406340138876000601080230002005c00a800b0082004c0b7803700461eec01c85cd091e154c0184013805a1eec009803904f2010c7868165118e4ab2021c0870dbe01cc07e8139268e01ea020c023002a002c3dd80cb02b63b5a016c06300ae01640b58060802b0b2401680210296005201cc173293100561648039005a005c020802d00720052020c17d036a01040b38098808306d40be805b016a01ba01cc02d0042008c03440158016005c2218023000200e42118703002e008c1a4801502e6180c391878d245e) (q (ReplayFast.packedGroup 3 0xe2e48001800200340038009001e000c0024007800e003400a803b0036051a003c00d000e004400580270006004a003c1bd02460814003800b00fa05ec0088019009a06f404c8017005201da005c123004a00ec005800d002700641e181bd0246008c00b807500c1002e00881bd0032048c00387b9009a0074274800b040a0b2407982ed0025007609180070f621ee403c8d15002f11bc003401381de4f6401e400580164f640104003a7d2005c009802b000a0604214860d0f461ca401680190046106c93d80030039005e00f80170055007e00980250056001414d8009005e01340038cc1003e0b0401f401f8056) (ReplayFast.packedGroup 0 0x28003299a0002002c6050001)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36401 : (runProg 6 (evenMask 217) (s36401,get4 s36401 0) p36401).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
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
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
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
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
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
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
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
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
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
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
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
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3923 := (m.poolC true [25] [16, 32] 1 0 (by decide))
  have Z3938 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4097 := (m.poolC true [11, 42] [16] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4373 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4385 := (m.poolC true [22, 37] [16] 0 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4397 := (m.poolC true [22, 42] [16] 0 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4685 := (m.poolC true [42, 61] [16] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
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
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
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
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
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
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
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
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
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
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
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
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  intro h14 h16 h56 h60 h63 h64 h80 h84 h88 h100 h103 h106 h120 h124 h127
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u78 := (R u14 Z671 14)
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u36 := (R u100 Z1818 100)
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s36401 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3422,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R u14 (R Z695 u13 13) 14) u16 16),Z4364,(R (R u14 (R Z695 u13 13) 14) u16 16),(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,⟨(R u93 Z1493 93),Z5426,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 (R u14 Z2338 14) 45),Z6793,(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩⟩,⟨⟨(R u65 Z129 65),Z3632,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1011 u24 24),Z4676,(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5719,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2532 49),Z7205,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R Z326 u39 39),Z3879,(R Z326 u39 39),(R Z326 u39 39)⟩,⟨(R u88 Z1241 88),Z4870,(R u88 Z1241 88),(R u88 Z1241 88)⟩,⟨Z1940,(R (R Z6234 u16 16) u80 80),Z1940,Z1940⟩,⟨(R u63 (R u56 Z2792 56) 63),(R (R Z7475 u16 16) u80 80),(R u63 (R u56 Z2792 56) 63),(R u63 (R u56 Z2792 56) 63)⟩⟩,⟨⟨Z524,Z4104,Z524,Z524⟩,⟨Z1391,Z5210,Z1391,Z1391⟩,⟨(R u106 Z2188 106),Z6524,(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z7747 u64 64),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3464,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4416,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u29 Z1509 29),Z5475,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R Z6883 u64 64),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩⟩,⟨⟨(R u100 Z180 100),Z3679,(R u100 Z180 100),(R u100 Z180 100)⟩,⟨Z1112,Z4746,Z1112,Z1112⟩,⟨(R (R Z1788 u36 36) u39 39),Z5986,(R (R Z1788 u36 36) u39 39),(R (R Z1788 u36 36) u39 39)⟩,⟨(R u49 Z2588 49),(R (R Z7402 u16 16) u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z347,(R Z3988 u84 84),Z347,Z347⟩,⟨Z1307,(R Z4939 u84 84),Z1307,Z1307⟩,⟨(R u103 Z2009 103),(R (R Z6318 u16 16) u80 80),(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R u113 Z2921 113),Z7494,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z548,Z4219,Z548,Z548⟩,⟨Z1412,Z5242,Z1412,Z1412⟩,⟨Z2222,Z6596,Z2222,Z2222⟩,Z3208⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3510,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z926,Z4470,Z926,Z926⟩,⟨(R u29 Z1567 29),Z5530,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨Z2472,Z6949,Z2472,Z2472⟩⟩,⟨⟨(R u14 Z258 14),Z3760,(R u14 Z258 14),(R u14 Z258 14)⟩,⟨(R u88 Z1137 88),(R Z4793 u84 84),(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨(R u100 Z1853 100),Z6036,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R u60 (R u56 Z2646 56) 60),(R (R Z7421 u16 16) u80 80),(R u60 (R u56 Z2646 56) 60),(R u60 (R u56 Z2646 56) 60)⟩⟩,⟨⟨(R u88 Z395 88),Z4025,(R u88 Z395 88),(R u88 Z395 88)⟩,⟨Z1337,Z4970,Z1337,Z1337⟩,⟨(R u56 Z2050 56),Z6358,(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨(R Z2994 u124 124),Z7537,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z568,(R Z4268 u84 84),Z568,Z568⟩,⟨(R u60 Z1428 60),Z5305,(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u106 Z2269 106),Z6648,(R u106 Z2269 106),(R u106 Z2269 106)⟩,Z3319⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3572,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z983 u84 84),Z4534,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),Z5606,(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2513 113),(R (R Z7072 u16 16) u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R Z295 u78 78),Z3835,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u88 Z1177 88),Z4824,(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨(R u100 Z1869 100),Z6126,(R u100 Z1869 100),(R u100 Z1869 100)⟩,⟨(R u56 Z2750 56),(R (R Z7453 u16 16) u80 80),(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨(R u14 Z476 14),Z4067,(R u14 Z476 14),(R u14 Z476 14)⟩,⟨Z1360,Z5006,Z1360,Z1360⟩,⟨(R u106 Z2165 106),Z6428,(R u106 Z2165 106),(R u106 Z2165 106)⟩,⟨(R (R Z3050 u124 124) u127 127),Z7621,(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨Z601,Z4320,Z601,Z601⟩,⟨(R u29 Z1468 29),(R Z5357 u84 84),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2317 109),(R Z6712 u64 64),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3372⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3432,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R (R Z746 u13 13) u16 16),Z4373,(R (R Z746 u13 13) u16 16),(R (R Z746 u13 13) u16 16)⟩,⟨(R u93 Z1497 93),Z5437,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2358 109),Z6802,(R u109 Z2358 109),(R u109 Z2358 109)⟩⟩,⟨⟨Z152,Z3639,Z152,Z152⟩,⟨(R u29 Z1044 29),Z4688,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R (R Z1734 u36 36) u42 42),Z5741,(R (R Z1734 u36 36) u42 42),(R (R Z1734 u36 36) u42 42)⟩,⟨(R u113 Z2552 113),(R Z7286 u64 64),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z331,Z3883,Z331,Z331⟩,⟨(R (R u88 Z1251 88) u120 120),Z4892,(R (R u88 Z1251 88) u120 120),(R (R u88 Z1251 88) u120 120)⟩,⟨Z1947,Z6286,Z1947,Z1947⟩,⟨(R (R Z2835 u120 120) u127 127),(R (R Z7479 u16 16) u80 80),(R (R Z2835 u120 120) u127 127),(R (R Z2835 u120 120) u127 127)⟩⟩,⟨⟨Z534,(R Z4192 u84 84),Z534,Z534⟩,⟨Z1396,Z5217,Z1396,Z1396⟩,⟨Z2197,Z6538,Z2197,Z2197⟩,⟨(R (R Z3180 u61 61) u64 64),(R Z7811 u64 64),(R (R Z3180 u61 61) u64 64),(R (R Z3180 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3489,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4428,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1530 93),Z5497,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 (R u103 Z2423 103) 109),(R (R Z6933 u16 16) u80 80),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩⟩,⟨⟨Z194,Z3718,Z194,Z194⟩,⟨(R Z1118 u24 24),Z4770,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨(R u103 (R u100 Z1798 100) 103),Z6002,(R u103 (R u100 Z1798 100) 103),(R u103 (R u100 Z1798 100) 103)⟩,⟨(R u113 Z2602 113),(R (R Z7406 u16 16) u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z360,Z3994,Z360,Z360⟩,⟨Z1316,(R Z4950 u84 84),Z1316,Z1316⟩,⟨(R u103 Z2022 103),(R (R Z6328 u16 16) u80 80),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2946,Z7513,Z2946,Z2946⟩⟩,⟨⟨Z555,Z4234,Z555,Z555⟩,⟨Z1416,Z5252,Z1416,Z1416⟩,⟨Z2236,Z6608,Z2236,Z2236⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3525,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z932 u84 84),Z4491,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u93 Z1581 93),Z5540,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2482,Z6986,Z2482,Z2482⟩⟩,⟨⟨(R u14 Z264 14),Z3764,(R u14 Z264 14),(R u14 Z264 14)⟩,⟨Z1148,Z4801,Z1148,Z1148⟩,⟨(R u100 Z1857 100),Z6060,(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R u113 Z2708 113),(R (R Z7436 u16 16) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u1 Z408 1),Z4029,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1346,Z4979,Z1346,Z1346⟩,⟨(R u103 Z2060 103),Z6378,(R u103 Z2060 103),(R u103 Z2060 103)⟩,⟨(R u63 (R u60 Z3005 60) 63),Z7549,(R u63 (R u60 Z3005 60) 63),(R u63 (R u60 Z3005 60) 63)⟩⟩,⟨⟨Z579,(R Z4280 u84 84),Z579,Z579⟩,⟨(R u60 Z1432 60),(R Z5321 u84 84),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u106 (R u100 Z2279 100) 106),Z6664,(R u106 (R u100 Z2279 100) 106),(R u106 (R u100 Z2279 100) 106)⟩,Z3325⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3589,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z988,Z4548,Z988,Z988⟩,⟨(R u88 Z1643 88),Z5638,(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R u113 Z2517 113),(R (R Z7076 u16 16) u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R Z299 u78 78),Z3858,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R u88 Z1181 88),Z4832,(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨(R u109 (R u103 Z1899 103) 109),Z6152,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2770,(R (R Z7459 u16 16) u80 80),Z2770,Z2770⟩⟩,⟨⟨(R u106 Z495 106),Z4074,(R u106 Z495 106),(R u106 Z495 106)⟩,⟨Z1374,Z5024,Z1374,Z1374⟩,⟨(R u106 Z2175 106),(R Z6446 u64 64),(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R u60 Z3056 60),(R Z7632 u64 64),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨(R Z612 u80 80),Z4326,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u29 Z1474 29),(R Z5368 u84 84),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2321 109),(R (R Z6764 u16 16) u80 80),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3384⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3452,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z772 u80 80),Z4386,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u29 Z1501 29),Z5445,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2382,Z6813,Z2382,Z2382⟩⟩,⟨⟨(R Z164 u36 36),Z3645,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R u93 Z1076 93),(R Z4735 u84 84),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u100 Z1751 100),Z5809,(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R u113 Z2557 113),(R (R Z7299 u16 16) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u103 Z336 103),Z3923,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨(R u29 Z1255 29),Z4923,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1969,(R (R Z6298 u16 16) u80 80),Z1969,Z1969⟩,⟨(R u56 Z2852 56),(R (R Z7484 u16 16) u80 80),(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨Z539,Z4200,Z539,Z539⟩,⟨Z1403,Z5224,Z1403,Z1403⟩,⟨Z2205,(R Z6568 u64 64),Z2205,Z2205⟩,⟨Z3195,(R Z7847 u64 64),Z3195,Z3195⟩⟩⟩,⟨⟨⟨Z35,Z3496,Z35,Z35⟩,⟨Z896,Z4447,Z896,Z896⟩,⟨Z1553,Z5512,Z1553,Z1553⟩,⟨(R Z2457 u16 16),(R (R Z6940 u16 16) u80 80),(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨(R u65 Z232 65),Z3733,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u88 Z1124 88),Z4775,(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨(R u100 Z1845 100),Z6012,(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R u113 Z2612 113),(R (R (R Z7410 u16 16) u64 64) u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z4002,(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨Z1323,Z4955,Z1323,Z1323⟩,⟨(R u103 Z2026 103),(R (R Z6336 u16 16) u80 80),(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R u60 Z2961 60),Z7519,(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩,⟨⟨Z559,Z4247,Z559,Z559⟩,⟨(R u60 Z1420 60),Z5262,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨Z2240,Z6624,Z2240,Z2240⟩,(R (R (R Z3311 u120 120) u124 124) u127 127)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3534,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z941,Z4495,Z941,Z941⟩,⟨(R u93 Z1593 93),Z5572,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2505 49),(R Z7026 u64 64),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z276,Z3774,Z276,Z276⟩,⟨Z1166,Z4808,Z1166,Z1166⟩,⟨(R u100 Z1861 100),Z6072,(R u100 Z1861 100),(R u100 Z1861 100)⟩,⟨Z2731,(R (R Z7440 u16 16) u80 80),Z2731,Z2731⟩⟩,⟨⟨(R u65 Z446 65),Z4041,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1352,Z4986,Z1352,Z1352⟩,⟨(R u100 Z2067 100),(R Z6398 u64 64),(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨(R u63 Z3012 63),(R Z7563 u64 64),(R u63 Z3012 63),(R u63 Z3012 63)⟩⟩,⟨⟨(R Z586 u16 16),(R Z4295 u84 84),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1445,(R Z5328 u84 84),Z1445,Z1445⟩,⟨(R u45 Z2298 45),Z6676,(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3335⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3613,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z997,Z4600,Z997,Z997⟩,⟨(R Z1655 u80 80),Z5658,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2522,(R (R (R Z7081 u16 16) u64 64) u80 80),Z2522,Z2522⟩⟩,⟨⟨Z306,Z3866,Z306,Z306⟩,⟨Z1186,Z4840,Z1186,Z1186⟩,⟨(R u109 (R u103 Z1912 103) 109),Z6192,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R Z2781 u120 120),(R (R Z7464 u16 16) u80 80),(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨(R u106 Z505 106),Z4080,(R u106 Z505 106),(R u106 Z505 106)⟩,⟨Z1381,Z5049,Z1381,Z1381⟩,⟨(R u106 Z2179 106),Z6504,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u60 Z3066 60),Z7718,(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨(R Z616 u80 80),Z4346,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u93 Z1485 93),(R Z5403 u84 84),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2325 109),(R (R Z6783 u16 16) u80 80),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3393⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3458,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z830,Z4402,Z830,Z830⟩,⟨(R u29 Z1505 29),Z5455,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u63 (R u45 Z2394 45) 63),(R Z6838 u64 64),(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩⟩,⟨⟨Z172,Z3665,Z172,Z172⟩,⟨Z1091,Z4739,Z1091,Z1091⟩,⟨(R u106 Z1756 106),(R (R Z5970 u16 16) u80 80),(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u49 Z2578 49),(R Z7397 u64 64),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z343,Z3982,Z343,Z343⟩,⟨(R u93 Z1287 93),Z4931,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1975,(R (R Z6310 u16 16) u80 80),Z1975,Z1975⟩,⟨(R (R u56 (R Z2866 u24 24) 56) u64 64),(R (R (R Z7488 u16 16) u64 64) u80 80),(R (R u56 (R Z2866 u24 24) 56) u64 64),(R (R u56 (R Z2866 u24 24) 56) u64 64)⟩⟩,⟨⟨Z544,Z4210,Z544,Z544⟩,⟨Z1408,Z5233,Z1408,Z1408⟩,⟨Z2212,Z6580,Z2212,Z2212⟩,Z3200⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3503,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z904,Z4451,Z904,Z904⟩,⟨(R u63 (R u29 Z1557 29) 63),Z5521,(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R (R Z2461 u16 16) u64 64),(R (R Z6944 u16 16) u80 80),(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩⟩,⟨⟨Z247,Z3741,Z247,Z247⟩,⟨(R u88 Z1133 88),(R Z4785 u84 84),(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨(R u100 Z1849 100),Z6020,(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨(R u113 Z2616 113),(R (R Z7415 u16 16) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z383,Z4007,Z383,Z383⟩,⟨Z1332,Z4964,Z1332,Z1332⟩,⟨Z2030,(R (R (R Z6346 u16 16) u64 64) u80 80),Z2030,Z2030⟩,⟨Z2979,Z7524,Z2979,Z2979⟩⟩,⟨⟨Z563,(R Z4258 u84 84),Z563,Z563⟩,⟨Z1424,Z5280,Z1424,Z1424⟩,⟨Z2249,Z6636,Z2249,Z2249⟩,(R (R (R Z3315 u120 120) u124 124) u127 127)⟩⟩,⟨⟨⟨Z87,Z3542,Z87,Z87⟩,⟨Z960,Z4518,Z960,Z960⟩,⟨(R (R Z1628 u24 24) u64 64),Z5593,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u113 Z2509 113),Z7062,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z286,Z3829,Z286,Z286⟩,⟨(R Z1171 u24 24),Z4815,(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨(R u100 Z1865 100),Z6092,(R u100 Z1865 100),(R u100 Z1865 100)⟩,⟨(R u56 Z2746 56),(R (R Z7445 u16 16) u80 80),(R u56 Z2746 56),(R u56 Z2746 56)⟩⟩,⟨⟨(R u14 Z460 14),Z4056,(R u14 Z460 14),(R u14 Z460 14)⟩,⟨Z1356,Z4996,Z1356,Z1356⟩,⟨(R u109 (R u106 Z2110 106) 109),Z6412,(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,⟨(R (R Z3046 u124 124) u127 127),(R Z7587 u64 64),(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨Z593,Z4313,Z593,Z593⟩,⟨(R Z1462 u124 124),(R Z5335 u84 84),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u109 Z2313 109),Z6694,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3351⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3617,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1004,Z4614,Z1004,Z1004⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5678,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2528 49),(R (R Z7194 u16 16) u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R Z322 u39 39),Z3875,(R Z322 u39 39),(R Z322 u39 39)⟩,⟨Z1200,Z4850,Z1200,Z1200⟩,⟨Z1935,Z6212,Z1935,Z1935⟩,⟨Z2785,(R (R Z7471 u16 16) u80 80),Z2785,Z2785⟩⟩,⟨⟨Z518,Z4099,Z518,Z518⟩,⟨Z1385,(R Z5203 u84 84),Z1385,Z1385⟩,⟨(R u106 Z2184 106),Z6512,(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨(R (R u60 Z3074 60) u64 64),(R Z7726 u64 64),(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4351,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1489 93),Z5419,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2331 45),(R (R Z6788 u16 16) u80 80),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3399⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3424,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u14 (R Z696 u13 13) 14),Z4369,(R u14 (R Z696 u13 13) 14),(R u14 (R Z696 u13 13) 14)⟩,⟨(R u93 Z1494 93),Z5429,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 (R u14 Z2339 14) 45),Z6795,(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩⟩,⟨⟨(R u65 Z130 65),Z3633,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1014 u24 24),Z4685,(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5720,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2549 113),Z7208,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z328,Z3880,Z328,Z328⟩,⟨(R u88 (R Z1248 u84 84) 88),Z4871,(R u88 (R Z1248 u84 84) 88),(R u88 (R Z1248 u84 84) 88)⟩,⟨Z1943,Z6238,Z1943,Z1943⟩,⟨(R u63 (R u56 Z2796 56) 63),(R (R Z7476 u16 16) u80 80),(R u63 (R u56 Z2796 56) 63),(R u63 (R u56 Z2796 56) 63)⟩⟩,⟨⟨Z525,Z4114,Z525,Z525⟩,⟨Z1393,Z5211,Z1393,Z1393⟩,⟨Z2189,Z6528,Z2189,Z2189⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7803,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3465,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4422,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 (R u14 Z1510 14) 29),Z5476,(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R u109 Z2412 109),(R (R Z6886 u16 16) u80 80),(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨(R u100 Z182 100),Z3689,(R u100 Z182 100),(R u100 Z182 100)⟩,⟨Z1114,Z4749,Z1114,Z1114⟩,⟨(R Z1789 u36 36),Z5988,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u49 Z2589 49),(R (R Z7403 u16 16) u80 80),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z353,Z3989,Z353,Z353⟩,⟨Z1309,(R Z4941 u84 84),Z1309,Z1309⟩,⟨(R u103 Z2010 103),(R (R Z6320 u16 16) u80 80),(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u113 Z2933 113),Z7495,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z550,Z4220,Z550,Z550⟩,⟨Z1413,Z5245,Z1413,Z1413⟩,⟨Z2223,(R Z6600 u64 64),Z2223,Z2223⟩,Z3209⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3512,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z927,Z4471,Z927,Z927⟩,⟨(R u63 (R u29 Z1568 29) 63),Z5533,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨Z2473,Z6950,Z2473,Z2473⟩⟩,⟨⟨(R u14 Z261 14),Z3761,(R u14 Z261 14),(R u14 Z261 14)⟩,⟨Z1139,(R Z4794 u84 84),Z1139,Z1139⟩,⟨(R u100 Z1854 100),(R (R Z6042 u16 16) u80 80),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R (R (R Z2676 u84 84) u120 120) u124 124),(R (R (R Z7422 u16 16) u64 64) u80 80),(R (R (R Z2676 u84 84) u120 120) u124 124),(R (R (R Z2676 u84 84) u120 120) u124 124)⟩⟩,⟨⟨(R u88 Z398 88),Z4026,(R u88 Z398 88),(R u88 Z398 88)⟩,⟨Z1341,Z4973,Z1341,Z1341⟩,⟨(R (R Z2052 u36 36) u39 39),Z6360,(R (R Z2052 u36 36) u39 39),(R (R Z2052 u36 36) u39 39)⟩,⟨Z2999,(R Z7538 u64 64),Z2999,Z2999⟩⟩,⟨⟨Z569,(R Z4270 u84 84),Z569,Z569⟩,⟨(R u60 Z1429 60),(R Z5314 u84 84),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u106 (R u100 Z2270 100) 106),Z6656,(R u106 (R u100 Z2270 100) 106),(R u106 (R u100 Z2270 100) 106)⟩,Z3320⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3574,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z984 u84 84),Z4535,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R u88 Z1637 88),Z5619,(R u88 Z1637 88),(R u88 Z1637 88)⟩,⟨(R u113 Z2514 113),(R (R Z7073 u16 16) u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z296,Z3837,Z296,Z296⟩,⟨(R u88 Z1178 88),Z4826,(R u88 Z1178 88),(R u88 Z1178 88)⟩,⟨(R u100 Z1870 100),Z6136,(R u100 Z1870 100),(R u100 Z1870 100)⟩,⟨Z2754,(R (R Z7454 u16 16) u80 80),Z2754,Z2754⟩⟩,⟨⟨(R Z483 u42 42),Z4068,(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1368,Z5007,Z1368,Z1368⟩,⟨(R u106 Z2166 106),Z6432,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R Z3051 u127 127),(R Z7622 u64 64),(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨Z605,Z4322,Z605,Z605⟩,⟨(R u29 Z1469 29),(R Z5358 u84 84),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2318 109),(R (R Z6716 u16 16) u80 80),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3373⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3433,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R Z747 u13 13) u16 16),Z4374,(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨(R u93 Z1498 93),Z5438,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 (R u106 Z2360 106) 109),(R Z6805 u64 64),(R u109 (R u106 Z2360 106) 109),(R u109 (R u106 Z2360 106) 109)⟩⟩,⟨⟨Z153,Z3641,Z153,Z153⟩,⟨(R u29 Z1051 29),Z4703,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨(R Z1735 u36 36),Z5745,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u113 Z2553 113),(R (R Z7293 u16 16) u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u103 Z333 103),Z3884,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨(R (R u88 (R Z1252 u84 84) 88) u120 120),Z4896,(R (R u88 (R Z1252 u84 84) 88) u120 120),(R (R u88 (R Z1252 u84 84) 88) u120 120)⟩,⟨Z1948,Z6288,Z1948,Z1948⟩,⟨(R u56 Z2841 56),(R (R Z7481 u16 16) u80 80),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨Z535,Z4194,Z535,Z535⟩,⟨Z1400,Z5220,Z1400,Z1400⟩,⟨Z2198,Z6544,Z2198,Z2198⟩,⟨(R (R Z3181 u61 61) u64 64),(R Z7836 u64 64),(R (R Z3181 u61 61) u64 64),(R (R Z3181 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3491,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z883,Z4434,Z883,Z883⟩,⟨(R u93 Z1531 93),Z5501,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨Z2435,(R (R Z6935 u16 16) u80 80),Z2435,Z2435⟩⟩,⟨⟨(R u1 Z195 1),Z3719,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1119 u24 24),Z4771,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R u100 Z1799 100),Z6004,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u113 Z2603 113),(R (R Z7407 u16 16) u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z366,Z3996,Z366,Z366⟩,⟨Z1317,Z4952,Z1317,Z1317⟩,⟨(R u103 Z2023 103),(R (R Z6330 u16 16) u80 80),(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R u60 Z2950 60),Z7515,(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨Z556,Z4235,Z556,Z556⟩,⟨(R u60 Z1417 60),Z5253,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨Z2237,Z6612,Z2237,Z2237⟩,(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3527,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z933 u84 84),Z4492,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u93 Z1582 93),Z5553,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R Z2483 u80 80),Z7010,(R Z2483 u80 80),(R Z2483 u80 80)⟩⟩,⟨⟨(R u14 Z265 14),Z3765,(R u14 Z265 14),(R u14 Z265 14)⟩,⟨Z1160,Z4802,Z1160,Z1160⟩,⟨(R u100 Z1858 100),Z6062,(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨(R u113 Z2713 113),(R (R Z7437 u16 16) u80 80),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u1 Z420 1),Z4030,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1347,Z4980,Z1347,Z1347⟩,⟨(R u103 (R u100 Z2061 100) 103),Z6384,(R u103 (R u100 Z2061 100) 103),(R u103 (R u100 Z2061 100) 103)⟩,⟨(R u63 (R u60 Z3006 60) 63),Z7550,(R u63 (R u60 Z3006 60) 63),(R u63 (R u60 Z3006 60) 63)⟩⟩,⟨⟨Z580,(R Z4292 u84 84),Z580,Z580⟩,⟨(R u60 Z1433 60),(R Z5322 u84 84),(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨(R u106 Z2281 106),Z6666,(R u106 Z2281 106),(R u106 Z2281 106)⟩,Z3327⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3591,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z991,Z4597,Z991,Z991⟩,⟨Z1645,Z5645,Z1645,Z1645⟩,⟨(R u113 Z2518 113),(R (R Z7077 u16 16) u80 80),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z300,Z3859,Z300,Z300⟩,⟨(R u88 Z1182 88),Z4833,(R u88 Z1182 88),(R u88 Z1182 88)⟩,⟨(R u109 Z1905 109),(R (R Z6174 u16 16) u80 80),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2777,(R (R (R Z7460 u16 16) u64 64) u80 80),Z2777,Z2777⟩⟩,⟨⟨Z499,Z4075,Z499,Z499⟩,⟨Z1375,Z5027,Z1375,Z1375⟩,⟨(R u106 Z2176 106),(R Z6448 u64 64),(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u60 Z3060 60),Z7706,(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨(R Z613 u80 80),Z4334,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u29 Z1477 29),(R Z5384 u84 84),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2322 109),(R (R Z6779 u16 16) u80 80),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3385⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3454,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z773 u80 80),Z4397,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u29 Z1502 29),Z5448,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2383 45),(R Z6817 u64 64),(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨(R Z165 u36 36),Z3647,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R u93 Z1077 93),Z4736,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u106 (R u100 Z1752 100) 106),Z5855,(R u106 (R u100 Z1752 100) 106),(R u106 (R u100 Z1752 100) 106)⟩,⟨(R u113 Z2558 113),(R (R Z7305 u16 16) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z340,Z3938,Z340,Z340⟩,⟨(R u29 Z1260 29),Z4924,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z1971,(R (R Z6300 u16 16) u80 80),Z1971,Z1971⟩,⟨(R (R u56 (R Z2862 u24 24) 56) u64 64),(R (R (R Z7485 u16 16) u64 64) u80 80),(R (R u56 (R Z2862 u24 24) 56) u64 64),(R (R u56 (R Z2862 u24 24) 56) u64 64)⟩⟩,⟨⟨Z541,Z4202,Z541,Z541⟩,⟨Z1404,Z5226,Z1404,Z1404⟩,⟨Z2209,Z6572,Z2209,Z2209⟩,⟨Z3196,(R Z7851 u64 64),Z3196,Z3196⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3498,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z898,Z4448,Z898,Z898⟩,⟨(R u29 Z1554 29),Z5515,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z6941 u16 16) u80 80),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨(R u65 Z233 65),Z3735,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u88 Z1125 88),Z4778,(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨(R u100 Z1846 100),Z6014,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R u113 Z2613 113),(R (R Z7412 u16 16) u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z4004,(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨Z1327,Z4957,Z1327,Z1327⟩,⟨(R u103 Z2027 103),(R (R Z6338 u16 16) u80 80),(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨Z2964,Z7520,Z2964,Z2964⟩⟩,⟨⟨Z560,Z4248,Z560,Z560⟩,⟨Z1421,Z5263,Z1421,Z1421⟩,⟨Z2241,(R Z6628 u64 64),Z2241,Z2241⟩,(R (R (R Z3312 u120 120) u124 124) u127 127)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3536,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z954,Z4496,Z954,Z954⟩,⟨(R Z1604 u127 127),Z5575,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u113 Z2506 113),(R Z7030 u64 64),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z277,Z3823,Z277,Z277⟩,⟨Z1167,Z4811,Z1167,Z1167⟩,⟨(R u100 Z1862 100),Z6078,(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨Z2734,(R (R Z7441 u16 16) u80 80),Z2734,Z2734⟩⟩,⟨⟨(R u65 Z447 65),Z4042,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1353,Z4989,Z1353,Z1353⟩,⟨(R u100 Z2069 100),(R Z6400 u64 64),(R u100 Z2069 100),(R u100 Z2069 100)⟩,⟨(R u63 Z3018 63),(R Z7566 u64 64),(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩,⟨⟨(R Z588 u16 16),(R Z4296 u84 84),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1451,(R Z5329 u84 84),Z1451,Z1451⟩,⟨(R u45 Z2299 45),Z6680,(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3337⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3614,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z998,Z4602,Z998,Z998⟩,⟨Z1659,Z5661,Z1659,Z1659⟩,⟨(R u49 Z2525 49),(R Z7127 u64 64),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z308,Z3868,Z308,Z308⟩,⟨Z1187,Z4843,Z1187,Z1187⟩,⟨Z1924,Z6200,Z1924,Z1924⟩,⟨(R Z2782 u120 120),(R (R Z7466 u16 16) u80 80),(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨(R Z506 u78 78),Z4086,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1382,(R Z5193 u84 84),Z1382,Z1382⟩,⟨(R u106 Z2181 106),Z6506,(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R u60 Z3067 60),Z7719,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨(R Z617 u80 80),Z4348,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u93 Z1486 93),(R Z5406 u84 84),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2326 109),(R (R Z6784 u16 16) u80 80),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3394⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3460,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4403,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 (R u14 Z1506 14) 29),Z5458,(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u45 Z2395 45),Z6869,(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨(R u100 Z174 100),Z3672,(R u100 Z174 100),(R u100 Z174 100)⟩,⟨Z1095,Z4740,Z1095,Z1095⟩,⟨Z1765,(R (R Z5972 u16 16) u80 80),Z1765,Z1765⟩,⟨(R u49 Z2579 49),(R (R Z7398 u16 16) u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u103 Z344 103),Z3983,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨(R u93 Z1292 93),Z4932,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1976,(R (R Z6312 u16 16) u80 80),Z1976,Z1976⟩,⟨(R u49 Z2895 49),Z7490,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z545,Z4211,Z545,Z545⟩,⟨Z1409,Z5236,Z1409,Z1409⟩,⟨Z2215,Z6584,Z2215,Z2215⟩,Z3205⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3505,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z906,Z4452,Z906,Z906⟩,⟨(R u29 Z1564 29),Z5523,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨Z2466,(R (R (R Z6945 u16 16) u64 64) u80 80),Z2466,Z2466⟩⟩,⟨⟨(R u14 Z249 14),Z3756,(R u14 Z249 14),(R u14 Z249 14)⟩,⟨(R u88 Z1134 88),(R Z4787 u84 84),(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨(R u100 Z1850 100),Z6022,(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨(R u113 Z2617 113),(R (R Z7416 u16 16) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u88 Z385 88),Z4008,(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1333,Z4966,Z1333,Z1333⟩,⟨(R u56 Z2044 56),(R (R (R Z6348 u16 16) u64 64) u80 80),(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u106 Z2989 106),Z7532,(R u106 Z2989 106),(R u106 Z2989 106)⟩⟩,⟨⟨Z564,(R Z4260 u84 84),Z564,Z564⟩,⟨Z1425,Z5283,Z1425,Z1425⟩,⟨(R u60 Z2252 60),Z6638,(R u60 Z2252 60),(R u60 Z2252 60)⟩,(R (R Z3316 u120 120) u124 124)⟩⟩,⟨⟨⟨Z88,Z3563,Z88,Z88⟩,⟨Z962,Z4529,Z962,Z962⟩,⟨(R (R Z1629 u16 16) u64 64),Z5599,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2510 113),(R (R Z7068 u16 16) u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z289,Z3830,Z289,Z289⟩,⟨(R Z1172 u24 24),Z4817,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R u100 Z1866 100),(R (R Z6110 u16 16) u80 80),(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨(R u56 Z2747 56),(R (R Z7449 u16 16) u80 80),(R u56 Z2747 56),(R u56 Z2747 56)⟩⟩,⟨⟨(R u14 Z465 14),Z4062,(R u14 Z465 14),(R u14 Z465 14)⟩,⟨Z1357,Z4997,Z1357,Z1357⟩,⟨(R u109 (R u106 Z2115 106) 109),Z6416,(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,⟨(R (R Z3047 u124 124) u127 127),Z7612,(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨Z594,Z4314,Z594,Z594⟩,⟨(R (R Z1463 u84 84) u124 124),(R Z5338 u84 84),(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,⟨(R u109 Z2314 109),Z6696,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3352⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3618,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1005,Z4616,Z1005,Z1005⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5693,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2529 49),(R (R Z7197 u16 16) u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R Z323 u39 39),Z3876,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨(R u88 Z1229 88),Z4853,(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨Z1936,Z6216,Z1936,Z1936⟩,⟨(R Z2786 u120 120),(R (R Z7472 u16 16) u80 80),(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨Z519,Z4100,Z519,Z519⟩,⟨Z1388,(R Z5206 u84 84),Z1388,Z1388⟩,⟨(R u106 Z2185 106),Z6516,(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨(R (R u60 Z3075 60) u64 64),(R Z7729 u64 64),(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),Z4352,(R (R u14 (R Z692 u13 13) 14) u16 16),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨(R u93 Z1490 93),Z5420,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2332 45),(R (R Z6789 u16 16) u80 80),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3425,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z724,Z4370,Z724,Z724⟩,⟨(R u93 Z1495 93),Z5432,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 (R u106 Z2356 106) 109),Z6800,(R u109 (R u106 Z2356 106) 109),(R u109 (R u106 Z2356 106) 109)⟩⟩,⟨⟨Z139,Z3635,Z139,Z139⟩,⟨(R Z1015 u24 24),Z4686,(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨Z1712,Z5723,Z1712,Z1712⟩,⟨(R u113 Z2550 113),Z7209,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z329,Z3881,Z329,Z329⟩,⟨(R (R u88 (R Z1249 u84 84) 88) u120 120),Z4874,(R (R u88 (R Z1249 u84 84) 88) u120 120),(R (R u88 (R Z1249 u84 84) 88) u120 120)⟩,⟨Z1945,Z6244,Z1945,Z1945⟩,⟨(R u103 Z2829 103),(R (R Z7477 u16 16) u80 80),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z529,Z4116,Z529,Z529⟩,⟨Z1394,Z5213,Z1394,Z1394⟩,⟨Z2191,(R Z6532 u64 64),Z2191,Z2191⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7804,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3467,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4424,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1527 93),Z5479,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6903,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩⟩,⟨⟨(R u100 Z185 100),Z3691,(R u100 Z185 100),(R u100 Z185 100)⟩,⟨(R Z1116 u24 24),(R Z4768 u84 84),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R u103 (R u100 Z1796 100) 103),Z5996,(R u103 (R u100 Z1796 100) 103),(R u103 (R u100 Z1796 100) 103)⟩,⟨(R u49 Z2590 49),(R (R Z7404 u16 16) u80 80),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z354,Z3990,Z354,Z354⟩,⟨Z1310,(R Z4946 u84 84),Z1310,Z1310⟩,⟨(R u103 Z2013 103),(R (R Z6322 u16 16) u80 80),(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u113 Z2934 113),Z7496,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z551,Z4231,Z551,Z551⟩,⟨Z1414,Z5247,Z1414,Z1414⟩,⟨Z2224,Z6604,Z2224,Z2224⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3521,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z930 u84 84),Z4472,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u63 (R u29 Z1569 29) 63),Z5536,(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨Z2475,Z6952,Z2475,Z2475⟩⟩,⟨⟨(R u14 Z262 14),Z3762,(R u14 Z262 14),(R u14 Z262 14)⟩,⟨Z1140,Z4799,Z1140,Z1140⟩,⟨(R u100 Z1855 100),(R (R Z6044 u16 16) u80 80),(R u100 Z1855 100),(R u100 Z1855 100)⟩,⟨(R u49 Z2682 49),(R (R Z7434 u16 16) u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z401 u80 80),Z4027,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1343,Z4974,Z1343,Z1343⟩,⟨(R u103 (R u100 Z2057 100) 103),Z6366,(R u103 (R u100 Z2057 100) 103),(R u103 (R u100 Z2057 100) 103)⟩,⟨(R u63 (R u60 Z3000 60) 63),Z7546,(R u63 (R u60 Z3000 60) 63),(R u63 (R u60 Z3000 60) 63)⟩⟩,⟨⟨Z573,(R Z4277 u84 84),Z573,Z573⟩,⟨Z1430,(R Z5315 u84 84),Z1430,Z1430⟩,⟨(R u106 Z2272 106),Z6658,(R u106 Z2272 106),(R u106 Z2272 106)⟩,Z3321⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3575,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z985 u84 84),Z4536,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1639,Z5620,Z1639,Z1639⟩,⟨(R u113 Z2515 113),(R (R Z7074 u16 16) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R Z297 u78 78),Z3847,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u88 Z1179 88),Z4827,(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨Z1871,Z6146,Z1871,Z1871⟩,⟨Z2768,(R (R Z7455 u16 16) u80 80),Z2768,Z2768⟩⟩,⟨⟨Z488,Z4070,Z488,Z488⟩,⟨Z1369,Z5010,Z1369,Z1369⟩,⟨(R u106 Z2170 106),Z6434,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u60 Z3054 60),(R Z7626 u64 64),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨Z607,Z4324,Z607,Z607⟩,⟨(R u29 Z1470 29),(R Z5364 u84 84),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2319 109),Z6732,(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3375⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3434,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R (R Z748 u13 13) u16 16),Z4378,(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨(R u93 Z1499 93),Z5441,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 (R u106 Z2361 106) 109),Z6807,(R u109 (R u106 Z2361 106) 109),(R u109 (R u106 Z2361 106) 109)⟩⟩,⟨⟨Z158,Z3642,Z158,Z158⟩,⟨Z1065,Z4704,Z1065,Z1065⟩,⟨(R (R Z1736 u36 36) u42 42),Z5802,(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨(R u113 Z2555 113),(R (R Z7296 u16 16) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z334,Z3885,Z334,Z334⟩,⟨(R (R u88 (R Z1253 u84 84) 88) u120 120),(R Z4921 u84 84),(R (R u88 (R Z1253 u84 84) 88) u120 120),(R (R u88 (R Z1253 u84 84) 88) u120 120)⟩,⟨Z1950,(R (R Z6294 u16 16) u80 80),Z1950,Z1950⟩,⟨(R u56 Z2843 56),(R (R (R Z7482 u16 16) u64 64) u80 80),(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨Z536,Z4196,Z536,Z536⟩,⟨Z1401,Z5222,Z1401,Z1401⟩,⟨Z2199,Z6548,Z2199,Z2199⟩,⟨(R (R Z3182 u61 61) u64 64),(R Z7839 u64 64),(R (R Z3182 u61 61) u64 64),(R (R Z3182 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3493,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z894,Z4436,Z894,Z894⟩,⟨(R u93 Z1533 93),Z5509,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨Z2446,(R (R Z6938 u16 16) u80 80),Z2446,Z2446⟩⟩,⟨⟨(R u1 Z207 1),Z3722,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R Z1121 u24 24),Z4772,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R u103 Z1808 103),Z6006,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u113 Z2604 113),(R (R Z7408 u16 16) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z3998,(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨Z1321,Z4953,Z1321,Z1321⟩,⟨(R u103 Z2024 103),(R (R Z6332 u16 16) u80 80),(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R u60 Z2957 60),Z7516,(R u60 Z2957 60),(R u60 Z2957 60)⟩⟩,⟨⟨Z557,Z4236,Z557,Z557⟩,⟨Z1418,Z5256,Z1418,Z1418⟩,⟨Z2238,Z6616,Z2238,Z2238⟩,(R u63 (R Z3237 u61 61) 63)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3528,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z934,Z4493,Z934,Z934⟩,⟨(R u93 Z1590 93),Z5554,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R Z2484 u80 80),Z7012,(R Z2484 u80 80),(R Z2484 u80 80)⟩⟩,⟨⟨(R u14 Z267 14),Z3769,(R u14 Z267 14),(R u14 Z267 14)⟩,⟨Z1161,Z4804,Z1161,Z1161⟩,⟨(R u100 Z1859 100),Z6068,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R u113 Z2714 113),(R (R Z7438 u16 16) u80 80),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u65 Z434 65),Z4031,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1348,Z4982,Z1348,Z1348⟩,⟨(R u103 (R u100 Z2063 100) 103),Z6386,(R u103 (R u100 Z2063 100) 103),(R u103 (R u100 Z2063 100) 103)⟩,⟨(R u60 Z3009 60),(R Z7556 u64 64),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨Z581,(R Z4293 u84 84),Z581,Z581⟩,⟨Z1440,(R Z5325 u84 84),Z1440,Z1440⟩,⟨(R u106 (R u100 Z2283 100) 106),Z6668,(R u106 (R u100 Z2283 100) 106),(R u106 (R u100 Z2283 100) 106)⟩,Z3328⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3594,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z992,Z4598,Z992,Z992⟩,⟨(R u88 Z1647 88),Z5654,(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u113 Z2519 113),(R (R Z7078 u16 16) u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z302,Z3860,Z302,Z302⟩,⟨(R u88 Z1183 88),Z4836,(R u88 Z1183 88),(R u88 Z1183 88)⟩,⟨(R u109 Z1906 109),Z6184,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2778,(R (R Z7461 u16 16) u80 80),Z2778,Z2778⟩⟩,⟨⟨(R u106 Z500 106),Z4076,(R u106 Z500 106),(R u106 Z500 106)⟩,⟨Z1376,Z5042,Z1376,Z1376⟩,⟨(R u106 Z2177 106),Z6494,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u60 Z3061 60),Z7707,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨(R Z614 u80 80),Z4336,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),(R Z5385 u84 84),(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,⟨(R u109 Z2323 109),(R (R Z6780 u16 16) u80 80),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3388⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3455,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z774 u80 80),Z4398,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u29 (R u14 Z1503 14) 29),Z5449,(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u63 (R u45 Z2385 45) 63),Z6833,(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩⟩,⟨⟨(R Z166 u36 36),Z3649,(R Z166 u36 36),(R Z166 u36 36)⟩,⟨(R u93 Z1082 93),Z4737,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u106 (R u100 Z1753 100) 106),Z5962,(R u106 (R u100 Z1753 100) 106),(R u106 (R u100 Z1753 100) 106)⟩,⟨Z2575,(R (R (R Z7306 u16 16) u64 64) u80 80),Z2575,Z2575⟩⟩,⟨⟨(R u103 Z341 103),Z3974,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨(R u93 Z1281 93),Z4926,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1972,(R (R Z6306 u16 16) u80 80),Z1972,Z1972⟩,⟨(R (R u56 (R Z2864 u24 24) 56) u64 64),(R (R Z7486 u16 16) u80 80),(R (R u56 (R Z2864 u24 24) 56) u64 64),(R (R u56 (R Z2864 u24 24) 56) u64 64)⟩⟩,⟨⟨Z542,Z4203,Z542,Z542⟩,⟨Z1406,Z5229,Z1406,Z1406⟩,⟨Z2210,Z6576,Z2210,Z2210⟩,Z3198⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3500,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z900,Z4449,Z900,Z900⟩,⟨(R u29 Z1555 29),Z5516,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z6942 u16 16) u80 80),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨(R u65 Z239 65),Z3737,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1128,Z4779,Z1128,Z1128⟩,⟨(R u100 Z1847 100),Z6016,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u113 Z2614 113),(R (R Z7413 u16 16) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z380,Z4005,Z380,Z380⟩,⟨Z1329,Z4960,Z1329,Z1329⟩,⟨(R u103 Z2028 103),(R (R Z6342 u16 16) u80 80),(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨(R Z2971 u42 42),(R Z7521 u64 64),(R Z2971 u42 42),(R Z2971 u42 42)⟩⟩,⟨⟨Z561,(R Z4254 u84 84),Z561,Z561⟩,⟨(R u60 Z1422 60),Z5266,(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨Z2242,Z6630,Z2242,Z2242⟩,(R (R Z3313 u124 124) u127 127)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3538,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z958,Z4506,Z958,Z958⟩,⟨Z1606,Z5579,Z1606,Z1606⟩,⟨(R u113 Z2507 113),(R (R Z7053 u16 16) u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z283,Z3826,Z283,Z283⟩,⟨(R Z1169 u24 24),Z4813,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R u100 Z1863 100),Z6080,(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨(R u56 Z2736 56),(R (R Z7442 u16 16) u80 80),(R u56 Z2736 56),(R u56 Z2736 56)⟩⟩,⟨⟨Z455,Z4044,Z455,Z455⟩,⟨Z1354,Z4991,Z1354,Z1354⟩,⟨(R u100 Z2074 100),Z6406,(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨Z3041,Z7582,Z3041,Z3041⟩⟩,⟨⟨(R Z590 u16 16),(R Z4306 u84 84),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R Z1460 u84 84),(R Z5331 u84 84),(R Z1460 u84 84),(R Z1460 u84 84)⟩,⟨(R u45 Z2303 45),(R Z6688 u64 64),(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3339⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3615,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z999,Z4603,Z999,Z999⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5674,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2526 49),(R (R Z7188 u16 16) u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z314,Z3873,Z314,Z314⟩,⟨Z1192,Z4844,Z1192,Z1192⟩,⟨Z1925,Z6204,Z1925,Z1925⟩,⟨(R Z2783 u120 120),(R (R (R Z7467 u16 16) u64 64) u80 80),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z512,Z4088,Z512,Z512⟩,⟨Z1383,(R Z5194 u84 84),Z1383,Z1383⟩,⟨(R u106 Z2182 106),Z6508,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u60 Z3068 60),Z7721,(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4349,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1487 93),(R Z5410 u84 84),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2328 109),(R (R Z6785 u16 16) u80 80),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3395⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3462,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4404,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1507 29),Z5459,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u63 (R u45 Z2398 45) 63),(R Z6873 u64 64),(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩⟩,⟨⟨(R u100 Z176 100),Z3675,(R u100 Z176 100),(R u100 Z176 100)⟩,⟨Z1101,Z4742,Z1101,Z1101⟩,⟨(R (R Z1786 u36 36) u39 39),Z5974,(R (R Z1786 u36 36) u39 39),(R (R Z1786 u36 36) u39 39)⟩,⟨(R u49 Z2586 49),(R (R Z7400 u16 16) u80 80),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u103 Z345 103),Z3984,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R u93 Z1293 93),Z4935,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u103 Z2004 103),(R (R Z6314 u16 16) u80 80),(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R u49 Z2902 49),Z7491,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z546,Z4212,Z546,Z546⟩,⟨Z1410,Z5238,Z1410,Z1410⟩,⟨Z2219,Z6588,Z2219,Z2219⟩,Z3206⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3506,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z907,Z4462,Z907,Z907⟩,⟨(R u29 Z1565 29),Z5526,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨Z2467,Z6946,Z2467,Z2467⟩⟩,⟨⟨(R u14 Z255 14),Z3758,(R u14 Z255 14),(R u14 Z255 14)⟩,⟨(R u88 Z1135 88),(R Z4788 u84 84),(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨(R u100 Z1851 100),Z6024,(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨Z2628,(R (R Z7417 u16 16) u80 80),Z2628,Z2628⟩⟩,⟨⟨(R u88 Z389 88),Z4014,(R u88 Z389 88),(R u88 Z389 88)⟩,⟨Z1335,Z4967,Z1335,Z1335⟩,⟨Z2045,Z6350,Z2045,Z2045⟩,⟨Z2990,Z7533,Z2990,Z2990⟩⟩,⟨⟨Z565,(R Z4262 u84 84),Z565,Z565⟩,⟨(R u60 Z1426 60),Z5298,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u60 Z2261 60),Z6640,(R u60 Z2261 60),(R u60 Z2261 60)⟩,Z3317⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3564,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z979,Z4531,Z979,Z979⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),Z5602,(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2511 113),(R (R Z7069 u16 16) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z292,Z3831,Z292,Z292⟩,⟨(R Z1173 u24 24),Z4820,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R u100 Z1867 100),(R (R Z6112 u16 16) u80 80),(R u100 Z1867 100),(R u100 Z1867 100)⟩,⟨(R u56 Z2748 56),(R (R Z7451 u16 16) u80 80),(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨(R u14 Z470 14),Z4064,(R u14 Z470 14),(R u14 Z470 14)⟩,⟨Z1358,Z5000,Z1358,Z1358⟩,⟨(R u109 (R u106 Z2116 106) 109),Z6424,(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,⟨(R (R Z3048 u124 124) u127 127),Z7616,(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨Z599,Z4316,Z599,Z599⟩,⟨(R (R Z1464 u84 84) u124 124),(R Z5341 u84 84),(R (R Z1464 u84 84) u124 124),(R (R Z1464 u84 84) u124 124)⟩,⟨(R u109 Z2315 109),(R Z6708 u64 64),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3357⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3619,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1009,Z4674,Z1009,Z1009⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5696,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2530 49),(R (R Z7200 u16 16) u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R Z324 u39 39),Z3877,(R Z324 u39 39),(R Z324 u39 39)⟩,⟨(R u88 Z1230 88),Z4854,(R u88 Z1230 88),(R u88 Z1230 88)⟩,⟨Z1937,Z6228,Z1937,Z1937⟩,⟨Z2787,(R (R (R Z7473 u16 16) u64 64) u80 80),Z2787,Z2787⟩⟩,⟨⟨Z521,Z4101,Z521,Z521⟩,⟨Z1389,Z5208,Z1389,Z1389⟩,⟨(R u106 Z2186 106),Z6518,(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨(R (R u60 Z3077 60) u64 64),(R Z7732 u64 64),(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨(R (R u14 (R Z693 u13 13) 14) u16 16),Z4361,(R (R u14 (R Z693 u13 13) 14) u16 16),(R (R u14 (R Z693 u13 13) 14) u16 16)⟩,⟨(R u93 Z1491 93),Z5422,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 (R u14 Z2333 14) 45),(R (R Z6791 u16 16) u80 80),(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,Z3415⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3427,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R (R Z745 u13 13) u16 16),Z4372,(R (R Z745 u13 13) u16 16),(R (R Z745 u13 13) u16 16)⟩,⟨(R u93 Z1496 93),Z5434,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2357 109),Z6801,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z141,Z3637,Z141,Z141⟩,⟨Z1042,Z4687,Z1042,Z1042⟩,⟨(R (R Z1733 u36 36) u42 42),Z5738,(R (R Z1733 u36 36) u42 42),(R (R Z1733 u36 36) u42 42)⟩,⟨(R u113 Z2551 113),Z7254,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u103 Z330 103),Z3882,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨(R (R u88 (R Z1250 u84 84) 88) u120 120),Z4889,(R (R u88 (R Z1250 u84 84) 88) u120 120),(R (R u88 (R Z1250 u84 84) 88) u120 120)⟩,⟨Z1946,Z6270,Z1946,Z1946⟩,⟨(R u103 Z2832 103),(R (R (R Z7478 u16 16) u64 64) u80 80),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z531,(R Z4190 u84 84),Z531,Z531⟩,⟨Z1395,Z5216,Z1395,Z1395⟩,⟨Z2194,Z6536,Z2194,Z2194⟩,⟨Z3158,Z7809,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3488,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4426,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1528 93),Z5494,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2421 109),(R (R Z6932 u16 16) u80 80),(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨(R Z188 u84 84),Z3716,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R Z1117 u24 24),Z4769,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R u103 (R u100 Z1797 100) 103),Z6000,(R u103 (R u100 Z1797 100) 103),(R u103 (R u100 Z1797 100) 103)⟩,⟨(R u49 Z2591 49),(R (R Z7405 u16 16) u80 80),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z357,Z3992,Z357,Z357⟩,⟨Z1315,(R Z4947 u84 84),Z1315,Z1315⟩,⟨(R u103 Z2015 103),(R (R Z6326 u16 16) u80 80),(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R u113 Z2939 113),(R Z7500 u64 64),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z554,Z4232,Z554,Z554⟩,⟨Z1415,Z5249,Z1415,Z1415⟩,⟨Z2225,Z6606,Z2225,Z2225⟩,(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3524,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z931 u84 84),Z4490,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u93 Z1580 93),Z5537,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2478,Z6953,Z2478,Z2478⟩⟩,⟨⟨Z263,Z3763,Z263,Z263⟩,⟨Z1146,Z4800,Z1146,Z1146⟩,⟨(R u100 Z1856 100),Z6058,(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨(R u49 Z2688 49),(R (R Z7435 u16 16) u80 80),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z406,Z4028,Z406,Z406⟩,⟨Z1344,Z4977,Z1344,Z1344⟩,⟨(R u103 Z2058 103),Z6368,(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨(R u63 (R u60 Z3004 60) 63),Z7548,(R u63 (R u60 Z3004 60) 63),(R u63 (R u60 Z3004 60) 63)⟩⟩,⟨⟨Z574,(R Z4278 u84 84),Z574,Z574⟩,⟨(R u60 Z1431 60),(R Z5316 u84 84),(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u100 Z2277 100),Z6660,(R u100 Z2277 100),(R u100 Z2277 100)⟩,Z3323⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3578,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z986 u84 84),Z4546,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R u88 Z1641 88),Z5623,(R u88 Z1641 88),(R u88 Z1641 88)⟩,⟨(R u113 Z2516 113),(R (R Z7075 u16 16) u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R Z298 u78 78),Z3854,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u88 Z1180 88),Z4829,(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨(R Z1894 u39 39),Z6148,(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨Z2769,(R (R Z7457 u16 16) u80 80),Z2769,Z2769⟩⟩,⟨⟨(R u106 Z489 106),Z4072,(R u106 Z489 106),(R u106 Z489 106)⟩,⟨Z1370,Z5023,Z1370,Z1370⟩,⟨(R u106 Z2174 106),Z6436,(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨(R u60 Z3055 60),(R Z7629 u64 64),(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨Z611,Z4325,Z611,Z611⟩,⟨(R u29 Z1473 29),(R Z5367 u84 84),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2320 109),(R (R Z6733 u16 16) u80 80),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3382⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3451,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z771 u80 80),Z4385,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1500,Z5443,Z1500,Z1500⟩,⟨(R u109 Z2363 109),Z6812,(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨(R Z163 u36 36),Z3644,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R u93 Z1070 93),Z4734,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u106 (R u100 Z1749 100) 106),Z5805,(R u106 (R u100 Z1749 100) 106),(R u106 (R u100 Z1749 100) 106)⟩,⟨(R u113 Z2556 113),(R (R Z7298 u16 16) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u103 Z335 103),Z3886,(R u103 Z335 103),(R u103 Z335 103)⟩,⟨Z1254,Z4922,Z1254,Z1254⟩,⟨Z1966,(R (R Z6296 u16 16) u80 80),Z1966,Z1966⟩,⟨(R u56 Z2846 56),(R (R Z7483 u16 16) u80 80),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨Z537,Z4198,Z537,Z537⟩,⟨Z1402,Z5223,Z1402,Z1402⟩,⟨Z2203,Z6552,Z2203,Z2203⟩,⟨(R Z3183 u61 61),(R Z7842 u64 64),(R Z3183 u61 61),(R Z3183 u61 61)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3495,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z895,Z4446,Z895,Z895⟩,⟨(R u93 Z1535 93),Z5510,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R Z2456 u64 64),(R (R Z6939 u16 16) u80 80),(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨(R u65 Z221 65),Z3729,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u88 Z1122 88),Z4773,(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨(R u103 Z1809 103),Z6008,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u113 Z2605 113),(R (R Z7409 u16 16) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z4000,(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨Z1322,Z4954,Z1322,Z1322⟩,⟨(R u103 Z2025 103),(R (R Z6334 u16 16) u80 80),(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R u60 Z2959 60),Z7517,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨Z558,Z4246,Z558,Z558⟩,⟨Z1419,Z5259,Z1419,Z1419⟩,⟨Z2239,Z6620,Z2239,Z2239⟩,Z3306⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3531,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z936,Z4494,Z936,Z936⟩,⟨(R u93 Z1591 93),Z5557,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R Z2485 u80 80),(R Z7015 u64 64),(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨Z270,Z3773,Z270,Z270⟩,⟨Z1164,Z4807,Z1164,Z1164⟩,⟨(R u100 Z1860 100),Z6070,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R u113 Z2719 113),(R (R Z7439 u16 16) u80 80),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u65 Z440 65),Z4032,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1349,Z4985,Z1349,Z1349⟩,⟨(R u103 Z2065 103),Z6388,(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨(R u63 Z3011 63),(R Z7560 u64 64),(R u63 Z3011 63),(R u63 Z3011 63)⟩⟩,⟨⟨Z585,(R Z4294 u84 84),Z585,Z585⟩,⟨Z1442,(R Z5327 u84 84),Z1442,Z1442⟩,⟨(R u45 Z2297 45),(R Z6672 u64 64),(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3333⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3596,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z993,Z4599,Z993,Z993⟩,⟨(R u88 Z1650 88),Z5657,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u113 Z2521 113),(R (R Z7080 u16 16) u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z305,Z3861,Z305,Z305⟩,⟨(R u88 Z1184 88),Z4838,(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨(R u109 (R u103 Z1911 103) 109),Z6190,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2780,(R (R Z7462 u16 16) u80 80),Z2780,Z2780⟩⟩,⟨⟨(R u106 Z501 106),Z4078,(R u106 Z501 106),(R u106 Z501 106)⟩,⟨Z1380,Z5045,Z1380,Z1380⟩,⟨(R u106 Z2178 106),Z6500,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u60 Z3062 60),Z7708,(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨Z615,Z4345,Z615,Z615⟩,⟨(R u93 Z1484 93),(R Z5388 u84 84),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2324 109),(R (R Z6782 u16 16) u80 80),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3392⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3456,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z776,Z4401,Z776,Z776⟩,⟨(R u29 Z1504 29),Z5452,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2386 45),Z6834,(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨(R Z167 u36 36),Z3651,(R Z167 u36 36),(R Z167 u36 36)⟩,⟨(R u93 Z1083 93),Z4738,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u106 Z1755 106),Z5966,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u49 Z2576 49),(R Z7391 u64 64),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u103 Z342 103),Z3976,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R u93 Z1286 93),Z4928,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1974,(R (R Z6308 u16 16) u80 80),Z1974,Z1974⟩,⟨(R (R u56 (R Z2865 u24 24) 56) u64 64),(R (R (R Z7487 u16 16) u64 64) u80 80),(R (R u56 (R Z2865 u24 24) 56) u64 64),(R (R u56 (R Z2865 u24 24) 56) u64 64)⟩⟩,⟨⟨Z543,Z4207,Z543,Z543⟩,⟨Z1407,Z5230,Z1407,Z1407⟩,⟨Z2211,Z6578,Z2211,Z2211⟩,Z3199⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3501,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z901,Z4450,Z901,Z901⟩,⟨(R u29 Z1556 29),Z5519,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R Z6943 u16 16) u80 80),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨Z244,Z3739,Z244,Z244⟩,⟨(R u88 Z1132 88),Z4782,(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨(R u100 Z1848 100),Z6018,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u113 Z2615 113),(R (R Z7414 u16 16) u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u88 Z382 88),Z4006,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1330,Z4961,Z1330,Z1330⟩,⟨(R u103 Z2029 103),(R (R Z6344 u16 16) u80 80),(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u106 Z2978 106),Z7522,(R u106 Z2978 106),(R u106 Z2978 106)⟩⟩,⟨⟨Z562,(R Z4256 u84 84),Z562,Z562⟩,⟨(R u60 Z1423 60),Z5279,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u60 Z2248 60),Z6632,(R u60 Z2248 60),(R u60 Z2248 60)⟩,(R (R Z3314 u120 120) u127 127)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3540,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z959,Z4508,Z959,Z959⟩,⟨(R (R Z1627 u16 16) u24 24),Z5587,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u113 Z2508 113),Z7057,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z285,Z3827,Z285,Z285⟩,⟨(R Z1170 u24 24),Z4814,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R u100 Z1864 100),Z6084,(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨(R u56 Z2745 56),(R (R (R Z7443 u16 16) u64 64) u80 80),(R u56 Z2745 56),(R u56 Z2745 56)⟩⟩,⟨⟨Z459,Z4055,Z459,Z459⟩,⟨Z1355,Z4993,Z1355,Z1355⟩,⟨Z2083,Z6408,Z2083,Z2083⟩,⟨Z3045,Z7583,Z3045,Z3045⟩⟩,⟨⟨(R Z591 u16 16),(R Z4308 u84 84),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R (R Z1461 u84 84) u124 124),(R Z5334 u84 84),(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u61 61),Z6690,(R (R u45 (R Z2312 u13 13) 45) u61 61),(R (R u45 (R Z2312 u13 13) 45) u61 61)⟩,Z3341⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3616,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1003,Z4604,Z1003,Z1003⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5675,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2527 49),(R (R Z7191 u16 16) u80 80),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z317,Z3874,Z317,Z317⟩,⟨Z1193,Z4847,Z1193,Z1193⟩,⟨Z1928,Z6208,Z1928,Z1928⟩,⟨(R Z2784 u120 120),(R (R Z7468 u16 16) u80 80),(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨Z513,Z4097,Z513,Z513⟩,⟨Z1384,(R Z5199 u84 84),Z1384,Z1384⟩,⟨(R u106 Z2183 106),Z6510,(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨(R u60 Z3072 60),(R Z7722 u64 64),(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4350,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1488 93),Z5418,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨Z2329,(R (R Z6787 u16 16) u80 80),Z2329,Z2329⟩,Z3397⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3463,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4414,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 (R u14 Z1508 14) 29),Z5462,(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u109 Z2409 109),(R Z6877 u64 64),(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨Z178,Z3677,Z178,Z178⟩,⟨Z1102,Z4745,Z1102,Z1102⟩,⟨(R (R Z1787 u36 36) u39 39),Z5978,(R (R Z1787 u36 36) u39 39),(R (R Z1787 u36 36) u39 39)⟩,⟨(R u49 Z2587 49),(R (R Z7401 u16 16) u80 80),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u103 Z346 103),(R Z3986 u84 84),(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1304,(R Z4938 u84 84),Z1304,Z1304⟩,⟨(R u103 Z2007 103),(R (R Z6316 u16 16) u80 80),(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R Z2916 u61 61),Z7492,(R Z2916 u61 61),(R Z2916 u61 61)⟩⟩,⟨⟨Z547,Z4218,Z547,Z547⟩,⟨Z1411,Z5241,Z1411,Z1411⟩,⟨Z2221,Z6592,Z2221,Z2221⟩,Z3207⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3508,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z908,Z4464,Z908,Z908⟩,⟨(R u63 (R u29 Z1566 29) 63),Z5527,(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨Z2469,Z6948,Z2469,Z2469⟩⟩,⟨⟨(R u14 Z256 14),Z3759,(R u14 Z256 14),(R u14 Z256 14)⟩,⟨(R u88 Z1136 88),(R Z4790 u84 84),(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨(R u100 Z1852 100),(R Z6028 u64 64),(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨(R u60 (R u56 Z2639 56) 60),(R (R Z7419 u16 16) u80 80),(R u60 (R u56 Z2639 56) 60),(R u60 (R u56 Z2639 56) 60)⟩⟩,⟨⟨(R u88 Z391 88),Z4016,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1336,Z4968,Z1336,Z1336⟩,⟨(R u56 Z2046 56),Z6352,(R u56 Z2046 56),(R u56 Z2046 56)⟩,⟨(R u106 Z2991 106),Z7536,(R u106 Z2991 106),(R u106 Z2991 106)⟩⟩,⟨⟨Z567,(R Z4266 u84 84),Z567,Z567⟩,⟨Z1427,Z5301,Z1427,Z1427⟩,⟨(R (R Z2264 u36 36) u42 42),Z6644,(R (R Z2264 u36 36) u42 42),(R (R Z2264 u36 36) u42 42)⟩,Z3318⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3566,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z980,Z4532,Z980,Z980⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),Z5603,(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2512 113),(R (R Z7071 u16 16) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R Z294 u78 78),Z3832,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u88 Z1175 88),Z4821,(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨(R u100 Z1868 100),Z6114,(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨(R u56 Z2749 56),(R (R (R Z7452 u16 16) u64 64) u80 80),(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨(R u14 Z471 14),Z4065,(R u14 Z471 14),(R u14 Z471 14)⟩,⟨Z1359,Z5003,Z1359,Z1359⟩,⟨(R u109 Z2122 109),Z6426,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R Z3049 u124 124),Z7618,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z600,Z4318,Z600,Z600⟩,⟨(R (R Z1465 u84 84) u124 124),(R Z5347 u84 84),(R (R Z1465 u84 84) u124 124),(R (R Z1465 u84 84) u124 124)⟩,⟨(R u109 Z2316 109),(R Z6710 u64 64),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3359⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3620,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1010 u24 24),Z4675,(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5700,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2531 49),(R (R (R Z7201 u16 16) u64 64) u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R Z325 u39 39),Z3878,(R Z325 u39 39),(R Z325 u39 39)⟩,⟨(R u88 Z1235 88),Z4857,(R u88 Z1235 88),(R u88 Z1235 88)⟩,⟨Z1938,(R Z6232 u64 64),Z1938,Z1938⟩,⟨(R u63 (R u56 Z2789 56) 63),(R (R Z7474 u16 16) u80 80),(R u63 (R u56 Z2789 56) 63),(R u63 (R u56 Z2789 56) 63)⟩⟩,⟨⟨Z522,Z4103,Z522,Z522⟩,⟨Z1390,Z5209,Z1390,Z1390⟩,⟨(R u106 Z2187 106),Z6520,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R (R u60 Z3078 60) u64 64),Z7742,(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨(R (R u14 (R Z694 u13 13) 14) u16 16),Z4362,(R (R u14 (R Z694 u13 13) 14) u16 16),(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,⟨(R u93 Z1492 93),Z5425,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2337 45),(R (R (R Z6792 u16 16) u64 64) u80 80),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3417⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36401 ok36401)
