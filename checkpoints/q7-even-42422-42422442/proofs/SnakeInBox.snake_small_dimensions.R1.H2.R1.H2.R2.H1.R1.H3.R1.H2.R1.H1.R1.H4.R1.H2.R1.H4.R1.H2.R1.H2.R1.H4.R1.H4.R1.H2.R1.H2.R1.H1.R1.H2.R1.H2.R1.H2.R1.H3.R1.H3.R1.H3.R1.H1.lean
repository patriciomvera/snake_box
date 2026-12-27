import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1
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
private def s41436 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 140753864720572) (lf 127555697705016) (lf 57349)) (node (lf 118209782145171) (lf 878296495940796446) (lf 118209782145171) (lf 118209782145171)) (node (lf 12416639157) (lf 783713201815928862) (lf 12416639157) (lf 12416639157)) (node (lf 135804250415303) (lf 140749837656120) (lf 135804250415303) (lf 135804250415303))) (node (node (lf 7305658333200028598407) (lf 3359007) (lf 118761215803430) (lf 7305658333200028598407)) (node (lf 86441664369572064459407374) (lf 13087801422) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1597507) (lf 963865983540903982) (lf 1597507) (lf 1597507)) (node (lf 1810637) (lf 6124958618387998687240) (lf 1810637) (lf 1810637))) (node (node (lf 112710479093893) (lf 3408207) (lf 1062977069367787624) (lf 112710479093893)) (node (lf 3154485291) (lf 7822194185559232315408) (lf 3154485291) (lf 3154485291)) (node (lf 119310502109321) (lf 738675560167014408) (lf 119310502109321) (lf 119310502109321)) (node (lf 15906709733) (lf 140751984984072) (lf 15906709733) (lf 15906709733))) (node (node (lf 46730922074131) (lf 878297594512916496) (lf 46730922074131) (lf 46730922074131)) (node (lf 31339638579237) (lf 900825488791502872) (lf 31339638579237) (lf 31339638579237)) (node (lf 123709085556881) (lf 10403102742) (lf 123709085556881) (lf 123709085556881)) (node (lf 7449927759) (lf 107762072190996) (lf 7449927759) (lf 7449927759)))) (node (node (node (lf 1335435) (lf 2105537) (lf 127556637229126) (lf 1335435)) (node (lf 1261021641035644936) (lf 783720904101576748) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 1007679) (lf 1008911880251244574) (lf 1007679) (lf 1007679)) (node (lf 119311441764505) (lf 140750642700356) (lf 119311441764505) (lf 119311441764505))) (node (node (lf 84122371432581) (lf 3326247) (lf 1071971072872398904) (lf 84122371432581)) (node (lf 55528894341157) (lf 954875284275494988) (lf 55528894341157) (lf 55528894341157)) (node (lf 117111747322053) (lf 8265060178308352278580) (lf 117111747322053) (lf 117111747322053)) (node (lf 1843297) (lf 91268592222216) (lf 1843297) (lf 1843297))) (node (node (lf 25840603750407) (lf 3359067) (lf 1153052362329145452) (lf 25840603750407)) (node (lf 4094009357) (lf 918839886764146704) (lf 4094009357) (lf 4094009357)) (node (lf 5302214667) (lf 140747891343368) (lf 5302214667) (lf 5302214667)) (node (lf 7449927719) (lf 108861046964236) (lf 7449927719) (lf 7449927719))) (node (node (lf 86321931657363) (lf 810731500307120152) (lf 86321931657363) (lf 86321931657363)) (node (lf 101716973625493) (lf 864778000342958108) (lf 101716973625493) (lf 101716973625493)) (node (lf 16309215443) (lf 13154607172) (lf 16309215443) (lf 16309215443)) (node (lf 16309182643) (lf 140751448211476) (lf 16309182643) (lf 16309182643)))) (node (node (node (lf 9463472261) (lf 3178761) (lf 16376332404) (lf 9463472261)) (node (lf 972861642219094152) (lf 105564794544174) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 4094074909) (lf 864791195556429868) (lf 4094074909) (lf 4094074909)) (node (lf 778323) (lf 127557308735592) (lf 778323) (lf 778323))) (node (node (lf 13624254603) (lf 3506487) (lf 1098997069488488516) (lf 13624254603)) (node (lf 1368103) (lf 6420151563962208682000) (lf 1368103) (lf 1368103)) (node (lf 98531217821735768159698950) (lf 8265105215404137693238) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1153045214564942032) (lf 8781388844198808289288) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 783713206245908618) (lf 3359083) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 7449468967) (lf 7526974227183351070744) (lf 7449468967) (lf 7449468967)) (node (lf 114912724082829) (lf 1098963530625744908) (lf 114912724082829) (lf 114912724082829)) (node (lf 860263) (lf 140751985016844) (lf 860263) (lf 860263))) (node (node (lf 6641530511650192507012) (lf 1008889885857701912) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 30239992635415) (lf 7895990175650529263644) (lf 30239992635415) (lf 30239992635415)) (node (lf 134704738771155) (lf 16509747227) (lf 134704738771155) (lf 134704738771155)) (node (lf 2023543) (lf 936856484699471894) (lf 2023543) (lf 2023543)))) (node (node (node (lf 1543626759) (lf 3195157) (lf 9076545771971115532324) (lf 1543626759)) (node (lf 10478164998020038606868) (lf 105565330522147) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 12953575607) (lf 864790096179003438) (lf 12953575607) (lf 12953575607)) (node (lf 1663131) (lf 140753058881640) (lf 1663131) (lf 1663131))) (node (node (lf 42334217805837) (lf 3342661) (lf 1108004268877463622) (lf 42334217805837)) (node (lf 11208532105) (lf 7822122127965194256400) (lf 11208532105) (lf 11208532105)) (node (lf 1477237857281687560) (lf 963882476215320652) (lf 1477237857281687560) (lf 1477237857281687560)) (node (lf 1892515) (lf 1153029265873731592) (lf 1892515) (lf 1892515))) (node (node (lf 114358941237384) (lf 3506553) (lf 114358941237384) (lf 114358941237384)) (node (lf 385069) (lf 7895981166252251250712) (lf 385069) (lf 385069)) (node (lf 8707854109071898132620) (lf 1062934733740933134) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1941613) (lf 17181032462) (lf 1941613) (lf 1941613))) (node (node (lf 47832446984211) (lf 105563585798172) (lf 47832446984211) (lf 47832446984211)) (node (lf 135801968418983) (lf 1008911880117026844) (lf 135801968418983) (lf 135801968418983)) (node (lf 1761367) (lf 118758397141030) (lf 1761367) (lf 1761367)) (node (lf 7852597305) (lf 135250937036836) (lf 7852597305) (lf 7852597305))))) (node (node (node (node (lf 548883) (lf 17249001695) (lf 135252279214136) (lf 548883)) (node (lf 118209782145159) (lf 878301993499017246) (lf 118209782145159) (lf 118209782145159)) (node (lf 12416639129) (lf 7527082316872943042590) (lf 12416639129) (lf 12416639129)) (node (lf 118211661586583) (lf 118760410406980) (lf 118211661586583) (lf 118211661586583))) (node (node (lf 9739988966106397196292) (lf 3522847) (lf 140751985229862) (lf 9739988966106397196292)) (node (lf 999903581552459926) (lf 116561320345684) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 680003) (lf 7527091336166825705524) (lf 680003) (lf 680003)) (node (lf 6510338135) (lf 81372987424776) (lf 6510338135) (lf 6510338135))) (node (node (lf 7526974222789667537028) (lf 3539279) (lf 140753327751276) (lf 7526974222789667537028)) (node (lf 11611234443) (lf 7379481334988652527632) (lf 11611234443) (lf 11611234443)) (node (lf 128107132035209) (lf 828737106481709064) (lf 128107132035209) (lf 128107132035209)) (node (lf 16443613413) (lf 9003074032256896827400) (lf 16443613413) (lf 16443613413))) (node (node (lf 15944596496389) (lf 105562780491792) (lf 15944596496389) (lf 15944596496389)) (node (lf 64324987297813) (lf 963875883574804504) (lf 64324987297813) (lf 64324987297813)) (node (lf 123159329734800) (lf 891797948437413910) (lf 123159329734800) (lf 123159329734800)) (node (lf 131407344877742) (lf 127553281785876) (lf 131407344877742) (lf 131407344877742)))) (node (node (node (lf 7158066364012550996100) (lf 3187075) (lf 135253218738246) (lf 7158066364012550996100)) (node (lf 1261038683667202056) (lf 105564659351587) (lf 1261038683667202056) (lf 1261038683667202056)) (node (lf 1548467) (lf 963857187447881758) (lf 1548467) (lf 1548467)) (node (lf 123709622493385) (lf 118760544362566) (lf 123709622493385) (lf 123709622493385))) (node (node (lf 110511187370117) (lf 3244337) (lf 972886384317087812) (lf 110511187370117)) (node (lf 10773348927598900822020) (lf 116561319460942) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 117111747289221) (lf 8265105214304626065460) (lf 117111747289221) (lf 117111747289221)) (node (lf 193520556818524) (lf 13959757832) (lf 193520556818524) (lf 193520556818524))) (node (node (lf 81604190059559036492267526) (lf 3318163) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 130303739125925) (lf 1008911879311720464) (lf 130303739125925) (lf 130303739125925)) (node (lf 1679437) (lf 10403020812) (lf 1679437) (lf 1679437)) (node (lf 16040927463) (lf 129751768203276) (lf 16040927463) (lf 16040927463))) (node (node (lf 117108525670547) (lf 105564056256536) (lf 117108525670547) (lf 117108525670547)) (node (lf 134702322458773) (lf 7895918118056491204636) (lf 134702322458773) (lf 134702322458773)) (node (lf 1744981) (lf 1703963) (lf 1744981) (lf 1744981)) (node (lf 7852679221) (lf 108861718052886) (lf 7852679221) (lf 7852679221)))) (node (node (node (lf 10000375941) (lf 3293449) (lf 130857453863016) (lf 10000375941)) (node (lf 972878684850651272) (lf 918841538044854318) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 12953559197) (lf 105564659630124) (lf 12953559197) (lf 12953559197)) (node (lf 679963) (lf 127557845606504) (lf 679963) (lf 679963))) (node (node (lf 7453250302387237781643) (lf 3359035) (lf 1153051260133146692) (lf 7453250302387237781643)) (node (lf 10847144912192639614982) (lf 7379382255796850196496) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1035945575462789314) (lf 963880284305670216) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 942181) (lf 7305658325498614562824) (lf 942181) (lf 942181))) (node (node (lf 9346855575561) (lf 3375473) (lf 9346855575561) (lf 9346855575561)) (node (lf 91277957943849737030778894) (lf 8264843990133075312664) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 121510062301381) (lf 698140415144149006) (lf 121510062301381) (lf 121510062301381)) (node (lf 15638241481) (lf 90169483231246) (lf 15638241481) (lf 15638241481))) (node (node (lf 7822230220957683957892) (lf 878288799225069596) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 93696104730989123407855654) (lf 7527082315773431414812) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 121510599237781) (lf 747687708499165220) (lf 121510599237781) (lf 121510599237781)) (node (lf 7986798647) (lf 1108004265656238102) (lf 7986798647) (lf 7986798647)))) (node (node (node (lf 4764917767) (lf 3277079) (lf 972886382169604132) (lf 4764917767)) (node (lf 121506572181645) (lf 954863182198366262) (lf 121506572181645) (lf 121506572181645)) (node (lf 12819292335) (lf 864791195690647598) (lf 12819292335) (lf 12819292335)) (node (lf 6510321741) (lf 140753327317100) (lf 6510321741) (lf 6510321741))) (node (node (lf 95117487743115) (lf 3293511) (lf 9076843028238220197958) (lf 95117487743115)) (node (lf 15637733513) (lf 6641539514444890226704) (lf 15637733513) (lf 15637733513)) (node (lf 128106595147973) (lf 85221547401228) (lf 128106595147973) (lf 128106595147973)) (node (lf 1990851) (lf 9002902895471056437256) (lf 1990851) (lf 1990851))) (node (node (lf 3422740499) (lf 3416479) (lf 3422740499) (lf 3422740499)) (node (lf 1466419) (lf 864786796167675928) (lf 1466419) (lf 1466419)) (node (lf 43435743043599) (lf 140747891392526) (lf 43435743043599) (lf 43435743043599)) (node (lf 13429720636300764741676) (lf 1062963870799069198) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 84023517546404981246148614) (lf 918841536836894748) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 9076653869361651925158) (lf 7896125283639350624284) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 65426780905495) (lf 1098969578946330662) (lf 65426780905495) (lf 65426780905495)) (node (lf 206715971502136) (lf 13960003622) (lf 206715971502136) (lf 206715971502136))))) (node (node (node (node (lf 1204357) (lf 17248805055) (lf 14497120324) (lf 1204357)) (node (lf 7896026202252887867526) (lf 107215269904414) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 12953526425) (lf 864791194616905758) (lf 12953526425) (lf 12953526425)) (node (lf 9076798002144061571270) (lf 1062957274601717828) (lf 9076798002144061571270) (lf 9076798002144061571270))) (node (node (lf 9740205143287027277830) (lf 3260709) (lf 936856486981173304) (lf 9740205143287027277830)) (node (lf 319523) (lf 117660831973462) (lf 319523) (lf 319523)) (node (lf 1728707) (lf 918839889180065844) (lf 1728707) (lf 1728707)) (node (lf 6376054815) (lf 936830095480487944) (lf 6376054815) (lf 6376054815))) (node (node (lf 7527046286980976582788) (lf 3473749) (lf 1071984269159415912) (lf 7527046286980976582788)) (node (lf 8633859947400709554314) (lf 7895990169053459496976) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 8560262138234951729288) (lf 114358337101832) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16443547813) (lf 78074720927756) (lf 16443547813) (lf 16443547813))) (node (node (lf 46730922074117) (lf 1008885487811190800) (lf 46730922074117) (lf 46730922074117)) (node (lf 93091568025198314593222676) (lf 963853888912998424) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 5839167571) (lf 1071941933532561430) (lf 5839167571) (lf 5839167571)) (node (lf 893033) (lf 17181081620) (lf 893033) (lf 893033)))) (node (node (node (lf 2483101701) (lf 3260675) (lf 15839395948) (lf 2483101701)) (node (lf 101715094462601) (lf 900827139401121836) (lf 101715094462601) (lf 101715094462601)) (node (lf 1564843) (lf 6641611587432091074604) (lf 1564843) (lf 1564843)) (node (lf 1008925627905638600) (lf 1071965573368102982) (lf 1008925627905638600) (lf 1008925627905638600))) (node (node (lf 13490069641) (lf 3391797) (lf 1062963874422947908) (lf 13490069641)) (node (lf 15369347237) (lf 963886874261880899) (lf 15369347237) (lf 15369347237)) (node (lf 8412670170696942895236) (lf 954868686333313078) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 141302345490649) (lf 130851011411976) (lf 141302345490649) (lf 141302345490649))) (node (node (lf 87420906365063) (lf 3473761) (lf 87420906365063) (lf 87420906365063)) (node (lf 846771849111306380) (lf 963849490866487312) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 12249124504285601153092) (lf 828747552983023628) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 16577847527) (lf 17181016076) (lf 16577847527) (lf 16577847527))) (node (node (lf 117108525703317) (lf 918817891968114712) (lf 117108525703317) (lf 117108525703317)) (node (lf 9002839869819446395028) (lf 7527046286976412385308) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 64327135043605) (lf 1769595) (lf 64327135043605) (lf 64327135043605)) (node (lf 16443662549) (lf 129752439291926) (lf 16443662549) (lf 16443662549)))) (node (node (node (lf 13221666949) (lf 3195149) (lf 134156257230956) (lf 13221666949)) (node (lf 221203) (lf 1008913530592428078) (lf 221203) (lf 221203)) (node (lf 1548469) (lf 7527172396562072010796) (lf 1548469) (lf 1548469)) (node (lf 1810643) (lf 134154915111028) (lf 1810643) (lf 1810643))) (node (node (lf 42333143932939) (lf 3522875) (lf 1062963874557165638) (lf 42333143932939)) (node (lf 12282290311) (lf 5829873768000938803216) (lf 12282290311) (lf 12282290311)) (node (lf 1035945575395639430) (lf 963882483328925772) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1892581) (lf 9076545756577952743432) (lf 1892581) (lf 1892581))) (node (node (lf 1224988445433233416) (lf 3506547) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 131403384938639) (lf 7526983234382605828120) (lf 131403384938639) (lf 131403384938639)) (node (lf 121510062301325) (lf 747682759824424974) (lf 121510062301325) (lf 121510062301325)) (node (lf 109412288176133265261412394) (lf 108861181181966) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 47830433718291) (lf 878297595318222876) (lf 47830433718291) (lf 47830433718291)) (node (lf 101717107957927) (lf 819740899323330588) (lf 101717107957927) (lf 101717107957927)) (node (lf 121510330671253) (lf 118758262923300) (lf 121510330671253) (lf 121510330671253)) (node (lf 16577880247) (lf 101166076067876) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 11208302727) (lf 3424537) (lf 140751985213476) (lf 11208302727)) (node (lf 990895282651873420) (lf 109964048269379) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1564847) (lf 900825490267897902) (lf 1564847) (lf 1564847)) (node (lf 6241755165) (lf 1108019659154571380) (lf 6241755165) (lf 6241755165))) (node (node (lf 112711552835723) (lf 3457353) (lf 1153052359779008582) (lf 112711552835723)) (node (lf 15637880969) (lf 711647911196475408) (lf 15637880969) (lf 15637880969)) (node (lf 114912455614601) (lf 129752774959212) (lf 114912455614601) (lf 114912455614601)) (node (lf 7852597349) (lf 1062963870396416008) (lf 7852597349) (lf 7852597349))) (node (node (lf 14161191059) (lf 13087801379) (lf 14161191059) (lf 14161191059)) (node (lf 12282405043) (lf 864790094702608408) (lf 12282405043) (lf 12282405043)) (node (lf 12322920488879339946054) (lf 828747553519894548) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 15906676941) (lf 1153049057485979662) (lf 15906676941) (lf 15906676941))) (node (node (lf 87421443301511) (lf 954848888547205148) (lf 87421443301511) (lf 87421443301511)) (node (lf 9076653868811560468630) (lf 8265096193911231774748) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12618104419007622332438) (lf 882806692436803640) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 17248985309) (lf 130853024677926) (lf 17248985309) (lf 17248985309))))) (node (node (node (node (lf 1204359) (lf 140753998954686) (lf 135253084520516) (lf 1204359)) (node (lf 13745439023113) (lf 954849988058832926) (lf 13745439023113) (lf 13745439023113)) (node (lf 499755) (lf 918839887703670814) (lf 499755) (lf 499755)) (node (lf 9076798002144061472918) (lf 1107993270875504708) (lf 9076798002144061472918) (lf 9076798002144061472918))) (node (node (lf 110510650499207) (lf 3211559) (lf 8560181064089500958776) (lf 110510650499207)) (node (lf 1400995) (lf 123158390112352) (lf 1400995) (lf 1400995)) (node (lf 97926090784102505085681668) (lf 1008911881727639604) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15101321375) (lf 6124994647185017716744) (lf 15101321375) (lf 15101321375))) (node (node (lf 43433863553039) (lf 3424599) (lf 140753462034542) (lf 43433863553039)) (node (lf 24741897609229) (lf 7896017190651223769104) (lf 24741897609229) (lf 24741897609229)) (node (lf 5302231115) (lf 1062934733338279944) (lf 5302231115) (lf 5302231115)) (node (lf 7047274567) (lf 90169349013516) (lf 7047274567) (lf 7047274567))) (node (node (lf 46732801187861) (lf 711652308504789016) (lf 46732801187861) (lf 46732801187861)) (node (lf 99517816152213) (lf 8265105198911463276568) (lf 99517816152213) (lf 99517816152213)) (node (lf 5839151123) (lf 11141341222) (lf 5839151123) (lf 5839151123)) (node (lf 16443662547) (lf 936856484565254164) (lf 16443662547) (lf 16443662547)))) (node (node (node (lf 4630618117) (lf 3449251) (lf 2097360) (lf 4630618117)) (node (lf 119307280490633) (lf 954857684640227372) (lf 119307280490633) (lf 119307280490633)) (node (lf 1400987) (lf 864790096044785708) (lf 1400987) (lf 1400987)) (node (lf 1008925627771322520) (lf 140750777180230) (lf 1008925627771322520) (lf 1008925627771322520))) (node (node (lf 1006739467) (lf 3522869) (lf 140751448604740) (lf 1006739467)) (node (lf 99517413499013) (lf 1008923977362178134) (lf 99517413499013) (lf 99517413499013)) (node (lf 56630687899719) (lf 7822338321638029361206) (lf 56630687899719) (lf 56630687899719)) (node (lf 141302345474257) (lf 6125057697579801018376) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 96217938911367) (lf 3162467) (lf 96217938911367) (lf 96217938911367)) (node (lf 8707709974640019669132) (lf 6346382606463792283672) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 100344827939107644646129676) (lf 118757658820620) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16577781927) (lf 972885281047347212) (lf 16577781927) (lf 16577781927))) (node (node (lf 99516339626117) (lf 954846689523949592) (lf 99516339626117) (lf 99516339626117)) (node (lf 31339772796951) (lf 6641611578635998052380) (lf 31339772796951) (lf 31339772796951)) (node (lf 12544308434414017740820) (lf 15838699628) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 16443547829) (lf 17181098006) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 1006706695) (lf 3244303) (lf 17181818990) (lf 1006706695)) (node (lf 1269899) (lf 107215270084660) (lf 1269899) (lf 1269899)) (node (lf 1564735) (lf 1008900880974069804) (lf 1564735) (lf 1564735)) (node (lf 1827019) (lf 1071984265065775208) (lf 1827019) (lf 1827019))) (node (node (lf 42334217707533) (lf 3195205) (lf 140751448621126) (lf 42334217707533)) (node (lf 127005875364007) (lf 6715317483540607893520) (lf 127005875364007) (lf 127005875364007)) (node (lf 57729259986953) (lf 123158187999310) (lf 57729259986953) (lf 57729259986953)) (node (lf 1876131) (lf 936849886690082824) (lf 1876131) (lf 1876131))) (node (node (lf 114908697043081) (lf 3309943) (lf 114908697043081) (lf 114908697043081)) (node (lf 1071961176664260750) (lf 6715389545532692463640) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 130305886822541) (lf 114359612325902) (lf 130305886822541) (lf 130305886822541)) (node (lf 16040943819) (lf 129751902421006) (lf 16040943819) (lf 16040943819))) (node (node (lf 47830433718279) (lf 819740897712562204) (lf 47830433718279) (lf 47830433718279)) (node (lf 135802505339063) (lf 918839887569453084) (lf 135802505339063) (lf 135802505339063)) (node (lf 9003002018649834406036) (lf 140748495478820) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1112522164304265398) (lf 127554355527716) (lf 1112522164304265398) (lf 1112522164304265398)))) (node (node (node (lf 13355835527) (lf 3391773) (lf 972885282792177702) (lf 13355835527)) (node (lf 10551816850382935736334) (lf 112163071557699) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 1153027620231151800) (lf 963875885051199534) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 15101304989) (lf 8707493781512778776584) (lf 15101304989) (lf 15101304989))) (node (node (lf 95118293082253) (lf 3457357) (lf 130856380924014) (lf 95118293082253)) (node (lf 1044936279761125512) (lf 6715389541134645952528) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 119311039013061) (lf 698136016694919176) (lf 119311039013061) (lf 119311039013061)) (node (lf 7315693605) (lf 140751448113160) (lf 7315693605) (lf 7315693605))) (node (node (lf 7748434236364146507923) (lf 878287698908119056) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16308953267) (lf 7527091320773662916632) (lf 16308953267) (lf 16308953267)) (node (lf 12322920488879339913230) (lf 118757658886164) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 1067481769849749676) (lf 82473304375316) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 118207768879239) (lf 963877533110681628) (lf 118207768879239) (lf 118207768879239)) (node (lf 3825655833) (lf 864785697058684958) (lf 3825655833) (lf 3825655833)) (node (lf 135804250415315) (lf 114361558589496) (lf 135804250415315) (lf 135804250415315)) (node (lf 16443613373) (lf 107764488110136) (lf 16443613373) (lf 16443613373)))))) (node (node (node (node (node (lf 90117) (lf 140753327849660) (lf 129754720993336) (lf 90117)) (node (lf 100615985488007) (lf 783715955963707422) (lf 100615985488007) (lf 100615985488007)) (node (lf 101717107974297) (lf 8264925058224903012382) (lf 101717107974297) (lf 101717107974297)) (node (lf 119311441649815) (lf 891820488761327684) (lf 119311441649815) (lf 119311441649815))) (node (node (lf 1122313) (lf 3408159) (lf 1062963872409681958) (lf 1122313)) (node (lf 105014031999119) (lf 116561118134307) (lf 105014031999119) (lf 105014031999119)) (node (lf 565315) (lf 1008901980485697582) (lf 565315) (lf 565315)) (node (lf 14832738461) (lf 972855593964519432) (lf 14832738461) (lf 14832738461))) (node (node (lf 112711552835717) (lf 3440975) (lf 1071984268622545000) (lf 112711552835717)) (node (lf 7181017131) (lf 7895981161854204739600) (lf 7181017131) (lf 7181017131)) (node (lf 128106595131529) (lf 747682759421771784) (lf 128106595131529) (lf 128106595131529)) (node (lf 16443580645) (lf 8707908112678497615880) (lf 16443580645) (lf 16443580645))) (node (node (lf 29139004465171) (lf 878300893047848976) (lf 29139004465171) (lf 29139004465171)) (node (lf 31339638464533) (lf 918839887301017624) (lf 31339638464533) (lf 31339638464533)) (node (lf 123709085524113) (lf 738675561106538518) (lf 123709085524113) (lf 123709085524113)) (node (lf 7449731119) (lf 108861583835156) (lf 7449731119) (lf 7449731119)))) (node (node (node (lf 1597579) (lf 17248821441) (lf 129755660517446) (lf 1597579)) (node (lf 1261038683667218452) (lf 878297596391964716) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 417819) (lf 918821190637289502) (lf 417819) (lf 417819)) (node (lf 123709622509769) (lf 114362498113606) (lf 123709622509769) (lf 123709622509769))) (node (node (lf 9731907717) (lf 3522861) (lf 140751448506424) (lf 9731907717)) (node (lf 10773132750418740527108) (lf 963882476215304259) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 112713432342661) (lf 963869282075787316) (lf 112713432342661) (lf 112713432342661)) (node (lf 193520556818524) (lf 101164197019656) (lf 193520556818524) (lf 193520556818524))) (node (node (lf 43432789794823) (lf 3391835) (lf 43432789794823) (lf 43432789794823)) (node (lf 7315234829) (lf 105562780581904) (lf 7315234829) (lf 7315234829)) (node (lf 15772262603) (lf 698136016963354636) (lf 15772262603) (lf 15772262603)) (node (lf 7986798663) (lf 13959790604) (lf 7986798663) (lf 7986798663))) (node (node (lf 99516071190675) (lf 819738699561877528) (lf 99516071190675) (lf 99516071190675)) (node (lf 134702591025317) (lf 7526983236581629083676) (lf 134702591025317) (lf 134702591025317)) (node (lf 14430134419) (lf 13154345028) (lf 14430134419) (lf 14430134419)) (node (lf 1108019665060905138) (lf 140751985082388) (lf 1108019665060905138) (lf 1108019665060905138)))) (node (node (node (lf 10000343173) (lf 3211529) (lf 16510550134) (lf 10000343173)) (node (lf 972878684850667668) (lf 105564793757742) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 4094009373) (lf 8264961094718503436332) (lf 4094009373) (lf 4094009373)) (node (lf 778315) (lf 129756331991148) (lf 778315) (lf 778315))) (node (node (lf 11476787339) (lf 3522871) (lf 140751985475652) (lf 11476787339)) (node (lf 10846928735012479320070) (lf 6641512492847125954576) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 127008023060679) (lf 918844288031883336) (lf 127008023060679) (lf 127008023060679)) (node (lf 1153045214564909264) (lf 9002749773083725561864) (lf 1153045214564909264) (lf 1153045214564909264))) (node (node (lf 783713206245908614) (lf 3391851) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 7449468943) (lf 702645109988229144) (lf 7449468943) (lf 7449468943)) (node (lf 130305886871749) (lf 1107970729880502284) (lf 130305886871749) (lf 130305886871749)) (node (lf 860261) (lf 1153049057351761932) (lf 860261) (lf 860261))) (node (node (lf 7822122132367603810436) (lf 1008913529116033048) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 34638307581975) (lf 8264925057125391384604) (lf 34638307581975) (lf 34638307581975)) (node (lf 119311307530389) (lf 16510050422) (lf 119311307530389) (lf 119311307530389)) (node (lf 7986896983) (lf 1062963871335940118) (lf 7986896983) (lf 7986896983)))) (node (node (node (lf 2617368583) (lf 3277077) (lf 1153022670682914852) (lf 2617368583)) (node (lf 10478164998020038606860) (lf 105565331415094) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 12953575599) (lf 7527082325669036064814) (lf 12953575599) (lf 12953575599)) (node (lf 999920077649821850) (lf 1071986464089030764) (lf 999920077649821850) (lf 999920077649821850))) (node (node (lf 81000833945388945089052676) (lf 3162439) (lf 140751985492038) (lf 81000833945388945089052676)) (node (lf 15637733541) (lf 7895909104260166680592) (lf 15637733541) (lf 15637733541)) (node (lf 1477237857281671176) (lf 1008918473160114252) (lf 1477237857281671176) (lf 1477237857281671176)) (node (lf 1990891) (lf 936857583271591944) (lf 1990891) (lf 1990891))) (node (node (lf 114358941221000) (lf 3539321) (lf 114358941221000) (lf 114358941221000)) (node (lf 385041) (lf 8264916047727113371672) (lf 385041) (lf 385041)) (node (lf 8707854107422429315212) (lf 1071941932995690510) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7315742797) (lf 8781388847497343172622) (lf 7315742797) (lf 7315742797))) (node (node (lf 30238650327047) (lf 107215269888028) (lf 30238650327047) (lf 30238650327047)) (node (lf 135801968418967) (lf 8265042150715703230492) (lf 135801968418967) (lf 135801968418967)) (node (lf 65426781003847) (lf 1044926383417786406) (lf 65426781003847) (lf 65426781003847)) (node (lf 206716105818216) (lf 17181212708) (lf 206716105818216) (lf 206716105818216))))) (node (node (node (node (lf 77978150488493595035746308) (lf 17249001663) (lf 17181376568) (lf 77978150488493595035746308)) (node (lf 6715326495144419672198) (lf 105563719753758) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12953526453) (lf 810734799580200990) (lf 12953526453) (lf 12953526453)) (node (lf 135804116164759) (lf 118760410144836) (lf 135804116164759) (lf 135804116164759))) (node (node (lf 79791760533807327459983364) (lf 3178789) (lf 1153051258119880742) (lf 79791760533807327459983364)) (node (lf 999903581552459918) (lf 117660629778467) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1614019) (lf 7896026217641687826484) (lf 1614019) (lf 1614019)) (node (lf 6510338127) (lf 6051198663690790535176) (lf 6510338127) (lf 6510338127))) (node (node (lf 7527046280383705464964) (lf 3375445) (lf 1108016364176457838) (lf 7527046280383705464964)) (node (lf 15772000427) (lf 7527055287578597376016) (lf 15772000427) (lf 15772000427)) (node (lf 128107668906121) (lf 882790748243132424) (lf 128107668906121) (lf 128107668906121)) (node (lf 15906676933) (lf 1153051256106614792) (lf 15906676933) (lf 15906676933))) (node (node (lf 29139004497941) (lf 107215269789712) (lf 29139004497941) (lf 29139004497941)) (node (lf 93089501971846011145191444) (lf 1008911879848591384) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 123159329702032) (lf 114359612391446) (lf 123159329702032) (lf 123159329702032)) (node (lf 7449976937) (lf 129752305074196) (lf 7449976937) (lf 7449976937)))) (node (node (node (lf 1089541) (lf 3195139) (lf 17181491270) (lf 1089541)) (node (lf 84122774184073) (lf 105564660326444) (lf 84122774184073) (lf 84122774184073)) (node (lf 1548459) (lf 1008893184392675358) (lf 1548459) (lf 1548459)) (node (lf 123709622493337) (lf 1044943975603830854) (lf 123709622493337) (lf 123709622493337))) (node (node (lf 13490004101) (lf 3309873) (lf 1153030369411907652) (lf 13490004101)) (node (lf 88255274414894044026257412) (lf 117653516173379) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 8412670172896167502018) (lf 900825490804768822) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 23623114846) (lf 14496628744) (lf 23623114846) (lf 23623114846))) (node (node (lf 81605370723237347941498886) (lf 3375457) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 130303739125901) (lf 7896107262643771342864) (lf 130303739125901) (lf 130303739125901)) (node (lf 59928551710789) (lf 9396248588) (lf 59928551710789) (lf 59928551710789)) (node (lf 16577798375) (lf 130851279847436) (lf 16577798375) (lf 16577798375))) (node (node (lf 117110136283283) (lf 105563317362712) (lf 117110136283283) (lf 117110136283283)) (node (lf 6936804533563976614036) (lf 8264852999531353325596) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 64327135158341) (lf 1704091) (lf 64327135158341) (lf 64327135158341)) (node (lf 7852564533) (lf 13959872534) (lf 7852564533) (lf 7852564533)))) (node (node (node (lf 11074117765) (lf 3326217) (lf 135255500439656) (lf 11074117765)) (node (lf 1269787) (lf 95668451000366) (lf 1269787) (lf 1269787)) (node (lf 1581245) (lf 954868685662224428) (lf 1581245) (lf 1581245)) (node (lf 1007691) (lf 129756868599916) (lf 1007691) (lf 1007691))) (node (node (lf 1155085) (lf 3391803) (lf 1153052359644790852) (lf 1155085)) (node (lf 12282355879) (lf 684626313432203280) (lf 12282355879) (lf 12282355879)) (node (lf 963880284776317062) (lf 1008916280579457096) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 942183) (lf 936839991085285384) (lf 942183) (lf 942183))) (node (node (lf 1140973581) (lf 3441009) (lf 1140973581) (lf 1140973581)) (node (lf 96218744414351) (lf 6346391613663047041048) (lf 96218744414351) (lf 96218744414351)) (node (lf 130306155323589) (lf 10403037198) (lf 130306155323589) (lf 130306155323589)) (node (lf 128108541542600) (lf 91268994875406) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 7822230220957885309060) (lf 774708756574732316) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 93696104730989123407855638) (lf 8264952078723155656732) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 134704738771141) (lf 828752501791981604) (lf 134704738771141) (lf 134704738771141)) (node (lf 7986667575) (lf 140751985098774) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 4765048839) (lf 3326231) (lf 9002902910864219226148) (lf 4765048839)) (node (lf 846763051944411276) (lf 963877534855512118) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 12819292319) (lf 7527091332868290822190) (lf 12819292319) (lf 12819292319)) (node (lf 6510321693) (lf 1099009161364930670) (lf 6510321693) (lf 6510321693))) (node (node (lf 112709673787531) (lf 3342663) (lf 1153049061244076102) (lf 112709673787531)) (node (lf 12416491657) (lf 864777999537651728) (lf 12416491657) (lf 12416491657)) (node (lf 110514274869385) (lf 90170356359204) (lf 110514274869385) (lf 110514274869385)) (node (lf 1990819) (lf 1153030365385375752) (lf 1990819) (lf 1990819))) (node (node (lf 82814444134824463330082835) (lf 3383707) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 3691421747) (lf 7895990173451506008088) (lf 3691421747) (lf 3691421747)) (node (lf 61029271330887) (lf 10403086356) (lf 61029271330887) (lf 61029271330887)) (node (lf 15906726093) (lf 1071971070053826574) (lf 15906726093) (lf 15906726093))) (node (node (lf 87421443301523) (lf 89620667285532) (lf 87421443301523) (lf 87421443301523)) (node (lf 9076653869361651925142) (lf 8265060165114212745244) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12618104422856248672326) (lf 1098969576798847014) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 1007731) (lf 14496874534) (lf 1007731) (lf 1007731))))) (node (node (node (node (lf 1335429) (lf 16577847487) (lf 127556503011396) (lf 1335429)) (node (lf 7896026205551489900678) (lf 918821190502998046) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 864792845495992472) (lf 7527091324072197799966) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 8191327264458147414166) (lf 1071964473856475204) (lf 8191327264458147414166) (lf 8191327264458147414166))) (node (node (lf 9740205143287027277828) (lf 3309861) (lf 8560172056890246201400) (lf 9740205143287027277828)) (node (lf 417827) (lf 123158187999267) (lf 417827) (lf 417827)) (node (lf 1613893) (lf 105565196501044) (lf 1613893) (lf 1613893)) (node (lf 6375989279) (lf 8707529810309797806088) (lf 6375989279) (lf 6375989279))) (node (node (lf 1171471) (lf 3539285) (lf 140753059381352) (lf 1171471)) (node (lf 1417261) (lf 864790094165737488) (lf 1417261) (lf 1417261)) (node (lf 8560262142083443769480) (lf 118757658787848) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 15369543845) (lf 81373255860236) (lf 15369543845) (lf 15369543845))) (node (node (lf 46732801155093) (lf 1008913528579162128) (lf 46732801155093) (lf 46732801155093)) (node (lf 101716973740197) (lf 1008889885857792024) (lf 101716973740197) (lf 101716973740197)) (node (lf 7718215763) (lf 140747555692566) (lf 7718215763) (lf 7718215763)) (node (lf 202317522370664) (lf 8707601874500905631764) (lf 202317522370664) (lf 202317522370664)))) (node (node (node (lf 4630585349) (lf 3293443) (lf 15973613678) (lf 4630585349)) (node (lf 119307280507017) (lf 918828892922937388) (lf 119307280507017) (lf 119307280507017)) (node (lf 1564827) (lf 864786797509853228) (lf 1564827) (lf 1564827)) (node (lf 1008925627905638552) (lf 1098987171132375110) (lf 1008925627905638552) (lf 1008925627905638552))) (node (node (lf 13490135177) (lf 3424565) (lf 1071971073677705284) (lf 13490135177)) (node (lf 12148056197) (lf 1008922871206674499) (lf 12148056197) (lf 12148056197)) (node (lf 8412670172895966150788) (lf 963875885588070454) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 141302345490641) (lf 134149546344456) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 96216999387271) (lf 3490145) (lf 96216999387271) (lf 96216999387271)) (node (lf 1062952877763674276) (lf 7896161305839299887120) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 12249052438445024641036) (lf 882790748511567884) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 16040911047) (lf 936838891842076684) (lf 16040911047) (lf 16040911047))) (node (node (lf 99516071190661) (lf 918841536568459288) (lf 99516071190661) (lf 99516071190661)) (node (lf 9002857884217955877012) (lf 774704903049543708) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 12544308438262509879364) (lf 15570526312) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 16443662517) (lf 130851950936086) (lf 16443662517) (lf 16443662517)))) (node (node (node (lf 13221798021) (lf 3244301) (lf 135255768875116) (lf 13221798021)) (node (lf 1286299) (lf 105565196288035) (lf 1286299) (lf 1286299)) (node (lf 12684992669) (lf 918828887218683948) (lf 12684992669) (lf 12684992669)) (node (lf 1810635) (lf 135254427000950) (lf 1810635) (lf 1810635))) (node (node (lf 42334217674763) (lf 3350935) (lf 1071971073811923014) (lf 42334217674763)) (node (lf 15503646887) (lf 6346382602065745772560) (lf 15503646887) (lf 15503646887)) (node (lf 1646665) (lf 1008918479602712652) (lf 1646665) (lf 1646665)) (node (lf 1925349) (lf 1153012773199069192) (lf 1925349) (lf 1925349))) (node (node (lf 79724190736521) (lf 3277173) (lf 79724190736521) (lf 79724190736521)) (node (lf 855780147877691534) (lf 711652309242986520) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 130306155323533) (lf 828747553117241358) (lf 130306155323533) (lf 130306155323533)) (node (lf 16040960235) (lf 13959806990) (lf 16040960235) (lf 16040960235))) (node (node (lf 17044108140551) (lf 810737553593761820) (lf 17044108140551) (lf 17044108140551)) (node (lf 101717107957911) (lf 7896026204447548293148) (lf 101717107957911) (lf 101717107957911)) (node (lf 134704470204565) (lf 1044925283906158628) (lf 134704470204565) (lf 134704470204565)) (node (lf 16577781975) (lf 107763145932836) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 13355786375) (lf 3490073) (lf 1153052357497307172) (lf 13355786375)) (node (lf 8117414155484147122316) (lf 109964250579016) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1564831) (lf 918839888777412654) (lf 1564831) (lf 1564831)) (node (lf 15101305045) (lf 140753864188020) (lf 15101305045) (lf 15101305045))) (node (node (lf 86321394720901) (lf 3375437) (lf 1153056757825585222) (lf 86321394720901)) (node (lf 101166211170440) (lf 7895918111459421437968) (lf 101166211170440) (lf 101166211170440)) (node (lf 128107668906183) (lf 130852286586990) (lf 128107668906183) (lf 128107668906183)) (node (lf 7047258181) (lf 1071971069651173384) (lf 7047258181) (lf 7047258181))) (node (node (lf 12013723795) (lf 116561319460899) (lf 12013723795) (lf 12013723795)) (node (lf 12148170899) (lf 7896017195049270280216) (lf 12148170899) (lf 12148170899)) (node (lf 12322848423038629232654) (lf 882790749048438804) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 15906676909) (lf 1153051256509267982) (lf 15906676909) (lf 15906676909))) (node (node (lf 100615985504407) (lf 954870333855924252) (lf 100615985504407) (lf 100615985504407)) (node (lf 1515577) (lf 8265105201110486532124) (lf 1515577) (lf 1515577)) (node (lf 12618104422856248573974) (lf 882806690289319992) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 17248985277) (lf 134151559610406) (lf 17248985277) (lf 17248985277))))) (node (node (node (node (lf 1335431) (lf 140753462083774) (lf 17181474884) (lf 1335431)) (node (lf 31337759301653) (lf 963857187447791646) (lf 31337759301653) (lf 31337759301653)) (node (lf 1007677) (lf 105563720106014) (lf 1007677) (lf 1007677)) (node (lf 9076798001593970114710) (lf 1107993268728021060) (lf 9076798001593970114710) (lf 9076798001593970114710))) (node (node (lf 10268778631) (lf 3227943) (lf 118761215950904) (lf 10268778631)) (node (lf 1466531) (lf 954873085252239432) (lf 1466531) (lf 1466531)) (node (lf 97926681079912863791333380) (lf 918833285265195060) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1827031) (lf 7305586267904576503816) (lf 1827031) (lf 1827031))) (node (node (lf 25840603750411) (lf 3473751) (lf 140753998905462) (lf 25840603750411)) (node (lf 4094009381) (lf 864791193677381648) (lf 4094009381) (lf 4094009381)) (node (lf 7181279307) (lf 1071941932593037320) (lf 7181279307) (lf 7181279307)) (node (lf 7047274535) (lf 91268860657676) (lf 7047274535) (lf 7047274535))) (node (node (lf 46732801122309) (lf 878288798956634136) (lf 46732801122309) (lf 46732801122309)) (node (lf 134702322573477) (lf 6346391615862070296604) (lf 134702322573477) (lf 134702322573477)) (node (lf 14430150867) (lf 11141079078) (lf 14430150867) (lf 14430150867)) (node (lf 16443662515) (lf 936857584076898324) (lf 16443662515) (lf 16443662515)))) (node (node (node (lf 2483200005) (lf 3482023) (lf 15571026024) (lf 2483200005)) (node (lf 119309428007061) (lf 954870334929666092) (lf 119309428007061) (lf 119309428007061)) (node (lf 855787295240175770) (lf 7527082324569524437036) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 778333) (lf 140750776918086) (lf 778333) (lf 778333))) (node (node (lf 80396297311661228071944203) (lf 3359031) (lf 1044953873959944260) (lf 80396297311661228071944203)) (node (lf 125906229502117) (lf 5756068777307456864272) (lf 125906229502117) (lf 125906229502117)) (node (lf 56630687948871) (lf 7896125297933001785398) (lf 56630687948871) (lf 56630687948871)) (node (lf 141302345441489) (lf 7305649318299359805448) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 6420178585566483398790) (lf 3195235) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 1062952877763625100) (lf 6641530511643681980440) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 12249124504285601103884) (lf 1044920335097200652) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 15503777959) (lf 140751448145932) (lf 15503777959) (lf 15503777959))) (node (node (lf 117108525670533) (lf 954870333587488792) (lf 117108525670533) (lf 117108525670533)) (node (lf 31339772698647) (lf 864786796436111388) (lf 31339772698647) (lf 31339772698647)) (node (lf 102762974726246480931749908) (lf 15973179502) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 16443416757) (lf 7305658333195195957270) (lf 16443416757) (lf 16443416757)))) (node (node (node (lf 1543577607) (lf 3457297) (lf 135256305746036) (lf 1543577607)) (node (lf 1286173) (lf 954870335466537012) (lf 1286173) (lf 1286173)) (node (lf 4228309039) (lf 8265096202707324796972) (lf 4228309039) (lf 4228309039)) (node (lf 1826971) (lf 1071984262918291560) (lf 1826971) (lf 1826971))) (node (node (lf 24740957888517) (lf 3227973) (lf 1044953874094161990) (lf 24740957888517)) (node (lf 127005875298439) (lf 864776900026007568) (lf 127005875298439) (lf 127005875298439)) (node (lf 57729259970569) (lf 963886881375436884) (lf 57729259970569) (lf 57729259970569)) (node (lf 1925351) (lf 972878683709046792) (lf 1925351) (lf 1925351))) (node (node (lf 79724123619464) (lf 3342711) (lf 79724123619464) (lf 79724123619464)) (node (lf 1071961176664227982) (lf 864785696656031768) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 8707854109071898132676) (lf 114358739755022) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16040943787) (lf 130851414065166) (lf 16040943787) (lf 16040943787))) (node (node (lf 47832447000599) (lf 819740898585133084) (lf 47832447000599) (lf 47832447000599)) (node (lf 101717107859607) (lf 105563585888284) (lf 101717107859607) (lf 101717107859607)) (node (lf 9002984002601856041108) (lf 882796796832153638) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 7986913385) (lf 129753378816036) (lf 7986913385) (lf 7986913385)))) (node (node (node (lf 11208417415) (lf 3440925) (lf 1153029267886997542) (lf 11208417415)) (node (lf 10551960965571011592206) (lf 112163273834572) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 140750441922748) (lf 1008911881324986414) (lf 140750441922748) (lf 140750441922748)) (node (lf 14832804045) (lf 5460875831733246869512) (lf 14832804045) (lf 14832804045))) (node (node (lf 112710479126669) (lf 3490125) (lf 134154915807348) (lf 112710479126669)) (node (lf 127555698213000) (lf 864785696119160848) (lf 127555698213000) (lf 127555698213000)) (node (lf 128107132035269) (lf 698139315229851656) (lf 128107132035269) (lf 128107132035269)) (node (lf 7852564549) (lf 1044953869933412360) (lf 7852564549) (lf 7852564549))) (node (node (lf 1220629) (lf 774708755769425936) (lf 1220629) (lf 1220629)) (node (lf 16308920467) (lf 819738700300075032) (lf 16308920467) (lf 16308920467)) (node (lf 100949364644899552838074382) (lf 1044920335634071572) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1957999) (lf 8707538824106122330132) (lf 1957999) (lf 1957999))) (node (node (lf 118209782161559) (lf 1008892084880957468) (lf 118209782161559) (lf 118209782161559)) (node (lf 3825639449) (lf 8264916051025648255006) (lf 3825639449) (lf 3825639449)) (node (lf 119311441748119) (lf 1062950677531951160) (lf 119311441748119) (lf 119311441748119)) (node (lf 15906611389) (lf 108863999754296) (lf 15906611389) (lf 15906611389)))))) (node (node (node (node (node (lf 90119) (lf 134156258083004) (lf 130854232637496) (lf 90119)) (node (lf 118208171532423) (lf 810734798842003486) (lf 118208171532423) (lf 118208171532423)) (node (lf 12953526455) (lf 6715425577628246376478) (lf 12953526455) (lf 12953526455)) (node (lf 135804250415255) (lf 891820486613844036) (lf 135804250415255) (lf 135804250415255))) (node (node (lf 40133852209159) (lf 3440927) (lf 1071971071664439334) (lf 40133852209159)) (node (lf 855771350710796430) (lf 116561118781524) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 581699) (lf 8265105211006091182126) (lf 581699) (lf 581699)) (node (lf 1810589) (lf 8707502788712033533960) (lf 1810589) (lf 1810589))) (node (node (lf 112711552966797) (lf 3457359) (lf 1071986467645800556) (lf 112711552966797)) (node (lf 7181033515) (lf 6715398548333900709904) (lf 7181033515) (lf 7181033515)) (node (lf 128107668971721) (lf 747672313188892680) (lf 128107668971721) (lf 128107668971721)) (node (lf 15638241477) (lf 1153049057083326472) (lf 15638241477) (lf 15638241477))) (node (node (lf 46731190509587) (lf 105562780229648) (lf 46731190509587) (lf 46731190509587)) (node (lf 64325255864357) (lf 105563317452824) (lf 64325255864357) (lf 64325255864357)) (node (lf 123159329734856) (lf 747682760361295894) (lf 123159329734856) (lf 123159329734856)) (node (lf 16040943791) (lf 13959856148) (lf 16040943791) (lf 16040943791)))) (node (node (node (lf 1335443) (lf 17248821441) (lf 130855172161606) (lf 1335443)) (node (lf 10330428896601853558792) (lf 810742501865848876) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 94905178124558540946620442) (lf 7896125284738862252062) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 123709622509721) (lf 114362497851462) (lf 123709622509721) (lf 123709622509721))) (node (node (lf 110510650499205) (lf 3359023) (lf 140751985377336) (lf 110510650499205)) (node (lf 10773348927599370608674) (lf 1008918473160097859) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 117111478853765) (lf 1008905279020580916) (lf 117111478853765) (lf 117111478853765)) (node (lf 193520556818524) (lf 107761266884616) (lf 193520556818524) (lf 193520556818524))) (node (node (lf 43433863536647) (lf 3440987) (lf 43433863536647) (lf 43433863536647)) (node (lf 59926403915789) (lf 954868683783176208) (lf 59926403915789) (lf 59926403915789)) (node (lf 13758980235) (lf 698139315498287116) (lf 13758980235) (lf 13758980235)) (node (lf 7986798631) (lf 14496661516) (lf 7986798631) (lf 7986798631))) (node (node (lf 117108257235091) (lf 878301993096364056) (lf 117108257235091) (lf 117108257235091)) (node (lf 134702591025301) (lf 711654508266242076) (lf 134702591025301) (lf 134702591025301)) (node (lf 16309182611) (lf 13288824902) (lf 16309182611) (lf 16309182611)) (node (lf 2007157) (lf 1153051256911921172) (lf 2007157) (lf 2007157)))) (node (node (node (lf 11074084997) (lf 3227913) (lf 2097368) (lf 11074084997)) (node (lf 7969822186296669536392) (lf 107215270035502) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 12953559221) (lf 900825490133680172) (lf 12953559221) (lf 12953559221)) (node (lf 680011) (lf 130855843618926) (lf 680011) (lf 680011))) (node (node (lf 13624270987) (lf 3211577) (lf 8707908145663846449220) (lf 13624270987)) (node (lf 10847144912193109418018) (lf 6715299469142098378768) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 118210990497927) (lf 109964048318536) (lf 118210990497927) (lf 118210990497927)) (node (lf 1153045214430691536) (lf 9076536749378697986056) (lf 1153045214430691536) (lf 1153045214430691536))) (node (node (lf 783713206178758790) (lf 3244397) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 25841409253391) (lf 7822122132363240767512) (lf 25841409253391) (lf 25841409253391)) (node (lf 112713566560397) (lf 140747891376140) (lf 112713566560397) (lf 112713566560397)) (node (lf 860233) (lf 936830095883141134) (lf 860233) (lf 860233))) (node (node (lf 7822230220957885309074) (lf 734173611149213724) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 65424633159703) (lf 6715425576528734748700) (lf 65424633159703) (lf 65424633159703)) (node (lf 117112149942421) (lf 16509788278) (lf 117112149942421) (lf 117112149942421)) (node (lf 7986896951) (lf 140751448227862) (lf 7986896951) (lf 7986896951)))) (node (node (node (lf 4764852231) (lf 3162391) (lf 972885282657959972) (lf 4764852231)) (node (lf 85837127663780156267462668) (lf 105565330628662) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 12953575583) (lf 7822230230848925761582) (lf 12953575583) (lf 12953575583)) (node (lf 1810525) (lf 1099008061853302892) (lf 1810525) (lf 1810525))) (node (node (lf 81000834017446539126980612) (lf 3211591) (lf 8707908146763358076998) (lf 81000834017446539126980612)) (node (lf 12416508041) (lf 6346391609265000529936) (lf 12416508041) (lf 12416508041)) (node (lf 114912455614661) (lf 8265105227498765598796) (lf 114912455614661) (lf 114912455614661)) (node (lf 1925315) (lf 972886380290555912) (lf 1925315) (lf 1925315))) (node (node (lf 1204243) (lf 3187075) (lf 1204243) (lf 1204243)) (node (lf 368657) (lf 6641611576436974796824) (lf 368657) (lf 368657)) (node (lf 8707854109071898083468) (lf 1098963530759962638) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7315742765) (lf 1153022669206519822) (lf 7315742765) (lf 7315742765))) (node (node (lf 47830836371463) (lf 900827138327379996) (lf 47830836371463) (lf 47830836371463)) (node (lf 135802505322663) (lf 918820091125661724) (lf 135802505322663) (lf 135802505322663)) (node (lf 47834326425623) (lf 1062940781927301158) (lf 47834326425623) (lf 47834326425623)) (node (lf 206716105818168) (lf 101166210285606) (lf 206716105818168) (lf 206716105818168))))) (node (node (node (node (lf 1106053) (lf 17248936159) (lf 108864805060676) (lf 1106053)) (node (lf 7895918115861830975622) (lf 105564056305694) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 106115288703129) (lf 7896017198347805163550) (lf 106115288703129) (lf 106115288703129)) (node (lf 135804653068487) (lf 1044942876092203076) (lf 135804653068487) (lf 135804653068487))) (node (node (lf 9740205138888510980100) (lf 3195173) (lf 1153052357631524902) (lf 9740205138888510980100)) (node (lf 8191210140077751713934) (lf 117660630409302) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1630403) (lf 8264961099116549947444) (lf 1630403) (lf 1630403)) (node (lf 6510338079) (lf 6124985639985762959368) (lf 6510338079) (lf 6510338079))) (node (node (lf 7527046286980976582794) (lf 3391829) (lf 140753461969006) (lf 7527046286980976582794)) (node (lf 11745452171) (lf 783705505234534416) (lf 11745452171) (lf 11745452171)) (node (lf 7969930299079227113608) (lf 891797947497889800) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 15906676901) (lf 9003083039456151584776) (lf 15906676901) (lf 15906676901))) (node (node (lf 46731190542357) (lf 954870333050617872) (lf 46731190542357) (lf 46731190542357)) (node (lf 93091568025198314593337380) (lf 7896125281440327368728) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1008921229187940496) (lf 118757658902550) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 909421) (lf 134150351650836) (lf 909421) (lf 909421)))) (node (node (node (lf 872488965) (lf 3219847) (lf 1769680) (lf 872488965)) (node (lf 101715094462613) (lf 105564659540012) (lf 101715094462613) (lf 101715094462613)) (node (lf 1548443) (lf 8265096195010743402526) (lf 1548443) (lf 1548443)) (node (lf 119311307448473) (lf 1044943973456347206) (lf 119311307448473) (lf 119311307448473))) (node (node (lf 10268844169) (lf 3195187) (lf 118761216049220) (lf 10268844169)) (node (lf 12148121765) (lf 123151745400899) (lf 12148121765) (lf 12148121765)) (node (lf 7822338331541218279556) (lf 918839889314283574) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 23623114844) (lf 127552476479496) (lf 23623114844) (lf 23623114844))) (node (node (lf 87420906365067) (lf 3408225) (lf 87420906365067) (lf 87420906365067)) (node (lf 130304812884133) (lf 8265042144118633463824) (lf 130304812884133) (lf 130304812884133)) (node (lf 42336231399437) (lf 738675560435449868) (lf 42336231399437) (lf 42336231399437)) (node (lf 15638257863) (lf 134149814779916) (lf 15638257863) (lf 15638257863))) (node (node (lf 86321931657349) (lf 107215269855256) (lf 86321931657349) (lf 86321931657349)) (node (lf 9002857885867424759972) (lf 6715389547731715719196) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 46734814781461) (lf 1704059) (lf 46734814781461) (lf 46734814781461)) (node (lf 7852433461) (lf 14496743446) (lf 7852433461) (lf 7852433461)))) (node (node (node (lf 13221601413) (lf 3457291) (lf 17181769832) (lf 13221601413)) (node (lf 237595) (lf 107214061289518) (lf 237595) (lf 237595)) (node (lf 12685058221) (lf 963875884916981804) (lf 12685058221) (lf 12685058221)) (node (lf 104576584825608356753915930) (lf 130856380489838) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 15944059559947) (lf 3440955) (lf 118761216065606) (lf 15944059559947)) (node (lf 11745419399) (lf 7822104113566684741648) (lf 11745419399) (lf 11745419399)) (node (lf 1035937878814244998) (lf 112163071574092) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 843843) (lf 972868788104249352) (lf 843843) (lf 843843))) (node (node (lf 1140973577) (lf 3457393) (lf 1140973577) (lf 1140973577)) (node (lf 131403384971431) (lf 6641539518842936737816) (lf 131403384971431) (lf 131403384971431)) (node (lf 114912724033677) (lf 9530466318) (lf 114912724033677) (lf 114912724033677)) (node (lf 1925227) (lf 101164599672846) (lf 1925227) (lf 1925227))) (node (node (lf 1237015) (lf 878296495806578716) (lf 1237015) (lf 1237015)) (node (lf 93696104703966975552176150) (lf 864791194482688028) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 119311307415701) (lf 882795697320525860) (lf 119311307415701) (lf 119311307415701)) (node (lf 13798700558169410289718) (lf 1153051257046138902) (lf 13798700558169410289718) (lf 13798700558169410289718)))) (node (node (node (lf 9597689991) (lf 3375385) (lf 1153030367264423972) (lf 9597689991)) (node (lf 990878240020267148) (lf 1008906378532118582) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1564855) (lf 819750794927980590) (lf 1564855) (lf 1564855)) (node (lf 6241820749) (lf 1108016360619688046) (lf 6241820749) (lf 6241820749))) (node (node (lf 95118293049483) (lf 3375433) (lf 8781713137456840015942) (lf 95118293049483)) (node (lf 15637880997) (lf 7379409277394614468624) (lf 15637880997) (lf 15637880997)) (node (lf 119311039013063) (lf 91269867986982) (lf 119311039013063) (lf 119311039013063)) (node (lf 8929278100447367282850) (lf 118761215557640) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 10134659219) (lf 107212584542232) (lf 10134659219) (lf 10134659219)) (node (lf 7717969971) (lf 8264925054926368129048) (lf 7717969971) (lf 7717969971)) (node (lf 52232104501263) (lf 738675560972320788) (lf 52232104501263) (lf 52232104501263)) (node (lf 15906726061) (lf 1098992667818098702) (lf 15906726061) (lf 15906726061))) (node (node (lf 100615582834835) (lf 85767142006812) (lf 100615582834835) (lf 100615582834835)) (node (lf 9076626847213796245654) (lf 963856087936253980) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 12617996332616565440534) (lf 1107976778201088038) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 1007723) (lf 127554489745446) (lf 1007723) (lf 1007723))))) (node (node (node (node (lf 1597573) (lf 140753999085790) (lf 129755526299716) (lf 1597573)) (node (lf 7896026205551422750854) (lf 89620801503262) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 516157) (lf 8264961087021922041886) (lf 516157) (lf 516157)) (node (lf 9076798002144061571222) (lf 1098986071620747332) (lf 9076798002144061571222) (lf 9076798002144061571222))) (node (node (lf 84122371432583) (lf 3326245) (lf 936857586492817464) (lf 84122371432583)) (node (lf 1351843) (lf 123158188548192) (lf 1351843) (lf 1351843)) (node (lf 46734412161093) (lf 954868686199095348) (lf 46734412161093) (lf 46734412161093)) (node (lf 15101321431) (lf 8781316786604770230280) (lf 15101321431) (lf 15101321431))) (node (node (lf 25840603766799) (lf 3359063) (lf 1071986468182671468) (lf 25840603766799)) (node (lf 3020251173) (lf 7527082309176361648144) (lf 3020251173) (lf 3020251173)) (node (lf 8560262142083443753096) (lf 118756383612936) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 1892455) (lf 7231790286609372577804) (lf 1892455) (lf 1892455))) (node (node (lf 29139004465157) (lf 702645109250031640) (lf 29139004465157) (lf 29139004465157)) (node (lf 101716973740181) (lf 7896161310237346398232) (lf 101716973740181) (lf 101716973740181)) (node (lf 5704933395) (lf 11007123492) (lf 5704933395) (lf 5704933395)) (node (lf 111830139851395719213236274) (lf 1153011674492731412) (lf 111830139851395719213236274) (lf 111830139851395719213236274)))) (node (node (node (lf 1409392645) (lf 3326211) (lf 16376266868) (lf 1409392645)) (node (lf 119309428007063) (lf 918841537910636588) (lf 119309428007063) (lf 119309428007063)) (node (lf 1466539) (lf 8264925065921484406828) (lf 1466539) (lf 1466539)) (node (lf 977398781112287384) (lf 1098987168984891462) (lf 977398781112287384) (lf 977398781112287384))) (node (node (lf 7379382255801213173892) (lf 3473717) (lf 1098992671441977412) (lf 7379382255801213173892)) (node (lf 15369412773) (lf 1008922877850550356) (lf 15369412773) (lf 15369412773)) (node (lf 1630279) (lf 1008911881861857334) (lf 1630279) (lf 1630279)) (node (lf 123709890961617) (lf 135249057988616) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 96217938927759) (lf 3514795) (lf 96217938927759) (lf 96217938927759)) (node (lf 1062944631225090188) (lf 8265105194513416765456) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 12249124496039062568972) (lf 891797947766325260) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 16040911015) (lf 936849886958518284) (lf 16040911015) (lf 16040911015))) (node (node (lf 117108257235077) (lf 83568118751256) (lf 117108257235077) (lf 117108257235077)) (node (lf 9002857885867424645268) (lf 7822194192156302082076) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 12544200348022960848916) (lf 15570264168) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 134706483601589) (lf 134150485868566) (lf 134706483601589) (lf 134706483601589)))) (node (node (node (lf 7231862348606289805445) (lf 3293453) (lf 17181802604) (lf 7231862348606289805445)) (node (lf 1302683) (lf 105565197197364) (lf 1302683) (lf 1302683)) (node (lf 1548461) (lf 7822338316140471222316) (lf 1548461) (lf 1548461)) (node (lf 1810587) (lf 17181638779) (lf 1810587) (lf 1810587))) (node (node (lf 24740957921293) (lf 3547567) (lf 1098992671576195142) (lf 24740957921293)) (node (lf 15503515783) (lf 6420169578360718196752) (lf 15503515783) (lf 15503515783)) (node (lf 57729259987013) (lf 116561118134350) (lf 57729259987013) (lf 57729259987013)) (node (lf 1990885) (lf 7231952413996934955016) (lf 1990885) (lf 1990885))) (node (node (lf 114908697059469) (lf 3162487) (lf 114908697059469) (lf 114908697059469)) (node (lf 1071961176664260774) (lf 8264852997332330070040) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 130306960629957) (lf 882790748645785614) (lf 130306960629957) (lf 130306960629957)) (node (lf 15906726091) (lf 14496677902) (lf 15906726091) (lf 15906726091))) (node (node (lf 30238650343447) (lf 810733699330375708) (lf 30238650343447) (lf 30238650343447)) (node (lf 135802102669491) (lf 8264961085922410414108) (lf 135802102669491) (lf 135802102669491)) (node (lf 9003002018649834406084) (lf 1062939682415673380) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16577781943) (lf 13959987236) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 10134610055) (lf 3522841) (lf 9076626837863919976486) (lf 10134610055)) (node (lf 1302559) (lf 112163071557667) (lf 1302559) (lf 1302559)) (node (lf 106115624304824) (lf 105564793847854) (lf 106115624304824) (lf 106115624304824)) (node (lf 15101305037) (lf 140753998405750) (lf 15101305037) (lf 15101305037))) (node (node (lf 95117487743109) (lf 3391821) (lf 127557846040680) (lf 95117487743109)) (node (lf 127555698213028) (lf 8264852992934283558928) (lf 127555698213028) (lf 127555698213028)) (node (lf 119310502125705) (lf 135250333098102) (lf 119310502125705) (lf 119310502125705)) (node (lf 7047258149) (lf 1098992667415445512) (lf 7047258149) (lf 7047258149))) (node (node (lf 14161207443) (lf 878285499884830736) (lf 14161207443) (lf 14161207443)) (node (lf 16308936883) (lf 8264952076524132401176) (lf 16308936883) (lf 16308936883)) (node (lf 12322920480632667160590) (lf 891797948303196180) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 130307497500845) (lf 9076870019049658892302) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 118208171548823) (lf 963859940924637212) (lf 118208171548823) (lf 118208171548823)) (node (lf 31339772813337) (lf 6641602572536254922782) (lf 31339772813337) (lf 31339772813337)) (node (lf 103367511432038389123694614) (lf 891813891691561016) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 17248919773) (lf 135251071254566) (lf 17248919773) (lf 17248919773))))) (node (node (node (node (lf 1597575) (lf 135255903944894) (lf 13960265798) (lf 1597575)) (node (lf 31337759301641) (lf 963877533244899358) (lf 31337759301641) (lf 31337759301641)) (node (lf 516147) (lf 954868684722700318) (lf 516147) (lf 516147)) (node (lf 123709622509781) (lf 140750642249755) (lf 123709622509781) (lf 123709622509781))) (node (node (lf 110511187370119) (lf 3260711) (lf 1044949475108126776) (lf 110511187370119)) (node (lf 1351717) (lf 1008916280780783688) (lf 1351717) (lf 1351717)) (node (lf 97926681115941660810297348) (lf 7822338320538517733428) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 14967038111) (lf 8707538817509052563464) (lf 14967038111) (lf 14967038111))) (node (node (lf 43432789794827) (lf 3490135) (lf 1153051262549065832) (lf 43432789794827)) (node (lf 3020201997) (lf 8264961079325340647440) (lf 3020201997) (lf 3020201997)) (node (lf 5167996939) (lf 1098963530357309448) (lf 5167996939) (lf 5167996939)) (node (lf 7986864231) (lf 101164465455116) (lf 7986864231) (lf 7986864231))) (node (node (lf 83418980840614172431630340) (lf 774708756306296856) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 134702322573461) (lf 6641539521041959993372) (lf 134702322573461) (lf 134702322573461)) (node (lf 16309199059) (lf 12349300792) (lf 16309199059) (lf 16309199059)) (node (lf 16577880275) (lf 972886381095862292) (lf 16577880275) (lf 16577880275)))) (node (node (node (lf 4630683653) (lf 3547567) (lf 15839461484) (lf 4630683653)) (node (lf 119309428007049) (lf 1008900880973979692) (lf 119309428007049) (lf 119309428007049)) (node (lf 1548349) (lf 7822230229749414133804) (lf 1548349) (lf 1548349)) (node (lf 761939) (lf 14497218715) (lf 761939) (lf 761939))) (node (node (lf 9597722763) (lf 3408183) (lf 1062968272469459012) (lf 9597722763)) (node (lf 125905692565637) (lf 5829855753602429288464) (lf 125905692565637) (lf 125905692565637)) (node (lf 98531217785703672605851654) (lf 8265060179407863906358) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1013431976714764496) (lf 972867688592605192) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 711647915559436422) (lf 3309923) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 1433647) (lf 6715317487938654404632) (lf 1433647) (lf 1433647)) (node (lf 114912724082885) (lf 1062934733606715404) (lf 114912724082885) (lf 114912724082885)) (node (lf 9076870068535266164902) (lf 1044953870201847820) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 117110136348821) (lf 963853888912908312) (lf 117110136348821) (lf 117110136348821)) (node (lf 65424767508519) (lf 7527055294175667142684) (lf 65424767508519) (lf 65424767508519)) (node (lf 12544308438262509764628) (lf 16375832692) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 134705544077493) (lf 8560117995003019984918) (lf 134705544077493) (lf 134705544077493)))) (node (node (node (lf 2617319431) (lf 3522833) (lf 17181868148) (lf 2617319431)) (node (lf 10478020865789331144716) (lf 1008905279020490804) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 4228309023) (lf 8265105209906579554348) (lf 4228309023) (lf 4228309023)) (node (lf 1728715) (lf 1099005862830047336) (lf 1728715) (lf 1728715))) (node (node (lf 42333143932933) (lf 3260741) (lf 1062968272603676742) (lf 42333143932933)) (node (lf 8486322024707295297670) (lf 7526974222785304559632) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1477237857281687620) (lf 1008922877649223764) (lf 1477237857281687620) (lf 1477237857281687620)) (node (lf 1990887) (lf 936856483759947784) (lf 1990887) (lf 1990887))) (node (node (lf 936828446616682632) (lf 3424633) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 8781505959233624260750) (lf 7527046284777389129752) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8117504253868195217548) (lf 118757658837006) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 15772246187) (lf 134149948997646) (lf 15772246187) (lf 15772246187))) (node (node (lf 30238650327059) (lf 105563585536028) (lf 30238650327059) (lf 30238650327059)) (node (lf 135802102669463) (lf 954868684588482588) (lf 135802102669463) (lf 135802102669463)) (node (lf 9003002017000365523092) (lf 891803996086911014) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 7986913337) (lf 130852890460196) (lf 7986913337) (lf 7986913337)))) (node (node (node (lf 13355901063) (lf 3473693) (lf 936857585284857894) (lf 13355901063)) (node (lf 10551960982613777399830) (lf 12885540899) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 140750441922744) (lf 918829986730311726) (lf 140750441922744) (lf 140750441922744)) (node (lf 1810645) (lf 78074452492296) (lf 1810645) (lf 1810645))) (node (node (lf 112711552868493) (lf 3539277) (lf 135254427435126) (lf 112711552868493)) (node (lf 127555698196616) (lf 7379472327789397770256) (lf 127555698196616) (lf 127555698196616)) (node (lf 114912455598217) (lf 10402988040) (lf 114912455598217) (lf 114912455598217)) (node (lf 7852564517) (lf 1062968268442927112) (lf 7852564517) (lf 7852564517))) (node (node (lf 15944596496403) (lf 774698305241579536) (lf 15944596496403) (lf 15944596496403)) (node (lf 8929043885775664726162) (lf 7822239225953552613400) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 123709085556937) (lf 1062934734143586324) (lf 123709085556937) (lf 123709085556937)) (node (lf 7449960527) (lf 90169885884436) (lf 7449960527) (lf 7449960527))) (node (node (lf 100615985488019) (lf 1008913529384468508) (lf 100615985488019) (lf 100615985488019)) (node (lf 1405154423445291032) (lf 6641611579735509680158) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 122610110881991) (lf 1071957876786708536) (lf 122610110881991) (lf 122610110881991)) (node (lf 140753864851676) (lf 13960151096) (lf 140753864851676) (lf 140753864851676)))))) (node (node (node (node (node (lf 548871) (lf 17249001711) (lf 134152767569976) (lf 548871)) (node (lf 118209782210711) (lf 819741998096760862) (lf 118209782210711) (lf 118209782210711)) (node (lf 106115288719513) (lf 864790095105261598) (lf 106115288719513) (lf 106115288719513)) (node (lf 135804116164807) (lf 114362363895876) (lf 135804116164807) (lf 135804116164807))) (node (node (lf 40133852274697) (lf 3473695) (lf 140751448358950) (lf 40133852274697)) (node (lf 999886538786652302) (lf 116561118134339) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 614467) (lf 864791196093300788) (lf 614467) (lf 614467)) (node (lf 1826911) (lf 9002650693891923230728) (lf 1826911) (lf 1826911))) (node (node (lf 6346382602072256233604) (lf 3490127) (lf 1099008065410072684) (lf 6346382602072256233604)) (node (lf 11745468587) (lf 864786795630805008) (lf 11745468587) (lf 11745468587)) (node (lf 119311039013001) (lf 828747552714588168) (lf 119311039013001) (lf 119311039013001)) (node (lf 15638241445) (lf 8781713103371979554824) (lf 15638241445) (lf 15638241445))) (node (node (lf 46732801122323) (lf 105564056190992) (lf 46732801122323) (lf 46732801122323)) (node (lf 64325255864341) (lf 954868684320047128) (lf 64325255864341) (lf 64325255864341)) (node (lf 114912656949392) (lf 882790749182656534) (lf 114912656949392) (lf 114912656949392)) (node (lf 16040911023) (lf 14496727060) (lf 16040911023) (lf 16040911023)))) (node (node (node (lf 1597587) (lf 3162371) (lf 134153707094086) (lf 1597587)) (node (lf 1261038683667218440) (lf 878300894926897196) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 1564861) (lf 8265060166213724373022) (lf 1564861) (lf 1564861)) (node (lf 119311441666201) (lf 118760544624710) (lf 119311441666201) (lf 119311441666201))) (node (node (lf 10268778629) (lf 3522863) (lf 936857587298123844) (lf 10268778629)) (node (lf 10773348923200854310916) (lf 116553870327875) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 125908377247941) (lf 8265096207105371308084) (lf 125908377247941) (lf 125908377247941)) (node (lf 193520556818524) (lf 108860778528776) (lf 193520556818524) (lf 193520556818524))) (node (node (lf 43433863667727) (lf 3473755) (lf 43433863667727) (lf 43433863667727)) (node (lf 90673421238057828838834188) (lf 963875883037933584) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1053954476615417994) (lf 698140415009931276) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 6912794663) (lf 127552744914956) (lf 6912794663) (lf 6912794663))) (node (node (lf 99516339626131) (lf 105563317100568) (lf 99516339626131) (lf 99516339626131)) (node (lf 103915996881045) (lf 7822131141761518780444) (lf 103915996881045) (lf 103915996881045)) (node (lf 8929188018558074372242) (lf 13288562758) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 7852679253) (lf 101165136543766) (lf 7852679253) (lf 7852679253)))) (node (node (node (lf 13221568645) (lf 3260681) (lf 129757942218856) (lf 13221568645)) (node (lf 972878684850667656) (lf 900827139535339566) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 12953559213) (lf 918839888643194924) (lf 12953559213) (lf 12953559213)) (node (lf 1007699) (lf 135253890130038) (lf 1007699) (lf 1007699))) (node (node (lf 13624500363) (lf 3277113) (lf 1153049061109858372) (lf 13624500363)) (node (lf 10847144907794593103878) (lf 864774701002719248) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 127008023044231) (lf 954873085050912840) (lf 127008023044231) (lf 127008023044231)) (node (lf 843877) (lf 1153011673687425032) (lf 843877) (lf 843877))) (node (node (lf 1187857) (lf 3285391) (lf 1187857) (lf 1187857)) (node (lf 61026049777679) (lf 7895909108658213191704) (lf 61026049777679) (lf 61026049777679)) (node (lf 130305886871693) (lf 698139315632504846) (lf 130305886871693) (lf 130305886871693)) (node (lf 15638257865) (lf 8781325797102559870990) (lf 15638257865) (lf 15638257865))) (node (node (lf 7822230218758660702340) (lf 711654507528044572) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 93694038668630720082395158) (lf 864790094971043868) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 134705007239381) (lf 2097307) (lf 134705007239381) (lf 134705007239381)) (node (lf 7986798679) (lf 1062968269382451222) (lf 7986798679) (lf 7986798679)))) (node (node (node (lf 2617434119) (lf 3211543) (lf 1153029267752779812) (lf 2617434119)) (node (lf 103914386137229) (lf 107215270101046) (lf 103914386137229) (lf 103914386137229)) (node (lf 1581247) (lf 7896017207143898185774) (lf 1581247) (lf 1581247)) (node (lf 6510321749) (lf 1108015261108060268) (lf 6510321749) (lf 6510321749))) (node (node (lf 86321394720907) (lf 3227975) (lf 8781695123058330501190) (lf 86321394720907)) (node (lf 15637880999) (lf 6420178585559972954128) (lf 15637880999) (lf 15637880999)) (node (lf 119310502125765) (lf 1008923970718318670) (lf 119310502125765) (lf 119310502125765)) (node (lf 1925283) (lf 8707754990291166740488) (lf 1925283) (lf 1925283))) (node (node (lf 1543675923) (lf 3219847) (lf 1543675923) (lf 1543675923)) (node (lf 167128854790160) (lf 6715398552731947221016) (lf 167128854790160) (lf 167128854790160)) (node (lf 61028197556295) (lf 1107970730014720014) (lf 61028197556295) (lf 61028197556295)) (node (lf 7315497005) (lf 118761215606798) (lf 7315497005) (lf 7315497005))) (node (node (lf 47832447049751) (lf 918820090991370268) (lf 47832447049751) (lf 47832447049751)) (node (lf 7010591510958326464662) (lf 7822338307344378200092) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 52232641372183) (lf 1071947981182058534) (lf 52232641372183) (lf 52232641372183)) (node (lf 206716105719864) (lf 107763280150566) (lf 206716105719864) (lf 206716105719864))))) (node (node (node (node (lf 1138821) (lf 17248936127) (lf 13960249412) (lf 1138821)) (node (lf 7896026205551489900690) (lf 105563720015902) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 12416622745) (lf 8264952079822667284510) (lf 12416622745) (lf 12416622745)) (node (lf 135804116066455) (lf 1044942873944719428) (lf 135804116066455) (lf 135804116066455))) (node (node (lf 9740205143286557491204) (lf 3227941) (lf 7305793459875714990136) (lf 9740205143286557491204)) (node (lf 303139) (lf 117660629778499) (lf 303139) (lf 303139)) (node (lf 1663171) (lf 900825490670551092) (lf 1663171) (lf 1663171)) (node (lf 6376054863) (lf 7305577260705321746440) (lf 6376054863) (lf 6376054863))) (node (node (lf 7527046286980775231620) (lf 3424597) (lf 1062977069904658536) (lf 7527046286980775231620)) (node (lf 15772016811) (lf 7822203192758487072784) (lf 15772016811) (lf 15772016811)) (node (lf 8560226109437932765320) (lf 114359612276744) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16443547845) (lf 1153052355618258952) (lf 16443547845) (lf 16443547845))) (node (node (lf 29138736029701) (lf 963849490866397200) (lf 29138736029701) (lf 29138736029701)) (node (lf 93091568025198314593337364) (lf 8265060162915189489688) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1728595) (lf 1044920335768289302) (lf 1728595) (lf 1728595)) (node (lf 909417) (lf 135249863294996) (lf 909417) (lf 909417)))) (node (node (node (lf 1409359877) (lf 3227907) (lf 15570960488) (lf 1409359877)) (node (lf 119307280507029) (lf 107215270019116) (lf 119307280507029) (lf 119307280507029)) (node (lf 1564851) (lf 8265105202209998159902) (lf 1564851) (lf 1564851)) (node (lf 123709622395033) (lf 1062958374113345606) (lf 123709622395033) (lf 123709622395033))) (node (node (lf 110511187435657) (lf 3375413) (lf 1044949475913433156) (lf 110511187435657)) (node (lf 11611185285) (lf 123158389325902) (lf 11611185285) (lf 11611185285)) (node (lf 8412634141899923931268) (lf 105565330718774) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 123710025179345) (lf 129751499767816) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 96216999387275) (lf 3440993) (lf 96216999387275) (lf 96216999387275)) (node (lf 130303739076749) (lf 7896125277042280857616) (lf 130303739076749) (lf 130303739076749)) (node (lf 59928551661581) (lf 747682759690207244) (lf 59928551661581) (lf 59928551661581)) (node (lf 15638257831) (lf 135249326424076) (lf 15638257831) (lf 15638257831))) (node (node (lf 99516339658901) (lf 900827138058944536) (lf 99516339658901) (lf 99516339658901)) (node (lf 9002857885867424759956) (lf 864785696924467228) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 51132995510293) (lf 1769627) (lf 51132995510293) (lf 51132995510293)) (node (lf 13724904574675183108148) (lf 127553416003606) (lf 13724904574675183108148) (lf 13724904574675183108148)))) (node (node (node (lf 11074183301) (lf 3178765) (lf 130857722298476) (lf 11074183301)) (node (lf 253979) (lf 1008901980485607470) (lf 253979) (lf 253979)) (node (lf 12685058205) (lf 1008911881190768684) (lf 12685058205) (lf 12685058205)) (node (lf 1827037) (lf 134154915373172) (lf 1827037) (lf 1827037))) (node (node (lf 24740957888523) (lf 3473723) (lf 1044949476047650886) (lf 24740957888523)) (node (lf 15503581351) (lf 7895891089861657165840) (lf 15503581351) (lf 15503581351)) (node (lf 8486466154191170060422) (lf 954875284074168396) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 106994141370981130044981282) (lf 9002758780282980319240) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 1140957193) (lf 3482023) (lf 1140957193) (lf 1140957193)) (node (lf 131403384971407) (lf 864778000074522648) (lf 131403384971407) (lf 131403384971407)) (node (lf 130306960662733) (lf 738675560569667598) (lf 130306960662733) (lf 130306960662733)) (node (lf 7449976939) (lf 107761669537806) (lf 7449976939) (lf 7449976939))) (node (node (lf 17044108140563) (lf 783715955829489692) (lf 17044108140563) (lf 17044108140563)) (node (lf 93696104730989123407757334) (lf 7527091322972686172188) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 134704738771093) (lf 891802896575283236) (lf 134704738771093) (lf 134704738771093)) (node (lf 16577880279) (lf 91270471270436) (lf 16577880279) (lf 16577880279)))) (node (node (node (lf 10134560903) (lf 3408153) (lf 1062968270321975332) (lf 10134560903)) (node (lf 990895282651873428) (lf 1008913531129298998) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 12819226783) (lf 8264961095818015064110) (lf 12819226783) (lf 12819226783)) (node (lf 6241820701) (lf 140753461534830) (lf 6241820701) (lf 6241820701))) (node (node (lf 112710479093899) (lf 3424585) (lf 1153051260267364422) (lf 112710479093899)) (node (lf 15637717129) (lf 7526983229984559317008) (lf 15637717129) (lf 15637717129)) (node (lf 128107132035271) (lf 13959913595) (lf 128107132035271) (lf 128107132035271)) (node (lf 1876069) (lf 1044949471886901256) (lf 1876069) (lf 1876069))) (node (node (lf 12013707411) (lf 107212852977692) (lf 12013707411) (lf 12013707411)) (node (lf 92487031301390908245950482) (lf 6715425574329711493144) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 61028197523471) (lf 747682760227078164) (lf 61028197523471) (lf 61028197523471)) (node (lf 130307900154029) (lf 1071975468100337678) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 118207768879251) (lf 107212853329948) (lf 118207768879251) (lf 118207768879251)) (node (lf 9076653869361651826838) (lf 1008892084881047580) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 12618104422856248672278) (lf 140748629696550) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 17248985325) (lf 129753513033766) (lf 17248985325) (lf 17248985325))))) (node (node (node (node (lf 1138823) (lf 140753999085758) (lf 130855037943876) (lf 1138823)) (node (lf 1253401) (lf 86866653634590) (lf 1253401) (lf 1253401)) (node (lf 499763) (lf 900825489194156062) (lf 499763) (lf 499763)) (node (lf 9076770979996205891734) (lf 1098986069473263684) (lf 9076770979996205891734) (lf 9076770979996205891734))) (node (node (lf 9731907719) (lf 3162407) (lf 972886383511781432) (lf 9731907719)) (node (lf 1368227) (lf 123158187999299) (lf 1368227) (lf 1368227)) (node (lf 46734412128261) (lf 963875885453852724) (lf 46734412128261) (lf 46734412128261)) (node (lf 1843423) (lf 82472499068936) (lf 1843423) (lf 1843423))) (node (node (lf 43432789811215) (lf 3408215) (lf 140753327816812) (lf 43432789811215)) (node (lf 3020251149) (lf 7822230214356251344912) (lf 3020251149) (lf 3020251149)) (node (lf 1663051) (lf 1044920334828765192) (lf 1663051) (lf 1663051)) (node (lf 7986815079) (lf 1153002877862707212) (lf 7986815079) (lf 7986815079))) (node (node (lf 46731190509573) (lf 878287699444989976) (lf 46731190509573) (lf 46731190509573)) (node (lf 134702591025331) (lf 8265096191712208519192) (lf 134702591025331) (lf 134702591025331)) (node (lf 7718232147) (lf 11006861348) (lf 7718232147) (lf 7718232147)) (node (lf 16577896691) (lf 1153022669609173012) (lf 16577896691) (lf 16577896691)))) (node (node (node (lf 2483134469) (lf 3350935) (lf 16510484598) (lf 2483134469)) (node (lf 101715094446217) (lf 107213927071788) (lf 101715094446217) (lf 101715094446217)) (node (lf 1466523) (lf 6715425585324827770924) (lf 1466523) (lf 1466523)) (node (lf 1008925627905540248) (lf 1107994370387132486) (lf 1008925627905540248) (lf 1008925627905540248))) (node (node (lf 1138699) (lf 3506485) (lf 1107999870696734788) (lf 1138699)) (node (lf 15369281669) (lf 1008923970718318659) (lf 15369281669) (lf 15369281669)) (node (lf 47834058006599) (lf 8265042165009354391606) (lf 47834058006599) (lf 47834058006599)) (node (lf 141302345474265) (lf 17180983304) (lf 141302345474265) (lf 141302345474265))) (node (node (lf 96217938911371) (lf 3539297) (lf 96217938911371) (lf 96217938911371)) (node (lf 1062952877763674252) (lf 5829873772398985314328) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 12249124504285601153036) (lf 114359612309516) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 16577781959) (lf 1153022669072302092) (lf 16577781959) (lf 16577781959))) (node (node (lf 117110136316053) (lf 107212584894488) (lf 117110136316053) (lf 117110136316053)) (node (lf 1499191) (lf 8264916049926136627228) (lf 1499191) (lf 1499191)) (node (lf 12544308438262509879316) (lf 15838961772) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 16443547861) (lf 135249997512726) (lf 16443547861) (lf 16443547861)))) (node (node (node (lf 1105927) (lf 3162383) (lf 135255903092846) (lf 1105927)) (node (lf 1269907) (lf 105565196410932) (lf 1269907) (lf 1269907)) (node (lf 1548445) (lf 8265060173910305767468) (lf 1548445) (lf 1548445)) (node (lf 1827027) (lf 1062977065811017832) (lf 1827027) (lf 1827027))) (node (node (lf 42333143965709) (lf 3178821) (lf 1107999870830952518) (lf 42333143965709)) (node (lf 100617059360903) (lf 6641530507245635469328) (lf 100617059360903) (lf 100617059360903)) (node (lf 40136939708425) (lf 117660629778510) (lf 40136939708425) (lf 40136939708425)) (node (lf 1876163) (lf 7305739390291907379208) (lf 1876163) (lf 1876163))) (node (node (lf 114908697059465) (lf 3252619) (lf 114908697059465) (lf 114908697059465)) (node (lf 1071952929991475342) (lf 6641602569237720039448) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 121509793800333) (lf 891797947900542990) (lf 121509793800333) (lf 121509793800333)) (node (lf 15906726059) (lf 127552879132686) (lf 15906726059) (lf 15906726059))) (node (node (lf 47830836387863) (lf 878300893853155356) (lf 47830836387863) (lf 47830836387863)) (node (lf 105015777091735) (lf 900825489059938332) (lf 105015777091735) (lf 105015777091735)) (node (lf 8117540287063797563540) (lf 1071946881670430756) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16577650871) (lf 14496858148) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 11208351879) (lf 3375389) (lf 936856485773213734) (lf 11208351879)) (node (lf 34636696838159) (lf 112163072270412) (lf 34636696838159) (lf 34636696838159)) (node (lf 1153027620231151800) (lf 954868685796442158) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1843421) (lf 76974940848136) (lf 1843421) (lf 1843421))) (node (node (lf 112709673787525) (lf 3440973) (lf 129756869296236) (lf 112709673787525)) (node (lf 127554490237064) (lf 6420241635954756255760) (lf 127554490237064) (lf 127554490237064)) (node (lf 128106595147913) (lf 698134917183275016) (lf 128106595147913) (lf 128106595147913)) (node (lf 7315693637) (lf 1107999866670202888) (lf 7315693637) (lf 7315693637))) (node (node (lf 14161436819) (lf 734172510832263184) (lf 14161436819) (lf 14161436819)) (node (lf 12282388627) (lf 864791194214252568) (lf 12282388627) (lf 12282388627)) (node (lf 12322920488879339945998) (lf 114359612375060) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 15906480301) (lf 1153052356020912142) (lf 15906480301) (lf 15906480301))) (node (node (lf 100615582834823) (lf 963856087936163868) (lf 100615582834823) (lf 100615582834823)) (node (lf 3825655861) (lf 6715389548831227346974) (lf 3825655861) (lf 3825655861)) (node (lf 119311441748167) (lf 891813889544077368) (lf 119311441748167) (lf 119311441748167)) (node (lf 17248919741) (lf 17181229094) (lf 17248919741) (lf 17248919741))))) (node (node (node (node (lf 1204363) (lf 2105569) (lf 14497136710) (lf 1204363)) (node (lf 31337759285257) (lf 1008893184392585246) (lf 31337759285257) (lf 31337759285257)) (node (lf 516123) (lf 963875883977457694) (lf 516123) (lf 516123)) (node (lf 119311441764553) (lf 140750642962500) (lf 119311441764553) (lf 119311441764553))) (node (node (lf 13490004103) (lf 3309863) (lf 1062963873617641528) (lf 13490004103)) (node (lf 29140078338053) (lf 954875276826345539) (lf 29140078338053) (lf 29140078338053)) (node (lf 97926681115943859833552900) (lf 7896125296833490157620) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1826975) (lf 90169080578056) (lf 1826975) (lf 1826975))) (node (node (lf 43433863536651) (lf 3539287) (lf 1153052362060709992) (lf 43433863536651)) (node (lf 7315234853) (lf 900825488254631952) (lf 7315234853) (lf 7315234853)) (node (lf 7181295691) (lf 1107970729612066824) (lf 7181295691) (lf 7181295691)) (node (lf 7449927751) (lf 107761535320076) (lf 7449927751) (lf 7449927751))) (node (node (lf 83418980840616371454885892) (lf 878296495538143256) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 103916265447573) (lf 6715326497336932417564) (lf 103916265447573) (lf 103916265447573)) (node (lf 14295916691) (lf 12349038648) (lf 14295916691) (lf 14295916691)) (node (lf 16577880243) (lf 1062963871201722388) (lf 16577880243) (lf 16577880243)))) (node (node (node (lf 4630814725) (lf 3383707) (lf 15973679214) (lf 4630814725)) (node (lf 828746454143238280) (lf 105564793585699) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 4094074925) (lf 8264952087519248678956) (lf 4094074925) (lf 4094074925)) (node (lf 761931) (lf 14497218683) (lf 761931) (lf 761931))) (node (node (lf 11476770955) (lf 3424567) (lf 1071975471724216388) (lf 11476770955)) (node (lf 8412526040113556504708) (lf 6346364587667236257808) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 98531217821732469624815622) (lf 1008906378532208694) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1153045214564942040) (lf 8707601867903835865096) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 783705509597364358) (lf 3342691) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 3154436111) (lf 864776900562878488) (lf 3154436111) (lf 3154436111)) (node (lf 130306155323595) (lf 1071941932861472780) (lf 130306155323595) (lf 130306155323595)) (node (lf 1908841) (lf 1098997065730392076) (lf 1908841) (lf 1908841))) (node (node (lf 117110136283269) (lf 963877532842246168) (lf 117110136283269) (lf 117110136283269)) (node (lf 65424767508503) (lf 7822203199355556839452) (lf 65424767508503) (lf 65424767508503)) (node (lf 119311307530437) (lf 16375570548) (lf 119311307530437) (lf 119311307530437)) (node (lf 1103514964915290292) (lf 9076626829067826954262) (lf 1103514964915290292) (lf 1103514964915290292)))) (node (node (node (lf 4764803079) (lf 3358995) (lf 17181884534) (lf 4764803079)) (node (lf 10478164980977407000588) (lf 1008913530995081268) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 4228243487) (lf 6715425586424339398702) (lf 4228243487) (lf 4228243487)) (node (lf 1728667) (lf 1108013062084804712) (lf 1728667) (lf 1728667))) (node (node (lf 42334217674757) (lf 3293509) (lf 1071975471858434118) (lf 42334217674757)) (node (lf 12416508069) (lf 702640711941718032) (lf 12416508069) (lf 12416508069)) (node (lf 1477220814650114056) (lf 1008923977160851542) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 1892547) (lf 972885280778911752) (lf 1892547) (lf 1892547))) (node (node (lf 936828446616682632) (lf 3449251) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 3154485265) (lf 7822194189957278826520) (lf 3154485265) (lf 3154485265)) (node (lf 8707800064226900869260) (lf 1044920335231418382) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1071986469458493610) (lf 135249460641806) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 47830836371475) (lf 105564056289308) (lf 47830836371475) (lf 47830836371475)) (node (lf 100617327796375) (lf 963875883843239964) (lf 100617327796375) (lf 100617327796375)) (node (lf 9003002018649834291348) (lf 114360350629926) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 7986815033) (lf 134151425392676) (lf 7986815033) (lf 7986815033)))) (node (node (node (lf 13356032135) (lf 3522845) (lf 972886382303821862) (lf 13356032135)) (node (lf 10551960982613777399822) (lf 12885540931) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 140750441906360) (lf 7822338317239982850094) (lf 140750441906360) (lf 140750441906360)) (node (lf 14832803997) (lf 6051171642093026263048) (lf 14832803997) (lf 14832803997))) (node (node (lf 95118293049477) (lf 3359055) (lf 17181638864) (lf 95118293049477)) (node (lf 1400875) (lf 774698305979777040) (lf 1400875) (lf 1400875)) (node (lf 128107668906181) (lf 9127813128) (lf 128107668906181) (lf 128107668906181)) (node (lf 6778560549) (lf 1071975467697684488) (lf 6778560549) (lf 6778560549))) (node (node (lf 29138736029715) (lf 878296495001272336) (lf 29138736029715) (lf 29138736029715)) (node (lf 1482805) (lf 8264961083723387158552) (lf 1482805) (lf 1482805)) (node (lf 114912724066449) (lf 1071941933398343700) (lf 114912724066449) (lf 114912724066449)) (node (lf 7449960495) (lf 101165002326036) (lf 7449960495) (lf 7449960495))) (node (node (lf 118208171532435) (lf 774708756708950046) (lf 118208171532435) (lf 118208171532435)) (node (lf 106115288719541) (lf 864786796570329118) (lf 106115288719541) (lf 106115288719541)) (node (lf 122610110881943) (lf 1107986673805738040) (lf 122610110881943) (lf 122610110881943)) (node (lf 140753864851644) (lf 14497022008) (lf 140753864851644) (lf 140753864851644)))))))
set_option maxRecDepth 524288 in
private def p41436 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1bb295ac70f0b9648d28a0c48b2281251e1e289469e6700c40168f32a5671c8c2f484bea563023c424c92910910fbe39b8073099d0fb61f6842f07dd251e148894692af0a4419f82c70252226c42cc95710b14abe30184cea55b0044006820aa557003410649478e36019c16444c9891a1322434c94710d14aa603c84cc876b0acc0df83b1876a10a41d852a78ce64a9634a86bca54707d434e8614a54306c433f85d8a53f1804264529d89f61c143a5529b88da2062109cfff043e3e1a107c2130032083a94cd05d1fc60e247c8529782da070294ac01f01de4532949c427103e206a948c57d0cea1592451c8d511454a3e38982be8b8b1714331528d817a041a1ecc1fd02e60ecc20943d587b20f5421d42dd88d611bc16e528b8d2e1af2944c46907cd4a1e3758028a50b05b4106528382323dae3c18f6a8f1743e487a878b21ed0a9e1478037064a0a9a940c16d038d49fe0de83aea4fb02f4085527b8f2e1efa8b0c25522c2198a939c1a924e549e623191a2a4ef04fc18480bd067149d622386c588ce11ea361c6c50c9e1b0a468c42511aa234245fc95f117d49ce33f912284e3094c13852718d321af2937c25904a60422936c59d0f4549ae05e813ca4d30a641848028a48b017c9225267877a0b22932c33d0f11498e393925ea4c31cd43c4525f890a12f292ec48500d612fa92dc05d00d63ba24a9c94712a549661b8843aa4af08d41065255885a10e41985253852e1cd4376525192722102927c1750bf6169a926c2eb0661492e046888d911a49264b388429153255c45452478b7e198a922c485097a490e046924191c62594420523f8282020291ec019003e04f291dc30706a548e639f82f6a46f0c1c3c4490f92be243a91ac48b0a02011c258523386a20bda918c6ed0f3a198a917c4ff0e9548b61fc8caaa4570a3c8c382aa92bb24b4353483990722572914c48309353c5601b803f1e29489e4b288e2a44b1954330855ca4470a3c153522180de02d2562c3530f112af65678ac503ce2af290fc2cd0f114876394874aa43710440e0521990a6223a90bc7990cc54856791814b1ea5484e3dd8800a42305b40e1520f8a3219a429941118d3e11cc40d410d821a003c088514788d6451a906c67b09421572905c69b0fae2062904c24f08ba075413e5207849e117c093827ea40b1edc3d886ec85130954144520388ce1a5c41188190e62112c33b88030ea6072a29dc697240514d629a863f0a75480e411920188ce206a8ffc5ef23fb4644442447f8d02200a0e5c80110061e5c38486ec838b071400881ca88fb11fc213847ca3f70144256482d908620ae005882d105547e63ac852689a301f426851f7925e21c64af887089a31234307873709a147d6238881ca3e71c1425551f18dea0a9a8e6c48d239947be2368816a3db173c31951eb86f210ea8f4c37107d1479e02881c6a3cb114422a82bea3c705b410848c7928e231a8f0c48b052a014c01451df8b36198a8eec4e9239d476e183833090c3259c43051d99ac6198a8ebc71300a612ba46fc92911bd47564b3888ca3a71e5c3ec51d189de473e39691c4a39b180c27684cea39705bc21d51c9809e0ea40e348958c021f6241bc8371129032612c80c8a38f031409e44cb891a132a8e2c48d0999470e39d8354a36f12348db51c1855e00a241ec8890d5220f449b51a98d1a1a4c62c4881a35222028dfc573237b20ec44351bb8e1a1de28dcc2dd0e6a1ce440e51b78e7613328dac29705b946ce0b9820aa36315f435e51298cf244a28d7c45304dd46b6345866b0ae646ae35488ff91fe46a64b5892aa34f06ec0d48028a34b06940da8028a3470c1c1ac426f8cfe09ba8d0c67b0bad467e24684d0a317094c8c5519d852e1cec16e519b8b3617728ccc8db10a7255c429518984a646228cbc96b11fd218e4a38862928b255c4a2519590421ddc62748b9907a22e28c9c96711b124564b58914920b21e4496483b907624122fad18f0be9247649a891ca32320e448c518f923a24d4460518d917e257c481517f84a645fa8c5c68323131124138518791be24a444951858d02158a895c6832255460e459895f10f545fe342917ea303095412c813ca2ff115c138517d860e0d528bdc72b0e951dd6183877505620cca8bcd03b0fc23ffa4a6c83b129945de2088474a2eb1034897435d87e210d41ae5173820209c28b8c299053610ea8b7c307066d225e44b896511ad45b62928662a2d711543bb8804a2d31f6c81d516780ea04f243cc96910f145962268307055a458c2a98332a2c70ab42268330851704e4145516182ea0a22458c9691161457e24784910cc545761b5838ea2b716442db51598b2217ba8abc10305720ce28aac37122a70c1c226843aa2a305ec111514f889e06bc891483f907e24542f7514d84e209b422781c6a2971f2c8a4c36b0795451e12a81f30511451639491438e061d2a8a0c70f096144fe445893992ca225a0a1d03f100e410a0a0c141002e050a453c83d114d20a641489390d9d22964b588a4a27b05b4014513b84aa0a2a89cc59b0bb144de036813ca26b25ac44051338c7e15da898c40b225f111423a512d889a0cca895c253020a44a62298270a24f1a2c354426f84a606c413751258dc61b6c12a828903ea07cc3ec512384a609ba356c0b304911aae356863b0d55) (q (ReplayFast.packedGroup 6 0x48a29b2c46d08754d8e33b87fca6c30f4c108535f8e66467a9aec47326b71a7c89d53598cea156a9abc75312654d561db8210a6a706ac0bc53518df64caa9a7c1db097d20be21383f0825720bc095534d808e1c14257534b88de0a129a4c449224546e6232828499030eec8dc4c6d86e605e242ccc8103ce31b2417c859105d4b2696484bea68f175c9a2c65d0ab94d0e34f8286a6634cc492f533f8ba64502991c07309954c2e29280c8a5e7373c331435d88d20d7296ac43507e14b46419889e8a8b03042a291f8a56f1c6492f52b380c64c8a901c71b058d47c639984cea373498c8cad2c725b545e6380874a90d70194393833f10d6498a8b9c70b095d4536073802892d711ac4b4c699227521ae475886b058d259e39d84ce92cb01ac96a43d982da0f6230cc7310c31255e031895692bf207c8ca495984a645324a8c71f25a1253e034895892870a5c8dc4941a2f2410249fc48b267d24f602c9322926b017496b493389164ada494c06b25e5249e24292b2924b01ac9854923851e47c2490d2030a750986126826084f3093c13c427f849e09fa46ac68322e50a9614782a485570a3c15542a3851e0a8a154c28f0551098e126826284cb0934132425d849a097212fc24d04bd12662418498893f120c24f4281849e0a0213ec24f04f909ee127827a85870a4416144bf890a12fa163c291058d0b1614882c4851711bc14544c1890a1302461c8d51185222646a888890ff235443f487591aa21d242ec8d510b9241e49a893291f724d448348d3926a23ea439c93510e520d646988349097234c4254833925220ca474c92911d1215649488548177253c05d48f9929e23e2478c94f11e1216e4a7885a91df257c47748b392be22ca467c969119d217e4b4885e906325a441848f592d223d23a8c96b0ea122b64b588ac82d725ac0b548bb92d622ea1b7c96706dd21464b38850904f2594413479592a21e523a8c9410ea1233e4a187508d9f24fc36748cd927a1b3a326c9250c99232e493864c915b2484326485f92461932212c8cd0849213646784249063232c212436f915a0dba0b5c85f02d502ee42680ba801720c4005482f905e002a413c827001520ce419800a906b20d4005530584a64c129a0c73309914c3e032930ea54f187495352db80d64b6a1f7c48d07dd4aa624692a885bb0a5c16e528f852a4a3a153c6f9054d493e248924ea4c701ac93152938d2e4a4a78ac03b1e2947e624791f8a40f1a4c90351fb891647ea8f2c29523c947ce24591f2a39b01f48e6512984a644a20bcc25702f10c4614c83108a4f123c293426b84a609aa136c25304d909ce1298272857f0a5415f44ad891612b2259c48b0965133e24684ce86fb0a6c1be45a78922169a143c255050d0a3612a828c850b095414244af891612ba255c48b09554c7e39b931ea41711b4905519d80fe46728ebc48b23ad45ae340916aa67f1534257533d886a10c41f4533b8b36184299cc1eb00510cee0968028866b0cd4215833aa66f01cc977c7332389455638592ee92b711a48aa48d982e60842450c37f038d21ae46988a08b5f030c09f44bd8e621d4c376449d92b621aa24dc03d090a2264450896711a62364475849b093a12fc25e85af0b5a1a3c99ac5191233193448c85eea667003c09f53319056239294ac68325294a7e39b929ea65f16cc486c92d0ba325a448645c58ba21712996c291068e0b1a995c48309390b2614882c8a653114421d52d185224c3c1a392d0a64f052404652c185224b02992c64d123324644af8924a6471c6c96b460da4a20222303c60d0c0d4abe03e92ae8b87170c33153218e5a1d2a98fc48d00fa183c267531d8e5a133624680730999215e4b28856a5ff08d497f531b803e051227fc70509fd4c66269874aa62f1a5c36044ff8b9a13fa98ac72f0e9523264b588c9084948be382922ea5d71cb497552d785224b5a989c10503854c463808092a61f1c7c2b7925ea61b1b8c3c4530b87764b6a984c4672261177e246872d09ee13322edc5db0ca2177a258c48b09614c1e92f88e78256216447353058cfe09b2981c6d30f114c06215835290cb259443252ef8916013497752ff8c0a0f7410752fd873e0e5421d52678522499a97dc79f08754be60b381e8a55f1cb424684f3255d4bde36f86e100514bd619e813ea5e712141e292b325b64b1e96388e8a5e31234380804d09d24bbe2ac84ae8aaf155c2a28662a5d71c1497546078c0e198a966c6050421238e96688e287cb1e6c21d43e187c20f9421d495b91a6256a49dc96712761b3a4acc723090a4acc2f488e90f9a24a44ac495592ca2552976c29100ba499e392926681271d4c3bc409188e210ea000c0910002024a975c4e90e954ba6241803309394b9e3a98788a3c708b48f152e58196058a27fc48b09fd4b8e43c8882a5c30c3c21d5249a492236296fc2910e4a0f1416452dd8e5a123427984cc89ff014427f52db85221c9c16452d988e61a7c40c44ff89fe12c296bc33f058d4b5624282910e4e0b2425f83b70bc21f62969c33d02894b4647492c7058d4b3e239869f05114b364b28841011d4b2e2e681c2a593464c47252c79252227a962c6590ab54b0e2ff85fb0cc54b061a082c6a57f1fdc21d46198f0a1bb230bc6170cae186295ec07f236d4aee31092b98b36185295bc7970e1e) (ReplayFast.packedGroup 6 0x135c867550b85a20fb24aac8d712aa1f32a84c7550a4d541e22b8800aa0b17e433154b18d0a52c2a73c68529cd06be0d783b0aa071c4415f55018d0a453aa7fc2cd05e553f620482d105e50d6e34d881886af0d6c2188356a60b06c498254c9889e5322a7dc591115953e616583eca9ab1f5ca6a54f78f822062a7ac1b10bad53ce165933d06a953c60fc8246a9df11c440d54ed8cf2453aa75c0fb22fd53a633b8697103e1b02a73c4572245539622b917f0aa611faa71c0cb0a6d53860aa8358a9bf045ca3846bd8d2a189435e54c78cee531aa2ac44b28a953762d18178a8b31124a2c54db889251de2319176a8bb208c2258677100251dca2e844b104a3a62a6cc44b1005535e222840d08f153560fd83eaa9a71a5c35f54d191660e32a67c467299b208423c54cb90422002a64c1af04d5502e22f87830d261464093940aa2eb118c8ba54a9904a52a2a63c825100553160b894c38f3a169aa60c44928a952fe3cf93f4a62f208c98b54bd824e51c2a06c673281952ee29b86430d4552e61b583f7071952de33386a2a96b1c443868804a31703ec8c5545588ce5152a59c44b283f2084a0f54b188ae200aa57c45704dd52b60bd85b4a957146429b54a99002200ca53c7090f7e52963718778a9471c2404954a18c8216daa4fc1cd0bdd527616b9288a6fb11849be549b880a11d2a4cc6a3120e2582a4bc2ad06e60eaaa34c67708aa1a5c40f846d1006206440d876d28d1524607a9490a92b0c1c2388358a9270dc415683aaa92303a4014548f855a0bcaa46c371075d522e41d8576a91319642b054878e1612c2a42c38f290722e4489548185a20f9aa3fc67728ed51f633b8800a8f714642985479903e2002a3ac67928e951de34b881f0d7d51d68949123009203b40d08028a8e70b041e4547188ba1a440f387cb05020f2ca37c8bf110951b638784aea8d7207c401545f88a6517aa34c7310395519e40f86c2a8cb167c0bc5463922622e41c8546190fe244aa2fc67928015176312853b08ce1a5c40c873123a5516e223945988ce45daa2bc467088e5156410847aa8a70ab4a2794518fde0ccaa27c2ad07595136223941ea897166c309544981f245faa23c7ad0fc9511607c826aa8871a5431286bea88314642bb543f836e0ebaa1ec077005150ee2c386c2a87303f419b54378d32451aa1ac44b283d50462379410a8671cdc2645431853a0cc2a17c69303ce12dc8df8280a817502c2bb542d83160982a15c6db0e9550a61d99427886a0ccaa12c59b0ba9508e411847aa84306f4891541f88c611eaa0ec5c10cc5506e25b85f2a83319e49a4541783b60f2aa06c6952819505621f866d01c2504e0cc8264a82304d44b4540f8c5619cc35f540d8c3a1afaa05d1bd0501502647c887ca80f1cdc26654058a4e198aa01c4930a61500607c8270a7ff01448b953fd85960d4a7ddc67923113b2633c82709d3701f42654e9988c2101c23c484d909a3a6c03580691d313a6e4268ec900ce3a6a426c05b00ba017c7dd43c38dfe4e621e0c22b25090c6e02c814d011109a610f9397111a00020e4c0490392094c134866281770a3c24288431082475449c922724464b6c92f84bf06360c541e183c103c22134415852101754fee383921ca27b01d489e53f98e4e0b1a994c7bf06e24ca29fbd399029e492a9fac16f06f947262e791c8a63701d498d8214a7e700c40a7924b27a14dbe9b78842a7e31a5c40c53ef80f24bba9a8c5b126a14fb68c9805d052200cc379882b265648a429093eb8cda15dc465c83b11954fa610e83bb07f94f9e2158804a7cb210449c893ca7c74994163530d8dba4c329f0c07d0c290a8e1c182a2a78b1c4c9e2518fa31e17ba9efc6fd0712022444682a891431bfc45053dd8d3a44ea9edc16102194f663cd837ca7af1aec2c453d5809a12b29e9c6bb02b616229e8c6f527314f3e389805309654f3606091f8a7971d6c18853c98066023a9e3c6e30da61efa993c02d00b24c9a9e2c05309614f0e2fe85f70cc506760ce82a8a783139449f53bf8de64eea9dec70509f624fa99fc051267d24fe026893ea7774cac914866d0b224ee629b88f911954ede37e9398a7471c149d152c18e424b029dac07f23b94ece3908934a75b0e149d653b180fa473a9d7c6ff24514e9639693a4a75b1bf415453ab8a461d7a9d4c37107d5218e39692a8833b218c0ce53a7811a494416353a589de4aa29d1c4e9095d4e8602c930f273f4904045539d909e0392910c23324414e6e230913082a701b40a980bd25e94e6601b831d24454e5e01e838305514e5603383bb05914e4e487864ca723193c30a538f889a45ba9c6c0fd0abd44e60db9138a71707bc0bc53898cae1af29c3c8e1106e0aa2595c06b0e4e4b02576c6ff2446461c9954ac9839e209a448cb2b1592075c57645df80e6177a431c86311214e160d7844f27071a0c89148a1807e4cac15485a91141159645e83ca8abf157c3298564a6ab24e497a92db003e4d5297ac72700d624e497a82c6a7030d449bfc73523690cee0b6833b2509170e2e485c2a6fb101c23a537b90fe098a9bcc32b0eae4da29bbc46108ed4dd62f193738d4e217c49648e780ca4c3c1a188e6a6e30de4936536fa32648a29b6c30f0dd94dae2e984b2a6d302fc18853678e524b9a8ccc6f7017200e419180e52332))) (q (ReplayFast.packedGroup 6 0x158c70887911a7630f46f28a01014e0bc45ae8d3107560fec61d4de58e5214248a14c3d9a4a34b4699842d0caa10dc32f8d410766177461e4005800a34a26b8c05f04b209540a283511a5e35b63938a36800b0014518c7911b65001651889cb09d600146ea44e98d761612002c6f92732223c429814f064600ac27480e5000a4fdc269914489d31be40158d6d1ae2134c27d84e927ee017c7114d718a5247cc2e58e3d1adf1ca494e4d6d8a5e1c0c37c872914021d2c26984ef27ee017c7014a3193961ca40a7832309d600ac2168439066e198412b86550cbe09645188d6d23c2013c38382b305da158c6ea8d6f0a5e28046f88ddb1ae6087c02e8089108224e49338e190f2e1efc3a585050bad35be3948c3b2286134c6f28d6f1ae635c402e86f707f64dbc0444de584a62ec432a865f0332062c62a8b5d0c5a175a6eac655085a20126b6c02b085a19546e4805d100a053c3818d6d1faa1ca494e874b1b9a134c37b92291b0749240464d6d8e5214bc6e6929d1fa928c64e582e31462358612c825506a20512518cd61029e0c8c275802b1a9e3f5405c8a3110862144072852f1b9a13ec6b64a3180b200ac0468a31063535b6041852902b6161a6b0c2e305ce372a69ec52f233130f62d88389187933c61ed92ac94671a34a894a31843e08746b68dd11b0601449578dcd09ae373a511cd7d02b5274612c82551cc9272e3c68dba89d7095c12c84eb13960a548f08029146627441918dd493a3195433085630872094c2198d3d1cc6288c1aa8de50682292407089d094470b8c3c78e56939713ac2168439066e095c219825919e2384451189cb06aa0a5c0148a311ac237563c68d3e9ac314bc7214a319c22094c4e68d3d1baa035c06e8a309397384412b825904aa557471789cb1cc637541a08343006e37946b08297027600a40a38a309397557412c8255028a095c12c8dfb052e00a424589ca9c87122c3c68e129c5f557412c82551a7e0d0c0a28d229c233844aad8d3c99e313ac2168439066e198412b84330caa09642b1848b00520a5c1aa8d7d1bf655747088cf11a79384618e83231ba937ee6fd8343067e379a6fdc6610cb6195432f8d51068247626bec25904aa0512678cd2f1a4634b419f831f2ab913ae275842d08720cdc6fd825704b228cc18f83231a5a0a540148d370646123469a825904ae0c7c69691e11a6634bc678806b0e4e25ec67b803309ae28da678c6e50dbe10e42198ac4946f096412a814523020cf40a393a6946b49440464a33885a10e419b8257085a195412c8a330052200c4108a2e946710b432a8803104228aa511c25704b228cc51a8028940334dc2978e069397095451b8a351402049c6aa852f1a4525ee0ab918089d710b421c83371bf6095c12c8d3d1bca288c01482950db21b846ea831d1afa38442758e2f12f633c444c91d527a21d2c72b497b852a34f42168439066e198432a897b1466158427d84fd05ed25ee12989cb052a035c4bd80b105ee13ec72144eba38a13ac27482f69afb10b421c83371bca0a546ea8d3d063a094c4e586e10cc2195424983c30ac6222c519893901ae390c4bd8cf11c5e47148e88d1981620bda678c25904aa1c9c0358cf0944710b421c83371bf6379469e877b04b20954245848d1c2238bc01c872700d6288c6ea831d0dfe488c6be888a944737942468e2f00d61c9c2458e1100721b5c12c8255057e288c72b82ef1a32053c26b808d108235f649c8cf1a5ae0b1c9698d60944737942468e2f00d61c9c2458e11007233c421c824b04a610cc26a86f31afa399c46f88e9265648a492f84bf0cda14b42c8868f10be24042bb8113067e0d4c4e880e11445399e035872704b2095444f92b3058e358419e8e431ccb055c09d4d7d891638442468e2f09aa1cfc6f2806b0072346417d814f07420e8c0468d7d1cca210c8c993509bf7198412b865504b20a5c014848b0ac6557c69e95611baa0b7c1718dfb1cae1f7c73488071ccd55862458e110072094c18e8a35139a035c518ca311cae122c70886ff0072123471782e91a32135cab14a3192fe1234717848b1c2213544918a31112602c44248d1900be0232aafc6550cc2122c2b19561063e28d4ab2955f0caa19842458563063e28d4ab28d370e6a10b440291430a0a34e2ab2c6f9091a122c39a842d0caa00dc2978e030f223834402914305d2134c685956380be4fdaab0c48b2ac20c8c51a852f1b9a0b8c3c88e0caac334b4171955f8f2234eaaaec25704b2288c5108028aab70c7c696555983ae09ea909c67d08a2484aaabc2cd059e467aaaac0e104c5554e165840905f555460db840f0489502633480e104c65024a9d554f8e161c242ea554d8eb2198aaa5c299052e0d4aaa4c66b2859551e8bf804929cd55160ff82050051550e30b861b0b3618e2aa0c59b0c3e175aa9fc2d305ed54f61868358aa7719a4a5555398f661ee437655378f8a1e9c3f2553588d61a741038288aa671b7436887beaa631454286872d233d54be335950eaa5b11ac0f98284aa571a740fa8286aa5315cca93c83b1235549634e81f50511548e235820305095486345951f8cd6543ca8ec9050d51546e08b827f2a332204355485d90ba24daa8bc70f267e12c4a8ac10104e5544e41e827eaa231884a7a550f88860354131550d8b16157a857d0af1dde) (q (ReplayFast.packedGroup 6 0x37d46f88dcb00be345e37f93f69a27056c68585050cb600143f786550d7e1622685c0050e0250ac3bc4d078e02152c3bc86db253933ee4b2800519f633da681d21901c934062bf918099f7342c68d843908663404171835505da0b8c68183411a0e34843f78d1d19f61cac3ee8d1e99f7341c14a8d0b0caa197c68e8d13009e0acc67d85dd0b620e1c6324d138e02095c12c80292aba1b941b28779130215fc3a54d019a36340461e8d129a03340438a872f0e5a340c686834100d60f0c89f82c692cb00143a989651cda398438080930a52345c1718f3319ee3404685831d078600dc44788531396358467c4f33800a1d4c38080931a2e0b8c3948d2d26323cca9ebce2709ae3822696c031005a34b2799c25904aa001438080930ea6345c9eb857f027a0b8c2948e6d1e66017ca898dcd1a66053c18e808d1aaa210c42889caaa273ccc02f80050ea61c040498d1705c614a412c825527ae14142bf813d273e0234421919324521bfc6e853d7800a4996380921c9a2f1ca468b874a9e67001438080930a521d4c8e887291cda380c69a8f3311c248a437d86ff1c66373c1718d1722853cce0a7884b2ac24c9c6be8d569cc325f46d94e3989a6135c9778e2a92cb25f44b28db299db12348e04ac9900e39824b2cced12fa0014216843906621c3456487291c7230f44b24e39a3a21ca40028753187a1ca469c8e271ca600b40a7805f0e460234420893924ca0b1c1718de092cb33b44be8005085a10e4198870d1592096412b91e105c60abc15687530e52390c8e8843904ae10b412984330caa197c3c4880706a620048c087bf028e175c0e082170002210449c92271c7225946f74d17887210cc12c82550afe1e2409e835299db25f40028d171a261ca461e4ac984b2095c8f084d325de2b2490e8d169593134c56484d7243a38aa564c4d3243a38324bec0050872095c216825919da559c4be8ac923c20cc47364ac989a64bbc56484db09b2495a564cd0d09aa342a4becd0f085a10e412c825719da4e048f083312ace134c12a84d92abe38f469b8f331faa388c147831d27a24fbc8f8888b1126057c6ac8603109225f457280b900b2362c564831aa703343c26d8e06a60f28046bb51c38f1e384a737c4390866096412a814523864aa26b8c843011133b612b8259260e36ac9c091e11ae200b40a78ced2a26466438c805f248a023442188412326489c73993d32ad21e3c0ad8e130de648a429493d71cdd55a6347824b02261e3c6798e130de64cac91493eb8b2214b49f555678f1e36eaa89cced260e36ac9e984390866096412a84ed2a26471439d8355028a056aab1cd631afe364449e81670432379c0f483b723694f4e3c78e4ca50f016402d8d5d239a35228ccc78f1c6133b66d5938119da00149e9928716ba201c71b87db233155860169327011a355c02e83511bb94a1e0028dab270233b49e9825904ae478439f8e27250e4bba9e9c7530e1a0a5432d843327a6389c24687330dda467c3e78818a7a72d7471c52579c122d747014ceda60e36ac9c08d71029e00b412c825723c21c6402f808d1082489c73985e119da382412b82551c3e201c70c87df124e37c492b8d8699db4c1c6d593811ae2053c0168719248a017c0468841244e39cc347884323261bcc99592290cda1644294852d19da36bc9e98dc699db1dec125825904aa044c0a28a370aee0d444808ced10bd35c612c825723c200143b08d391a6600cc3c78d3f16ba558c6b88d350e32017c921d2431ce535c60198b5d2ac635c469a53819b564c1c0028761087210b4198878f270234e46968d3f00622d7469a871900be558c0468841244e39cc6b88d331cdb1c2c7364d7180be1c64674824b248a023434788431ae2464c6918569277d4e063c78dab260e55849c0805f27e63652ab0d56116ba36eaab0d5611ba146de8db82f6aacb13e42a585cb0955558e0a39181273d4e0639f86610cb6195432f92f327e61e3c02e805900b638c46ee8d571b124e041ed82fcaac34fcc3c7805d00b239346f08d611ab9557e0a78d36aab7053c6945513a30213b421c8433086e0d649cf8b091bf61cec8da8967239a18041f58405163d4e7e0a6814f1a454c1e983878f1a354dbe05c814b11cf15bc4735307800a34844038d1f0fb61fbc68e52f780ca4c1a943c0050e1a0a543a984370cbe451428887330dda201c3f787a29ceb014494b4e6d8a96024a6b4cd690e6a1cc46f64d699cda1ce46f34d679ad2201c6b34e7380be12fa700c8071c0139c673a8e6b1ce2201c7394e75a50e1fbc73a52878e121e5c3f78e6f1bde47ce3a99252a3331fbc7195145891612342884e698e163842733d39f124d399636d87789cc7095c12a86030419395e15c83309c87095c12c86e9250d38be38584f91c23152c2574de5908202326eac25704b24bda628c2af00a930f638085050e9530ee4468088800b00146db4b5d89da4bba500c05b04320222002c0051b5d272e05c814b01c913ae35d847a800b10b421c833709d6272c0028cfd1402011c6d086550cc2011c2b18043064614bc5ae8d770a5e195433085630a0e4bbc6288d7509aa35ec39491431ba92d766d5850725de31445ae8bb19b4a13546d94b5d84a62ec40218045085a10dc05382f116ba0eac0c58c3a940319842168655086e33dc02380450086) (ReplayFast.packedGroup 6 0x25ec02b8d2d1b6e259492a808d1082489c42191d50036374c69d8d5f1b1e0f0c9fb936f124e383437e8e591cbe4d5c72e5255a4aa13ac00693b309b250ae9cf8e40a76738ac26d8e231c0639b48cc539f89b2135c7248e2f1c19353e6a7930f1bad36362b7924492cb13ac041807f12ca0bda6c3c4e51cd1259621984eb00f210e403f835300fa015c4bd80831b6e0bec9cf8d3112ca361c6b1878f1abd361e9908841127233e449e93b31cb133e66f1878f1bcd25966db84d325e63404a898cf909b636346ed8d8712ca24f46b9889f1092280267cd5131a0234ec6c78de319f202e4a1555139abe136c6aa539f89d601fc03c807d00ae00344bd939f1ab2134c0418db71c824e046c58d371bbe521c71e802d01720cfc2e681291aee2104500542b825239244208965140235ea9cfc05700fe473e03e80791ab2362c69b8ddf264200b405c833f239d4c869938d28a5e7152c8eb52cb8e661e2294ecddf067e3562600c55324dd21661a3856f10b230024e8c25704b22742912c25704b21b943738028a4331cc43c451e1867a47820cec6fd071206728f0c939058d473e0948840908b0cfc10e83bb0636494416140e381c6214c4224f33a27e488a735c439085a094c12c8109021a012c1994e6189ae497a721c25704b20a5c03f80289c4f1bfc01f924b2445215e02e808c82530a4442b8939058e0b0c09486cd03ba209a70fc62f0c4a1322708cdd5238937e60a381409be300340a24dd980ee05126e5ce452582377a6c6c4db1c1135f6219865b103535b60eb8d8c9acb095c12992ca9a83201c0e54d318e664b9a4bec52d115925ee2758d290296053c6a5806d19f913ae6d584eb12f6141c6d7497b800a13ac6d58d1d085a10e44bd8331055e375415882951c8625f43b786ed091a0bac177843308ea34c24bdc00509d636ac68e8257086609644bd82950e1a011417782bf005212348988d31976229ca4bdc00509d636ac68e8da109d636ac4be8d290a5200e46ca831d0786223c42989cb12f5345e01f86ff1a2e0f0a4bdc97b1a95348623a8d1e92fb13ac4be8dab0146161a523ce091c921354713497d84ae09644be89d18dae1b64014497d800a13ac21c8257085a096469080290dca2744177897c93a3096412b8d2100521b94002877904b2095c6908029091a375400284eb1b56347421c842d08660cc41708d31148e380c6ed8d4106aa384c4e883411aca3552698c439086634c42468e2b1bc610e421983551cb227441a08d5f1acb15bc5264a47891a10e42198d6506aa27446fd8a4709aa46626b2cdd51a8310e42198d3192f60d4c9734d21800a10e421682950dce25f268ec70b008e13f47084bb19762368268dc6e50dae15fc3bc4d17a30e48a2686c78f1a7d341e330865b0caa197c69a831d25e533e66af833f1bc533b66e4833f1a9d30ee12b82590916011c0144981887210cc683497d86621de2275c4390866096412a84eb19f2343c711955f1a1a39144be83551bbe05141a0815f1ab215bc586497d89d6343c67c8e2300be346caaf8d3712fa390412b8259052e34747ea831d05ce37e44c08c3b0052122c70384d71a2d30ee02f8ced00a2135c70349819bf235dc4c082a398760a8a676c31d011a4fdc42186ff23aa381c1518cec9a3b13ac4be82e31c81343668e80050ea625f42758cf91c821ca43c48d0f1c46017c68d8439086634341a98d6d1bbd3436002897d09d6390421c842d1a1a0b8c1984d0d8e024c4468692249a3b13ac4be8e41000a134c9324d1b84ae096469691e11a01344e20782f29a1b122c394825704b20a5c01484a30e9533e6275897d1c82473c27984eb1c7933de0469251258133b60288d76930335dc10f8df88c1b017430692c089d725f42758db292cb095c129804f074208ec0e044eb92ca001421c842d08661c042758331130233dc68d8d1319da3434171835526324dbc6be8cf89a270abc6ea4d0b8e56207267dcd2f1bce37749b78d5099db0a5412b825919d92606216843909d60cc44b28cfb05c637ec9cf843306b20a5412b8259055e00a40ad89809a0f0d546be4d01805a00cc6994cfb885a10e4275833112ca096421c843304aa0514171835489d700146838cfb2ab625940028d0719f6342c6808701087210cc275931506a9288e6d084d71b4913ae4b280051a0e33ec6858d010e02344c5118d7d085a10cc68e8b09264210b421993d709d6162a689cd7d02b6347a680c439086615fc6808359273e344c68fcb0706c22bea68ecdfb05ce11d2689c65b0866208440d4d0b800a341c67d870112ca10e412b82530866195432f82590ef21b9437386db0052344c6858c3d0baa0b9c176835500aa35f49cf8dfb1a3a102c20881c49a3b35f40ad8b069a170014689825904ae1c043bc86e50dce00a401586db1a0e33ec4b284390866342c171804f06aa1d2c269850509de35f49cf8d21108621048c992271a3e34747044d1f9c6639ac9878d649a3b4d446bc4d0b800a344c12c82570e021de437286e7005200ac6838cfb1a16134c2828dd12ab614142778d1d1a42210c8ea93ad1c2a0f0c6a04d1384b2095c00287010ef21b9437380290056341c67d8965087210cc12a87ef1a1614142778d131afa0d54171813d09a6051c6908d1f1bb13486046805f1c4d347e6a2884323aa0f0c70f4d1d9a62)))) (q (q (ReplayFast.packedGroup 6 0x10cc698896506a5349e38d8d26927b35640a68a351279349e6db8439086634c451b8352928f2b244948cf71bf6251c02c8b5d19f305340464b5d908224e49018cf8959300044948ac916ba01fc0a6894696bb01fc6b08b5d1a1b05346ac4b5d96ba33ce0a68d5c99e305346a34ac9925200042468e43009201fc5648d770f1e35fc5ae8d78959300042468e431252012c03f80831b6e094c67888431082464c8ea893910ca33cc9a88ac91ac234347ea892306264f6a686cdb716ba374472789230e120c4c0494ac980fe1234721804b0092020c21c843319ee0d648ce82fd07b61cec564807f0f1e4f4c722956309da17844b34cf78226251a678c73b00fe023402c8ac91ac2251e3c78946959301649438d58928f198432d86550cbe47644b28e44911b043c19782f6851f37346b9870d065e0afc1d082fa800324a44a38001005600cc0188db704a60964674810f065e33c2000cdb704a60964000828f028e0424600810719e60c4c19788e115923f52147c0011b6e223402f808d1086464c1478cf38a5233da147c05f011a210c8ea91931b6e032c1298259021e0c4c1978923051e33c67ea8dcd1c5e3742446cdb704a609647118553180205540878d5706260cbc02c8dcf011a223449140019b6e1d4c006804919e6000429480f719e2464c67bce5d19d133ce0258049001a0c4c07a8cf123aa248c6ca4cf199e2095c12a884311ca0234047814d042e369438c84bf0bc246041068d4704323522678c25904aa017c02e80591bba355c1a8813a8003012c024804d0196094c12a810d028e33cc421808d0002017c02e805b042e380c6ba8dcf1bba3624379826919e237d2679cdb723aa33cc6b98dcd0dea0aa43bc83890e123852679d1931b6e0a3c6ba93511c6633ae3848778851f1bcc241824b00be1c6404692451082489c25f8cf70fd61fb4675828f10512b2641b8922928f24a44a381471b6e198432d86550cbe05343c791d91c8a30040069180928f24a45649199019636dc125825304b2017c38c9245011a210c420919323aa489c25f878f19e6343467b8e13128e15644918d238626043a67bc68f0de633dc9144d0d99e61a3c065824b009a012c7098dd70de64ebc67bc519277533d61978fd499d3154c2ac8e06959336dc015803300621e3c4a3c25304b2384c4a38dd692cb05548c049478ab20cbc087492989d62b2403b892919f213ac5648077125236dc4b2894719d233d40168d0c99eb13ac02b897b011a210449c9203068213ac02b871b12f6023442089390592489c4218439086601dc1aa8075022600340418db7049609547188d9119e639342429245097e1a3c2f281e10282058c71793ed1c2533a6275805712f634ec6f18e59005a33da4a3c4eb001a49544a3942b1c55251e26c8ce892532594275800d1b6e349c4949255273e33a47154929959236dc3a984eb00ea01dc4b2805712f624a467a8d351bba3624016808d108224e49018947067a486471b4cf592f613ac02b8965159201dc03a8db70ea6349c494800d19ea348c4038d4499eb1c64089802d011a491442188411272489c6c08719097e1a3c2428db70ea61dec12589270bca34b490192db067a078490c8cf51ca64fb47178e189a5b37b44038dee925338ac69d8de31b1e00b43938929011a397c42091e12431349e6db875309d62b2403a807712ca349c6968d2f1c56378c6c789292432397a697c9651a4e13ac02b800d12f634bc44f8849011a0004680802d005e085c6928d651a7134be4b28ac91a4e34b46db875309d601d403b92191a5e37746c489471c6d34be2758ac900ea01dc6ef8d8b1252391a696c4eb00ee015c19e8d2d1c56377469792029a5b13ac02b897b1a5a34ec6f1802d0e4e4e9a696c4eb00ae25ec6964d2f89d6015c4bd889f109202340168d289a5b34dc6ef802d146a480a693ce4109b2388a691cd3b1a4e34bc6a184d912512b264b28d2d1592348c7154d339a82196c21984370cbe1e8c3f788189a47355c69a8db719d24c9c4208939256637742758d33233133a671184d309b64bcc7014ac99a5a25942758057001a25ec56484d90e32359c674802d011a491442092271ad2348c3c78d629a4701ec6a4877b1a4535a6275807b1b6e15bc6918d911a671d4c39a921e9a47015c49382c1003a34cc16f8d229a6736dc3f08e709a4737f47008dfe99d31c6426c8db7049633a46919321108621048c9922724be12fc2b4856d1a7234dc7178d01277e34ca6b3c4eb001a36dc6b38d01005a34dc7178d389acf020c27580810e32136402b897b0cc2196c32a865f04aa02344208939244e12fc2f08d691aa24b0496d91d9076e083c6b3808d108224e49338d5d046a354a6b4c4d909d6015c4bd808d1082489c49c843308720d4c98784d91b6e196c21992b319f61d4c3c492191ad220643ed87ef1bd139763799228959313ac02b800d12f636dc69d8d5f005a50ac046884112722b246c7807b1bc6374e3938934959336dc6af8d3b09d60034a15936f1cb225ec02b802d011a210491389271592397a696c96509d6015c4bd8db7087210cc6969255011a210c8ea8e5d1ba64d5e16683529cbb38ac68389231b9d374e275808305ee0b544bd80571a5a36dc4b29255011a21049138dd31cba353c9f98d0c9cbb4b9c6db4dd389d6020c17b82d500f6) (q (ReplayFast.packedGroup 6 0x3002134c00119f9092e01f86ff244500ae0008db709d600ac02089351a1d00ae6db87011baa1d2a000cdb704960004015872f04d100ae6db80010496134c9328db70056092c1478001127a251c2b5834110c9251e6ee84d71bb638bc6ef493da7ae251c71e48659b6e00ac125828f0ad610e4219835509a600040418865127a455427f84eb12f6015c511815f00ea372c44f8849146a00b40178d24946b4c1c6c54a2384aa05045868d590ade388a432cdb70056092c1478001128e288a363c147180225ea2b5ce3109ae384c7228e2f1c990a3e12584d31b6e00043969178849736dc00087010ad6092c396828e8ad715ac125c24b1b4915ae2b5802b000236dc2468e4325e22b2451a9181028e2b146d0848d1c86096412b8029052a21941298033011a210c8c98a370d8e48a4294810f062633da432c8651bb52b1602e8d98946b12340158e43146a017402c8d50946b10cc246802b1c8610e41a98ac9244a15ac0008db725e21cb43c48a3490cb094c12c8dc9158a21947134ac98ad600046db92f1091a00ac72184390866015c03c8353146a1cb49734a359a1a381c6e5803314692b166e48ddb0062360c9d7456b849600ac275897b00ae00747118e43239d092e000824b005a00bc2b58d011a4a13fc69c456b849600c46ca8db70056092c019825304b20cbc674810e8497017c01580011b6e094c12c8ac519da092c4a3855318020554087814706260cbc0468841244e353c7138d55261e384a125cced158a017c01580011592092c686808d1082489c6ac930f1c89092e17182970196095c12c825500ee49ac01481470916017c0468841244e210c8c9824b1c8a33bc7038fd50e3e4ebc37f9245097e14642b593ba987b0b2c10a4ac980be10e4219825506aa2b240a08147011a210449c8c3c959335645648dde99db00043948db70ea62b1402f802b0e0210e4129843304b233b46798147011a210c420919312721e2419e93f919ea0d4c9298cfb021e0b8c29485531a464ebc7ea4d238916381a67dc48b00be36dc0158ac519e6051c189832f1b4233de7138d9499eb0d446cc4cf384a609640848777020d33b639487530dd21bac6764cf18ea633b2562c4eb1b6e00046788ac500ea01dc394875300be25ec0468841244e24e43c4833d27f236144938d2c958b1ca43a9843908662b143948753243e13aa678ccf100be25ec0468841244e24e40008cf519e633dc363871f1a7e4fdc1718d4e99ef491467b8e450a0a393267bc56f1ab214146ae4cf580be25ec0468841127213ac03b8cf52582377c2828de099eb13ac03b8255087210cc1aa814101063934282816299e336dc000926500be25ec046884112721c04678931519e712d467d8dfb27f133c602f897b011a210449c84eb00ee30f66dd92c11b31260691491872445251e27d8e6890cb14a469142698e024c62015c00d09d6012c024804d005600046db8865128e260461e8cf305ce09a402f8cf719e2087c693808f19ea21049138d4e9a4f384c6aa814d274133c600684eb009200ac6bf8cf11a8e1c7c6c64cf79bfa354c5aec71f16b933d6494821f2562224a134ce031aea373c6ab8df50dfe05341344cf3800221944a38981001a13ac02580490056460417381471b6e35f43f78da51ad636746ca8dbd00be087c9ef4c3d8e5e0034275804d27ae30f449e49818002251c39780151b6e1c043a98cf524a5251e4a38865002600546db80010e0233dc00684eb009a376c6ee84d70056379c4c0871f1aa22d760a68d8c928f219400684eb009a00046db82c100ba251c9eb8b5d130237ec679884112724b0416387271c6133ce0158cf301192d7600980150e0233da4a3c865002600546db80010e02251c49a8b5d19ef1d4c39486ed19eb1d4c009801519db10b432a8d3296bb0b04015800d13023564564c05d05820534046884112cb24e46e54935801a13ac38085530a0a24d24a3c00d09d6013438084d3127a154c49acc3d0db61de407a8934927b381c26b8e22926b154c2c34865800200348e8800110ca38f2494c6ff272d22364468ac3031a2b5a446c19903262aea432c00d25b913be3968701051f13bc3a54001810636dc494800109a6455414784d909b64e046748e0310ca003402591b690cb12346db825304b2390c600810f1bb60554189832f0e3635546e68935006244fc491428f800224a46db84d322aa020c12982591c1a135c7158e41091a154c1478e4311190a3e7248e4109ae38ac01984d3087210cc0068049051e38e46bd8e591cde357c1ac8059127a022430688411bc6219439d8967233a47342f083b725f2363a49ec2170432398c6c7428f828e05348c08d5e800336cc49480831b6e094c12c8001091a24f40158033006200bc7218ce9051e043c5ae8cf4927b00044948db7128e24f45648965127a123425a8e43009a495c7034ac9925200044a3848d1592390c02691c2959324a40008947127a36dc5648b5d0f1e3912564cddb19ee01746aa814d159202325aec70b27812b266fd8b5c927b36dc674800d00ae01fc03c926f127a051c6c3808d1bb64f946aa4947800224a46db843904a610cc12c8ac9128e003402b807906a624f42a98d311802043c0a38313065e02347138ced16b924f649e8dde928f2b2400089291b6e251c4b2c9651bbe017469349658872) (ReplayFast.packedGroup 6 0x1c341d9536d91ea52aa9b5c7450fd14d86234825503e6300421d834b26854d6e2289452a6a34b8c51b534d8f82527a99cd15f03954c86238878706aa1ce46ea531d828e4c662c48ffca627045c788530f8f82375292bc4730d3e495a983c23505114c0e0fc84c50c2d4be624a853499fb10bc21a8cfca5e3194432e8562a5bb0a6c72052d78c9e5222958c30b08754a860f89338a53f1cfc17d4e37820a38da94ec47302264d6a94dc1eb28c94a5625b8572a51f18842cd92a0a50f117c13f527f84ae0dcc8a9526f8c4e091a730c1391cc1499e17a807105f9499608b8cd89b4b045422f8da4a4bf044c9a15257a992495689d80bd1bf9494e34f9146a44b069c0dc8028a43f1a4c904520391f252aa8ffc43506a947863d287e49bc719ec6f151d9889e49fa8e7c7530665470e226843507320cc28dfc94300ee4d6a8dbc6d1260546760ed8222a3330124989517988760c2c3c44e71886a10ac21c8e149cd32e640f38b549cc710d421583ac9cc304dc0144e5f856a02cc17e4e59834600a2729c28922c20842727cb7f1982075c60a4e4d81660be2723c3750f4539162b184f90ac1390e69b8e3c9c830dcc0144e3d889a454c8b883750dd938e647c94ab19b138de34182729b9b1f546e64e33859a04e41ab4e31834e00a270cc44f04a60dc470c4e238a4614941884e1988e21f543e88e15a2e24db421d4e1380964a32708c2712246012493e4e0d9fda3fd43ed8ff29c0f0ab417b4e0386ea10ea700c6d50da21f626c4cd89076537fe21d917106161bb21c9c44d072537f6144913b00ea04fa6fdc04d096537d600f82109bdf1a0c81c855304e137b689f82a89bd301b49a14de790ea247a6f1c4a10ab5378606183109bbf045c349827e9bbb4b6490c81108bb7128431685da9bb7162481c439386660e4c21d4dd78ef6375634f8473103937460de82729b9f1e1c3764dcd8fa21bb2692c67f1a49372e06c94aa9b930c2c9d54dbb8c5a53d26d2c69104fd36862298105066d3666089913a9b231e149d54d8f88d610ea6a8c44f1aa136360f3869104f9362e15a82fc9b1310d419c4d87889e448a6c2c2ad05f935fe22e942e9af700ec9ef4d3b9a7234ea422c05d108935e6345951a9aef110ca044d758cce16da6b9c00f2529341e3878d0688f7119423d4d6d8d124562147c6fd051d35a602f8e609acf11b4a6a4d65813653f26b1c59b2a2135863489558940300bc5004d3d829634f26afc44128592bb6226944e919f00fc57647ed82e64d82128c06325ad05ae128816a8ea31fb43a847958fd61e521b7c7ed119d0a4e149836e9a6b110c69a4d5d807e4eba6acc06b27f1355e22594ce9aab00f49a843c180de0f026a9c4532801354633f94209a9f123494f492780d2249a46ac25311a90a2e12a828a9a93112413745558e1a15524a3c39d128d24d638789349a8f112ca634d458d0a541a6a1c5032699259e03f89669a83014c9474d3f84a6115c40287710ed6198c2d086ec897b119c90084bd103134ee34f811125b2451c39887d89a731194a924d3788e21e1c167917c9a6b19c4aaa4d338cd634be22086a7120a5522696d1d722aa0cc2693c2712a8e042a692d12304e202f48d34d23837609ca690c451036e1eec1d74d0f85964a22686c6972535341e25586832a2d28de3388a369a03114ca3a4cfd86e62c2267dc0f9299133de3448ac499eb47fc13e4cf38862109c1994cef889e09ba676c69103ae09f2674c46927f930060f9846b07cd2c3621a8429055a0cca584c35506b202f4a1e4af7889a509c1d64a2388ce11c45114ae797ae035c6614ac98d0609c2562c66b0d512b063bb847e946f035c1314a358cd21aa2511cc7106c62c7a2aac04b065e0afa2a1c5430aaa198a1e7c70923e50f361e7841d0799260634991bf04f50b7616e828890531fac3f6882892cb1a3c2c88951aa5217b24a3c16f27b124f602e92029143464c8ea88a0926b01449b548918a064c72363c03f0dfe4caa27ac06f02da08ac108428f87120aa2134c70b2ac900ae03a81448003000467e802b128e36dc04b84eb051e36aa015c02b04d213aa015c09f005609a4275897b086601c421c806d06a61b1c27a80730cb6197c03786131b6e095449a893d0136224249ecd85067e352249aca471a3a4a72363c0730cb6197c037861304aa2c44573809b1ada2b0227ac26909d601cc32d865f005601bc3098db724ca0bbc275807300da10cc038843906a625ec6fd893516122c4458684b71a0d09a66db894719e500ae134802b00e613d44a38e108a0302d411e82f48057000467e8dab128e14040158db7087210cc68e828f0d8e13ac038806d06a624f40368d4a927b01c45d88d99067e025c5844501805609a42808507128e24f47204947801a0104275493d927a02c46db825304b2251c1978106927b24f44a3c09f09d524f626980b104a609640848529020e0c4c70386f31faa00fc4c0456b80d62542015c56b00552196393806b12724f8a2b5c0010a1633f2015cdb70e024c546db8701243a10e42198355005609a40368dfb0ad6219404b893592f610e42168af705de0cc2432c97b085a10cc189809705e234822b5c02b001a09a412982590ad60c4c04b81068ad736dc015800d00ae09a41479155012e36dc1298259020e0cbc7ea8e0704962594445428f82b2))) (q (ReplayFast.packedGroup 6 0x373a79ac255060e11c421d8dd5292a45f43cf81372bf20df42c4801102123cd416f8330aba75884aea960f2ba6589a9a8d3511bbd552e010801b2a95589e23e8c9917c2308466c9265088211543498ac119a628dc43b9135232e5604a208cb50ef61e8aae9c14708fa5754b0795d32c41589622a9170ac1b115421d55d3a5b20954238830715322a5422a843b2c1a585cae956238596102460056118cf6158cb088560ac43583ca16561f8882460cade561da2d61ddc40387d31b924812897cc992c02104c897561b8042006c09d56198f961f92b0bc76d0ee63732a29c47304aa45c4a298802ac2b007c00c813eac27342c8a156118942162ab07d4572ba957e63ba95f8ac1b57dc183932102224b643c2879f0dda0df43ba82b1003e00440848330ac170fd41e554538eda514aadbc441031656dc6af5609a2e210ec19995f70f3e0ac437656078fae4aeab02c7a10b460df2aeec4410eee45ac19b87a501965772b01c4550196035c8b7877719a544be5f08b8b225e062c7d395ffabfe3dfab00cc9907ee32d2affd2ad252d57f61bc83e8abf70dac1c647a3859611a48be45a58b4a1e8aafcc307059e0d44376876f275557de374802706f957d60b98288aba7545c3ff880305621e6cae9549b88c2526aaf9c6210bb12fc60c98bf0abe30a5414b82f4abdf1e943ff51838332460aaf6c2af02060cd28bbc46522ed57ae1bb83eaabd321e451b8cd2a5a3121496855e783ae088aaead5d52b4153463b39203a40621f2212d4d1084957960a395b4abc70fec5c55265a4ca3082af0c1171ac1575641095d4abbf19c4a5555d5a86a5752abcd1712af157768c1825ca77f11b49df55db88c211de20284768d9f1ea43d586ceabb30664aebc7ad071d570e3d295c29c8711ac72155d586ca0d8c61a54cd88965332ae9c67d0f7d56361658ce906ae10d4ac652d180d64b446ac55cfab9e33a28ffc27b039a53e4687880723fd574622e88bb226a0f1c13c82c102260d4aae7c4351a1d38c6718887aab9b1c9416355cb86ee343aa39c59f0b3a0df29e5c34f2795449608892d9224a486245bc7c128e521ce43988b6ab93060c0ca8834ab8f0f7c1a955c586ee10eaae1c29d07195706acb865d241956fe14e8334ab7b1104337819904c1363622e8d8cab77073495d8cdcab7321e413055b790f622cc1c5546f83ce1a441e5946f04f955662318476a307460c1c7447988a2556423c55b58b123c8a897cc211716075465a447da25e11f2206c40d1aad373e3c28dce88fb11f4ad055b3801a070aad8c451002a54e4ad7c3af009e0eb2ad6c04305e556ae1ac835500ee49aaad4c017001a042aad3c4510f7619f440255638cf6158c32e85dca7fb4ff465a512f8816558c238912eab4b0c34077930aab47124c29c55a186ca313a89bc35506ae0c3489b559f83b60754617559d82f609caacdc6e30db61f62accc61f0b36565e25091a092c7230c4b15595a9de205c34d95938e721f62ac6c8072b19564614c829706a9527616b949d00ea0d5aaa5c13d2a95563e1678356ab1b0d341f4558b8b36187c33d84a10ba956263ed83c8ab0f080c0fe8028ab0b01ec1a95583886a0d62ac0c45d1bbd477e33d91deaaff003409f5559aab235129e5c0c3279555f634282532962514c3a98110aaf71d843ff55798d0211fc3b59452aaef37a405a557590f2543aa0bc7cb282d55ce2cd85dd0bb2187c8aa55718b46198a8ecc7bb23b155be4428e3190e2088a6c3d5350c6523566a8844f04a61a0c9c288d51ae638c46c3556d87561c441d7556b91ea174429986450b654f9623593e49b1f0dc46c75565aaca31eaab4c17b29cd559e711843aaacb0d7c627556386c611f41b28c34aabb01d41055555809a4a329efc69d05194f6e3479197122a15dc32285eea4cf0dc49ed4e438d3a081c1464cfd8f9616440f385ee905b20b4047447d9c86094caaa847d08e2454c1ca94e688fb1134aaa8e430d0a5574402876d0ee611f45768a9906e610bc14d830727be1134156833104a6499c67e87291c7955860e68222a4cf03b49338028aabf1a7c8af4d0b8e52342aaacc3a529cd390e23e8be12ab21db43b987612aba45ac23e82ad089a2a64669867101ae0d8c63d80012abe533c0bd83b3085e390aaafce3910f95576aac87ef0eee051c6ed555b8b1a40e2aacc2ad089a545caaac47d285954a63e5951b8b2233d63488cf4aa2f0c1c19955138cde0634130407180da01c41a95511886a0e6c1995453a5b2044434f8731267111f6226840b08ea102c226842f0862514c23e550790425132a7ec44d07260ccc32a83a3100953d60c6915aa7bf113415c93dea9ab11343dc87730ffd533e06b825ea98f44ac669549f89aa3b8aa44c37107cd520620091bea8eb021c1134de980de37a2a27c28900ea44eaa1ec44d037203fc135542f80de082aa16c36318f550ae2d38662a84f22ec43b5421889a0ae40dc83aaa8134f04a00c06f04214ff61fc8b8a95ef0aec57b53f988ca44c29bfc07126fd4fb61b4817b07654f961019480a70311c49c053e388de454a9efc0ff06614f6e10383eaa7af07541e553d3810e08a26e8c67f1ba146fe34f8473237d4f061b9816d07554efe3eb881ca777044c1608356a76706dc1d853afa302352a9cfc78723e94e5e2c58f52a7031e1c3c28e3ca6df) (q (ReplayFast.packedGroup 6 0xa240f58e60897b19ac56d866b0cce2b844bb897915ba18f431d866508965abc410846729b22b0490988012af21dac5698ad70f4a1ec456884bd0d362b8c4b088170f82373456c81e707ee24724b0c97712f2373c1b08ad4923b1f942f7891d12c15ad63a284b7205e4074b59c72d09915ac63c787e6a7571dac9d556af8ee21edc40256ad9042482ab55c6890d4d5aa6220826099fb1a4467e54cf8ce2533a6ddc67f1b7539be9f78e6e9ae7094c6b955f788ba57daae5c4092b954a6e0d2929a9b230c3c6c8428f80760a3a23dc44708f5552622095488b4b0dec2d256a7887200043b0842d066d56460188fd4817701ac05d4d3f8d0a34faa54c67729514d5603a935496135644584412980c204a219dc07506750f660f583d899e31b746784af78e062bda84cc60321315a962218262ad47005c006810ead4334d4620538b83464e2ab4fc4e70c615a7608a9642a50f0454943566589ce18da84cc07d099d3c4600b800d020d39de73b8e7d029e3c426fdc5d90bae1ef402684ae87531a14a7383a92d2d15662ac8dfa9daf59947a94ed59daa135476b5093a126135c84c5685a1763b7cb428efaad37197432985d8ad33110c130569788a22012b4ac01f0022042ab49c37524d95a460b881c2ad130a54b44568f8d0a2012b46c0c3087537462278dd0a6a7167c9a94add8cd619a456e47b586ea1ed2b45c4db2159363e12a8d8ead07489489150bbad0642ec26b90daad130a641995687ad063b7cb42c4d51dc95a0e26c84db21515a063348667199d31fe334866718fd5906227922525ba59029c5c5a3271559fe5d7835f177559f61f98244a3f7475c25591fb0e1e0ec2708c6851c2159ee33586690cce2f9aa88c44d2a2159e63348667154159de2289539100959d6340855a95df113c96e83af075a0a549124ae595de2b92b2ec2952cb92bbe5688d3515dd59ce06b8b9aace30acc02a566f97f234d45d0566d81ee00a2b35c3712cd311b41f3535386e64d4a9c5c3732715599e1078178907b1a3441e827aaccb0534754541d98e62eec51b8b068f6b1ed493645c78b8e5072b31cdd508e64c7c1444dff889a37fab30c5a10f9e1852b2fc0b102c139660248e58acbb0a5c179565b90f234d2a14c44d2851596638584aa9bf71c2c6fd55fd88da1f44afe56578366015273bc14d029639dab2acf531e46052475456538d1a20f413e56519b9a20729b2c37126c9593e791814f1d5159360fa86270c25592e06b8baeac93464c9744e41a2e2390421d564780e60582b22c343067e3fc2689c2ad1a252b2607d8ac8ac87117c519564184e600a4328817889bf021c26f563f8d1217aab1ec3f9163537d600b8df4ac531ba436f87d8ac3f19fc6a95609a5c6363213cc45f049e09e2afbc69103ce0a02af4c6e90dae1efaabcc4732af1531e0568160a9473514a5194b0a85b19f49028800882f088c436886f117621e41e584172a2549963d6961e868b075cab78cec84f344d445d88c904f20d141e3477583ee0b5c1f643d188760f441a946c584a658fa23bc47d0d8a50b423887752b4258f461084772bd2206440b86870d361dec65a8cd924ca337c22e81e70502221c41d9441298d57a6a16847104a656842298307087657dc69b81472a961e7cb14923d292a1e146e787732c1111de236877508ee56843ba81472bd111de22484769cd306c41394e4f9cd2393ab13d5f72c4d1b163ba84490d8958fe3429338a7af11749eb56358f1248026b1c67f1ac5567e202840b06f95576b1a955c9cd3567c734563d8eea55f6239825308ae45c4abe563b81fe06b4135562d87c658b2af1d5e3193155fe007957eac7308c41445637801e003409e5635803e006409d5231a2be48c2b19c021027958c617a82f301661d2aabcc2552af158be2088d56ac5b05ccb14562b881e0acc05382f2ac531e7c1be562587d60734140546f88ba51baa09c441282557cea7381a12be654b2a09c66f282558861c18fd4abf31a0c0d695f8ab9707b4ae54e3788a638daae8c1d52ba1348e33f845301fe348a8d9c07b23652fc60c58bf0ac1f1a7495c5603819645faafcc10104d957ceaa38e60abd344ac6ed55e583260e3aaeec7c10fc957562c884950b65574e0c9915aa7af221445f93d686030c0421f8830a7af0dac1fa93d6a63b003c00f81c6a25f539caa381c69e6b10ec195917e958311545604775ac42583caea95d31e6a1dd422a847d2c0234dc1838c9917c22a6454a8c212c0632d4897836b263a1dec3c2926519b251c4aee8cdf02f6066466e867d240a166caf9531d88ba11f464c844106d62a5454c8471292a45f408982c128e2337c34d91f50f821f3c1e495f92bd222f23bac7a3100e051c23887a32a961e143bd830719d2044c1658d3717c22a646109603263a0fcc1f483ed0eea01d493595e4a63b336454c847d193257740c5819917163374204920522d64c72aeec69308fa3264220845504ba21dc89a91971bbe510420e95dd19a53cd6b1095d508e2583c12a96251e6a11c434f8289289e0c1c12a87a303e654d422a843b0fda11f464c8a992bc61dd498e4f3588fa580423882552c4a0c1c0a38c9917c22a6466c844108aa580c21d83691e6a1dd46698671146e21f443d88f9116652ac3b09517053a0e343d287ad100a19f466e477588aa45ac3ba96278f36) (ReplayFast.packedGroup 6 0x27a255ad4b108ae37ba54cc66f14df1eb48ad49fdab7a51842db499381f61572356c6ad13fa2a6441084772962264c37286d7231651243bc4a5f819652aa528c8212961270e07d8dd08d5b2a6436f86e51aae0fcca598a512612297c220825b0d5a486c55a8411080a270c537836b08b60e3c45788bb282e2ae4410869b2c69486e013801524352ad624584910f4a1eb45578ab48ff7208490946ad82f61ab4ab489fd0ff6270c0c58d5514bd4b3634180fb04e5479607c9162a1d30ffc9bb50c18d36186a847c027003a0f74966506d8dbe1ba47d2c7d91f2b11cca924f1788a20eba76aced509b2136c8474d55891612443dd8aaf8cfa177254ec7a52bb9296e7fd8ea309b24002356c6ad1531275e1b583f70f9651ba356c44b2ad227f436b86df0d5a103452f8199156a18b43108a9d0e96208437486df0e8a2ae42468e9914de1f6455787cb096e43a24e6c48f09161ddc07e9184937711cc6fe46ad82f625cc55a86ad14be0664a7389fc8d5b103c35649b38d3a5932356c54f153a05ec3564973891612444b7c67d0bad25b6129868522bd0606860867d030106461b883ff08c20f9a0c0c18103225b742d88a9b11bb123481596e709aa4132365cd35055724143554191804e00540e18f908303009c00a81c303023e4486086810cee19940c887fb12de1aac49688791a6a0aac0c28197031a16c44b6899f139a1154abd42ab8ff61aac49688791a6a141c269848d12e626ec51d818902fa062c22a8a5b0ffe1d844e686fb1aaa235c46e88e1244e254c41b87af05561b2c31985e1055a41b47398ec692df430433b87fb0d020644269848b0d5642e449685b11aaa21e44dd88e12a9234d441b8a5b14760aac1568fd48ff72ad40c689c283232a840c689b2830343043408677004e00540e18665091625bc4f9899713fa27a43fd87ff0ec23e442d88191030242e44e6c48b091a42ac26984810a0a141c35590c71dc224b438c805f11ea14c428c851d26611fee34086d7002a008c8f284550ff611444e6810f13ae064c7ca8fa5064a3c5ab80c11304f543066e3915e9e7f51048cb88769e730634a114e4ba8fe2a643408a7b0d0a278c33e8a890a9e29cc327848d0916124479c8a810a323cfc3458a91296e1844495892d125e1f0443c88392182392c3f1873f01621442725c24d0cca16ac456841b1caa5c043fa8e4aa18319f4544947f15321a0453d8a810d1652dc49688f50a32199424585310a66430c3b0876701961fc451790c10f5a5b8c52c4f3f8d0229eca3f8a991502146434289e3049a19f4544866509161a242c88f3f296e1fd43f8892b125a21e4456841b1c96394470597018a5e16c41324f398d0a3ce44f14f3f8cca51fc54c868114f61a24351892b0cfa2a242c8868513c6093472a88ad0a322a0279cd47f153219f4544868114f6096c00a848b0046262c08480d70d563d0479c892d0fe221e479f85b1299d5bfe06b8f30adc319dcb7056fd8b061d2ab76c2532dd95bee41194d2a7bb11949ee56f98aa61de291dc46324755bde33c86be8a9f122cb7c854f2dce5bda2a7d6e70a9d5bae18f824aad0f0c7cb63454f8916153cb7c903b09aa1e4485e543b86a204fa2a7d68709a61d84000854f02b2154ca1d4e0994f61254544454f8a9e5b9c81d454fadd6153cb7c84d51c12122c3c790bf101a430ab75d6eb0ec20004269943aadd75be4b43848b2dd640447eb84d505de40eab75c6e50dae1de422a829d06620c1cb7596870dca1b5c3bc815706265be4245903b20223d5417496c71fd55baeb7c86e50dbe122c26a878f0f1242faa1dc58d2dd650eab7cc48d0e8a5b9c86d558d88da5632b7bd0ad09aa43d250ec1d503b62872b43c48b091a5a1cb7390baadeb1a6c3315179807e45e2b79c55322fd5a1e245848d09a61b7c36b96870e963beab78d011203e135c75551f7a3ee088a964d2c91cb95bbe237913aaddb19e4b7056eb891e124435996e98d72198a704c48b1c115b9e26986df0dae1d2aa4fc4db293d5b962b78792adbf16b445646b1adbe36ac3589038adc70ab419a4e099c12457a358c6b70d62457ab70c69722bd5b7e35d8dc70d5e1ad48af56dd8916406ab6dc5b1093d492637984db24924ba2732c6d11cc90ef61de834105895b660a48088adaf016cb6b534f9272489c9a782c8adaf00c410e808e9ccf016c73349618f76258246dc4491a49214e42988db093d5b562eb946d0bb15b1637c96c4ada71a5c2c55249a492215a9d3c14f00ba4e9a27ac3b70bc213d2968c05f005e087c047429185224b42b68c6f309b64ba2916d22d17015b3e65583f7191d46568ca925ca793136c9e456cd8c4a4c8ab65c6031d355b269e2857d279d5b1e3938251227e092ab62c31f24455b0e00b852687b71ad49e142dd87b60b72b60c7290e6a0bda9a2c67b268a1772ae3c4352b8d5afe0c68e312a2559462349650ad7b075490483f52add48ae01986f7265545e637f922a855700ec37e82aa939711348a99178913709444e5885311355aee07d855ead7300c4046525d8e4e4972b5bc385216956cea088788aaf319ec2ea522ba456127aa1fc0192b65461e8c3849ea847547412f4d8988961ffa56ec6670d12456c56bc90d0d492b560ea8ad388ba594a568c44d055a36224bbc44b284525861b88403287d2476237869f26ba))))) (q (q (q (ReplayFast.packedGroup 6 0x14143c7904c80070f740028027003a000c97f820b041a0f5c2ff881c80070f74246848b00061ab42c1850f05ce21344c1400387ba0014246848b0ad60b9c16f850f136e26bc269814700be27244f2871f0ade491400188e693cb017c2698147000a122c80b8fdd2092389c3c883131a36413a4e4c005091627247ad8fdd209205549f98f2a93931e3c7ab90131fb2055401986ff27ee3c9a4dbc0051d621e3c756456b89a61234245884d1306143c2bf86ab125a21e447a848d000a15ac4d7d0250f1e40822b5c9af000a26dc1ab815b019627242b596452092293452487912a7527260028f5b0f1e3d5a4dbc6e9000a00740118155028a45fc238917d0ab526be0028ff10f1e3fb24c1c4d3028e141417681611fd23f547548005091a5ae4420893913064b048124983803a008c9698d5887bb134c0a38005091a451417382ed13060f74426903f1d563fac7eb92c124a25ae24cfc69b28950f762468027003a1244105820d07ba1a6c30849978d3e25b24c6c6e91359260e3748e4b26611ba641092750dd125fe34f8a3a92f3117c6bc43479fea415c1a38f5e92eb111ca3b497381f20cc2374c6e92caa1ab4b17972712e627cc4958975226a1ba4b938979000a208451d81110d3627244f795e113f125d6b2a86ad2c5e5c9c37489730cd627cc49688792a9225d44c1897f08860984a89817b1aaa26324bad6550d5a58bcb9386e912e619ac4f9892d10f25524a878a27104230f490d4973933e265c4ba9521136d1ba64d796550d5a58bc4f289f3125a21e4374899f2a921fec51346e9acaa1ab44f2866b135e27cc49688790cfa110c130817b12e6112cb178d3d2caa001441088032402346c37449f3acaa1aac35649e5935e5c9cb179655000a27cc4f2854f0c6e1a6c51dc821240127ce69e8d1b0cfa41724d7d7272c5e34f4b2a80052abe26bc51d89e4935f59543568d3d2e4e58bcaaf89f3153658bcb2a955f2e4e009c00a81c30c7226bc4109712953734f40028a3b9a365b824f9ca3b153627cc2bf8aa11aee2aa2b94c4432a255c9e37286d70d0a5c9cb79c68520ba5bcc69e57278ef24172b92c7ed087555d6aba892ca0db00146ea869f20d95c86af48804ae23112ca3b521b800a119c40d921b2ddf119c40b56ed847a08c430b4d3d904240e2247c48f0916157469e855eadc32084a6c864f24015b4e87b878d21f15956002853aa64b4c948ac508fa11e0a22acfc0b52ca938267048a72a1d3071c1394c3d888a43a24f4c2ab2a91264e09a96ee91bb123c245899283031f2c6b64005800a23740c086772dc210b4401418191ba27a40c086ad187a28bc355892d10f2123c24589e30ab6110c335972104c530f600288dd2961001646e89e9030230f440680050d6e5c4434086ad0d5624b443c855b93c628bc69a8a7a800b007400a802322be094c2ad810f0009156e129855b2e2e29ca46ec1810ec234f446e880d0002457a46ec18113d2567c81c8d1b11ba29caacfc9e9187a060437286d71a7a1de4998801d0046371c81c915f0aa65b4c7988507027a3adc7b081491315417641094d89a7b1b9436b86810ef127a641086e50dbe50d43c4455b802a123c24580230ab6158c2bf81068dd31a6c31b418183021ba4b7686851aa6219689585888dd30604b8890388303060469e8147187a1b9436f86d7091a122c4f486e90e96142c269900f203a3aa40b0803300be02341a8884110ca3fa2374cdab207240bc40687910dd2457a535d59f087527a637286df0f111ba63fa9030830334f437286df14d61b9436f87892a0e34f4b9297270dca1b7cb94878908e21ab42bf89e9187a1154183843b06d2141428380270dd206041a8815506620a7470382fb06fa0fcc20489ad13c656dc52c41818dca1b7c3c4847108aa0c1c21d8307187a1234013801d0dd21244674837d1b0a0e5420783971aaa082c319869b0c36201c0c0905cae535c9469e89cd0b095c9e00e84eb01fa30f42c28505146328c400057258d6230f2b91c48f091628dc1318a7b2e43032c8c24d3d987a1ac422a86e50dbe1e24b908023002a042435685891a7a45bc3fa90389a7b1a842c48dab1a7a40e2b90cc3d091e122c3408777158259d440f880d0b16457c2828a311b6d5c7e4108ac0ae3b035c791571b82f6032c12f4aaf891e122c24885c30b8e2abab8cc18d299d5c5e36f86d7091a122c3a58bb0ae2b110c1918262ae2706347d15711901a25b26bbc7671aed264e3418992ae1b112423a4c3d987a5c34340970f9b5e457ab86c80d208934f6406915e987b40b42459011091a36bc37286df0f1251fc2c48a1d028e153c2489045100e2034821861122be30f40ab81591eaa3c9469e87f5207930f62459011091a407c2a786e50dbe009c00e8eab00be00cc0468841244e21944938feb187a3eb2535c789143b04d49ae4a09943a29ac0eb8a08ae1719944f4825322bd26960f389a4ae13075c7d55707822e3d9ab6ec5852db95c165088a91151211740f3951a91bb122c46e901aae0719ac33389f2adbb123424596dd215e1354b73c4d91db95b76246848b214e527c867565ba7b6593649586a2ac6b23e449855dd896e15c2abdc0cb2a75557e26986390a9d51beb2d892ca6ef0384798506da28e41b2998c2552abd486e34d96289bdf064cb5e4ab98316088a4f4c66b0cd2) (q (ReplayFast.packedGroup 6 0x1cac3cf855a9b9b1c9c739924110ad35ae054809d0051355601c932a9a7f01dca1d4d258646039268dc0bd0092000a684d13b1a03109c13840e381720524071932699f31eecab995a699e319dc34c845722463b24aa38969051202f40014bb18e62200c3a981ca961318aca3f4aef8f620f3a557c05919f1219e03c84ca87731d4c399855a8527016401696d882d305a41dc829310ce07a2554c47322c12a862c886890bd92a6e34a933a8e3b19d42c086c0877b1c741de4a9182aa49f2544d3650fb12a060268559096629ee387880494e71d5406085268007000c89e48db8006236a533c0032ca12476001891c94b3000cb414a4d80062bba524c0031bfd29160019676945f000c96e4a2780065902508c0031c812826001942c93f3000c72c49f3800648924f7c0032c2d2796001961c93c7000cac349cd80064a824e4c0032be526fe0018dce91ab000c46a49b7800639824d7c003270126b60018e3c934b000c70a499b800639c24cbc0031b9926360018e189317000c692498380062c224b8c00323e50f3e00183ce92db000c6804921800634fa450c00319e1213600195448ddb000c8d246e9800654e2372c003234d1b7e00194908daf000ca34433b80060cea30cc0030c311ab600192688bff000c902456b800624820e5c0030395156e00186ec8053000c014408980b60874044454fa042409c3f08ffa8923011c256448f82da08ac02188a0891b0174b5c448b8f5a0aa2240c18d04bd0f5e0018337066602f48e04213886a10ac1d54145800603acb364027800603cc8a640239f4e3a8c10c8f7e803b000c38691f2802b00449554005800657f46e7400380061ba4013801d0426008c0a2869b0d3e2a44508800514ce58a410a81e71f9218b4b82400584260f5c35686e9028a1a6c548869f14222a04002848b13c633dc4959135240e29143d1821307ae1ab437481450d362a4400a89e319ee24b443c866b0901122e0a2864f0426005400186e50dae122c248856b1b76354c8a784570ef25c82240ca2f0ab65a942bf80cb091d0516374821307ae1ab400a800315021a2c00281450afe5c2c240914714221a8c4b6892b125a44d443c92070ab61e8c52244818dd2084c0018023000a299c24086270c5a58a46ea970489031ba4725970e828b1ba410983d70d5a00540018a810d16008c0578005091a122c286850f0c4e18b439f8a91151252dc495892f122a20e46b687e30fce07343d287ad07e62964228814514ce58a467e8dd5142105161b8966b05c60eb2011c6e915021ba410983d70d5a005400187c10a9e2a443e58a670f8e00146ea8a110d1a093c05784d3028e25c410b848d0902122c011873f0e861f7c8a2850f0c5a15fc2048a890bfe29ec2c894b70a3224ac4568d09105237dc6f9803300be210404540238dd2084c1eb86ad002a000c3e0854f152200146ea8a110d1a093c057848d09161b7c3168a890bfe1644a5b892b226a008c287857f14f6146445684211cb638b42f4856f0501008e36f86e90426000c3e0854f15221f2c533846d000a3754508801d0046141420494f3148a05140938f6a8dbf1ba400187c10a9e2a443e58a6708da00146ea8a11003a008c20494f3148a051409387831edd153e1098003091a124434d86270c210f5e46e800284271ba4539854f0006084c310869b0e8a1b7c36b874b09165c5c809915f0d023822109c6e914e6153c36f86d71522084c318874b07ae1ba453980150006084c356884d1422278c67b892b226a36345338983139a02b4b6e4983802a000c3748a2f06c229140569552924f243c47b48dd8c5e51fa00ac0150dd2262c001801d00460f5c544906d142225b4327914f150204f452c95e9022e1eb47ae43d7a95e000a00ac6e91316084c35689e30d5624b443c952f145e000c335906d142200543bb9723082a35e454040158dd2262c10989e3002a008c0848a7b01ae56d2001c3d711ba1ba44f18003131626b4355892b226a265c508896d0d362a04af08a9091cf1f046b648dd8d56239c46e86e90cd624b443c950f145e26b4aa48a591aaa569c0bd8777299e29ea473c6e90006262a46ec6a104b6009c00a81c30dd2000c01189ad1512262c0c68d6b1f0e18cc34d915f0d02042453d80d71e25213633e93308d931a744c946b18d2e20522ffd6792e0615ae2bf88dc8007000c1ebc6ad04271ac4a3f40038dbe000c36b874b0d42084c2a7955f0c6e153c246848b17621a6c55742138dd229cc001c0b10ad6000c2ff821307ae4112109c0051012084c6ce900522be1fd43c6900284271ba4404896d003a239c4d683f914ce1f5c54882130cfa3554998915f250a28440eb8d808427009c00a86330386084c75545ff8ad6000c26985ff076e00142468027003a122c6ea846d103a1a6c10693a9109a239c7fc8ffb1d463e9c7ff8927129e18cc47286c90b525922473c98d0dd20fec52c484d804e007410686e91d6a40247db821d135917fe0018005004e00742ff8eb5201237541058fb7109a08744df89a5133517fe0028027003a17fc6ea820a8bff000c2ff80051baa26344268a091f5a3e9c28287df1f5d21362468491218117fe00184d3028e1234245901d201e3aa47d58ffd00660874733456b8b0653a21eec46d1035000e1ee8003000a11cc6ea869f211d0f5e00290592072) (ReplayFast.packedGroup 6 0x353670c892a9a97207c70a4d0388aa1ddca1c429985320a6c22a96890ec200041c3843a92e7114c4b94c018dc21b64b7e4a77806e340c9114a418b0618bc938438788e60e1a23ad6451eb60d047a5438798021164694829708e2207c407847514820e1cb228a0d152a29dc346827f110228d2600cd29052e3fdc37386e108e21e2482c8341148127ae37086d92be227acb2e410998020424694c44b08ce20846e3917098030b142338a4d930e515460082c508e22932600d455028e0422526c3631481292e43c892d146928c62208a36944b12d42704a15874a104a330c697103504260098021142a19841c381089443298c22d8a40942b0a6414a8a150cc211541984a1585320a542258331003508c6118823d0c29280e2c889fc93ff100482749f58d320a224f5c0b10e9508be1178f2913a70c8c18f8f18939f1a3490449c583ce54a2341c297053211bc341499d903e3512136c68504d919864c38365145511d65208361145511ae34692868037119c225801b081611d200dc2c50026008400d82990536112c21d84eb021e19540008761100a11ac33086e10db21bac3df899d228615fc6f1499d85320a6c2258a31087525ee000831f1b2920c618f8f7c8d0704d41a9446b8026006c0108253020e13aa1c3c77708aa5a221c0c0ad2cb90c6682185e91f59099e3368519277104f62be86c282770a6c14a838704ce1e9409d8451075904ee09d8365144904ee4bd82670f4a0e1c09d81470026009414a802106fe04f40598381020e042c341831908d60b142138831038e1284a12446b852e004c012829b0c3e071c418842707d218141f34319828e004c010829502760e1c1338381020e25ec09e80b30036009418c820d08d60b1218cc147070e099c14a829705360f9c944846b06310e0678c83851e3904f64bd8387028e0a5c009801b0536008405a8c01027a0e1c14d829704ce25ec0a38013003602d4600838108d20a641a94381852a051cb0d899d070227145014319ac36267418c8115138b045c5254319852a0e1c1338147052e0a6c944961b133a0c64501499d9e9a0e147a4497b870e5972133c46d04cd20c60098021020e4e0c085426784ce0e1c09d81470db20a5c00982990dd60a6c14a8021076e0fa41f382c5020e3c6478d8d291e3a4ca42d488310b9e172c7898f1f1e2a1bfc494888b112624e446f92db26563c84269931e906304ec0a3801300420b140838f24858b094c14c829b08ae10ea133c3870276051c009829900360a6c14a80211e5a36f48038fdf020e0b1452688310876099c7c6838314a920c614b8ff308d611a4b0d8f5d067e29021c3c1470026008409d8401080a10241c3810704a6115c27bc46d22e10e1e8bf8013004a07047898a551352062c4ef42c584a644f209dc2c502760354065846d12f645c41c389cf089229021c3c35f02750e0608a831982322852162c4690276035406581470026006c012829509d608bcaa591710d3e451c8bf84510fee1fe40e0929913a504ee09d8405145504ee09d8363144104ee14a813b1fa200dc14b8fe51b3a1b8436c86eb05360edc19e84691a1e26941f482c511324754153922320061bf43fc9006858b4b6c1628ffb0e36053c98f900109ee3a8a09dc3f302760c6423494cd14550c6609d83f3052e0a6c1c089ff04aa54d42358c0107d2267451583190dc20a64375844515110e0609d8a21022a051c13a961b1a9628ac230844b22e10c661fd8a24845f0c8c18e8fda827704ec1f9822f063203540a3801b07024ebc8b8431981aa0c6414c829b08760e0622b844b13bd0c6612a8253138a045c4f5422f8196051c14b801300360a5423584692c360bccaf892150a1202d209dc3f3052e580c09d966b05360a5411783ab04565972117c0d5088a277a09dd60301aa0a544e9813b045e08ac1198fd707063e1a117c3f3052e0a6cb34413b87e60a5c14d96692c0603544e9813b052e0fcc21f829b180227140e681fb13ea1a44117832506320e041c38eb31d5e1fbc75b4387938a051c0a4827b1106271412783871a9a352c7ae8f59106211643fc9170870f006cb19422f828e006c14a8021228904ee14a829707e60a6c6008147003600841c283871d3e3df40a48f490276343c1178fd6a28b3a7c0a4813d1e9144f6230844922e144e61b5960aa183265c8f7508f8fa638f200ec469060e0d64129845308760ddc1bc801d01da03fc014506d814e0abc179505d8f7644e2827c2cb23d141261ac897106a5409e00b800d021125de2328976a04b079c1fb87cb08ba4522802c37108060eba6d0c7771b413fc629986450b693fb634c871c92d311bc4b44f3f9e7e28da7eec68f096e15e2208c4112ab13f6618793aa9f93075cb294f6f8b1e17727b5c46f026a0a124ddc69f1375118e23191309e672ec440c498ba276513c4c54f2b8d1252da793c7ad0b6d3ac62d181ff0c2939d63e987cf0ab539c622b8685037654526f9d15b1be633b200ec3070039399e18391a3003b0d4c8b7801d0661398634b882308ce206272dc5d91cea175272cc6990515392e24a85309c8303149ae4e3d8d362052716d56f04f9389e40f84511001386689a92069c2b1a5c33b88191762206a704c67929a527f6337819913f937fe0eb951a9be7243c442432d8062017479982c886530ca4196843a9b9f))) (q (ReplayFast.packedGroup 6 0x13f481b405985c2134c1518fe1006e3fd405d904b1f1e00ec02c8aaf27e613ec4218f2f20a647542ac828f20b62bbc09444fb8176123e3c8904a85c30a8c7f080bb20960b8475a80590f22414c8aa8f2f27e6123c3c784d9001a415c977902885c3011c24782e11e5d123e37a814b01720c7453b87910a5245cc82942e1a2aa0a9a151cf8f0e260a8c01a802f1e5e3ad481b84fd127d0a9e3c8905285470a8c75a82e105463ad438980bb20963fd4959889910a240dc27e8d1d23ae24fc82985291e5e052c05c8d2485471c4c02980bb20963e3c6e1814d0546087c10c90091f6e410c16f8ff52566227c4248857206e134c26c913d205217f474d42a385460a9c2479028854f0a8c269814d0106014c08987912742414c82b90371cda38bc2a5832f02b651fc2c442a3a3ae1e44829854b206d02ee7c780bb1ebe0a8c81488911d6a00bc9da8ff5006e3f848ee807d1f6e21141e142a381763d7c7c79037277a13ec79780350c1a3fd415391d705463f82153c60d1fea4ef479780b9029614a42a590531a4a215444982e3054e3f82306d3bd1e5e13ec39380371fc24bcc8eb90530a520c8c44d43c385da402205dcf8f0e2a3f841718ff505de0bb475a9009005e40dc1e193bd1e5e053c30680ba8e2b3e3c01b8ff5206e4ef49d28f2f20520a8e18e803b05d23ad40a7805f05ce40241e182a2891b1234814450182ce06721e1c21f208613fc7c7426789e204a63c79056806f00dc81481291d6a054e039903709e2415c8e8878f209504a601b90290062099c80c83c320961cb48219037239a4e947db8f5f02a605340948f2e89df3d7c246d3a5206d0f0e1339019006e40a43c883c30f1e414c19e8d3120ad099e02e80372052099c825848d25824acc82b8f5f27de123e2729036891b00c444c893923aa248c9e896c509a63cbc8aa905284cf00dc975902882a70cfc01b902902a65b1482983c32096099c81b43c380ba136c49e89391245099e01b84ef2051054e19f805d1b86222c449893910924b041638aaf20ae1c542699043206e456c26493c307b615442c24129807e0cfc1e180b90252222a05dcd6f20ad00de03580bb02a600dc75a84d7206e406482193bd1e5e35bc82b92c10f1a226482991d504d24edc82d403782a6134c05d872700d6099c80c803f0dfe40dc821803705e24024246889923aa4e64b62824b275a3cbc829831320b6154c7329142891b0b1c1289395067a3d7c7db806d26664882133d03701761c140a984d300d634749de90531e5e0a9c44589392582487482b415381761c9c035829d02a63ad481b80370a12099c80c8d1d277a414c19a8f2f13a60a9c57e888b12720d8c16342678176054c75a90370a1212d4133848f05e240220a9c0bb0e4e01ac018903702a63cbc78a814f274e1be4246833d20a64d9c82b4153806202ec9de90190dfe054c420888b11ae2abc9118d5d1ebe0c4c294915e82a71c9c0358939058e094419e8f5f02aa02f40a092f500ea4b3a05dc06b20961bd428081531d6a3c5405d903682a7412c280878f1b82371481b815327a2222c44987911272489c46f90532566498c92e8d1d0d1e406468b93eb0d8d14068258727053a0b0426984d909aa3ad481b9019208600dc0a980470a024f44036888b1ebe24e41284153a0960a741608f2f0176134c26c84d51d6a406482180370082153428090272b524f5433f84530b9a448a05dcf2f0dea1c9c0358dc11b8a054c75a8031124624e46e9893d1ebe0cf40aa80bd027e01d47db934f0176023a491c0310dea2104445808d06ca488a0a9c6f502a6222c46b879120a6417c68e9019007e1b1c15487ad0bcf1fbc82d41539272054c9598f5e89eb450c82d40378e4e05640ab8f2f1ebe0c7401b825111365b1c44c8529203247546a189232095123e2478f8f1252222c4499043244e237c92e86c70bc216a41198634891f1c9c035848f1132239416484f524b9099e81482f11f6e1bfc6e08dc52012249464083bb113246548c991d50bca179c3638d5d2dd64e64133448d891a49446e7515f95220554aa3810ca2b703042a091f8a29b539c4ce85cf28fd452633f82530b36198ca73917f0dca29cc8a285cf0bfe131c308455784a61a6c2cd85571ac5451622b968e9a030a1c142864f1a0144f625784b10a93152429e9246a0bb17342ac504f802200341084ff382ce0efc10d81e89fcb1aec28286369fbf095c36f96a69fb755244828cf69f1b0c1c6744e6788d20c1c1a982d708aa399c36f82572b89399e22a8469060e5a9c8f58e669e671a6c7994f7d88d210d41bc904895531a7c5544f5d8c42417267cc67d19f1271622e89c4890319bc2404a9983322a627adc25527c53d3601e96da9e9310bcae34f3383f6581a72fc7491cbd373e02e92c085370a6c6e74a9b8c3a2a6a758c69d1d6133c61628cf092c311444b04e6f8d025aba4cdc4311335372603c8e6e94e7151c539476f8ede3722278c4f1266d394ea278e5287a311a41e84f2d889652a2794c29b2c4d27964f28ac09e4311c4aca4a59889e296278fc3f9282d3c761fc919c9e37004cad84f198d1e4a5272fc40f1cbd3c5601b93f69e271a7cb314af78e022bda759c45528a5228637588a09d471a6c8fa8fd91ce938de34d8e751031386634d8e158896119c6f1c8211e6628ea6dec1b11c6d) (q (ReplayFast.packedGroup 6 0x3f7a418c0131bc51fae0098e148f9b004c70c473b802638da38dc0131d451c560098d1a8e27004c86046ed802635aa1dcc01307711bae0098e748dd3004c5d846e78026352a00ec01300391b96009898a87af004c1eb40278026009a0a2c0130289001600980048007004c00146e18026236a36fc01314cd1b66009891c8daf004c52c46c580262912341c013144d198600992308c33004c504460d802627e22ffc01313e5179e00986c48b57004c4f7456d802627922b5c01313c5156e00989cc8a03004c4e444ff802626fa27ec01311a913ee00989b689ef004c4cb44f580264ce2277c013124113a60098c3a891f004c426448d80261bb21f2c0130dd10f0e00986e4874f004c36f438780261b5a1c0c01312d90cee009833a862b004c30c42e1802624ca162c0130bfd0a66009856a8397004c0e542978026156a014c01300510a5636386ff270d04ee03392de821f0f9440041098a323c62012c64f0511006e01d85008027006c00940218afe058a00dc3870589004e6948013149a0a5414c8a2b12f627ac1c3917108a2009420940138036004c0848297052a02b417b8c0102c5004e14c80130042043c083858129d1006e09d89df141a0b841f98409081e298c52a836b13ae49945468a850b36188433e82950532277c54a866b00360c547eb43478e4a00da18ac295145625ec1b589df088209340098021063a0c5418f826310ee232434d8d2b1b72198c2a3810e85c30e04526413b8dc21b6414b82952c62102420781090d3e11cc34186e70dc21bac4f5878908263e9440e401b853204ec00d8a2114c611741708a0c8277006c14a8a2b12f613dc012c01b0276261c4ef8a2b0026009414a89eb081210044d48a550382062c4188f910fee3e2a197c44f15910b8650e8108854f11349b242a388e21982141c59b0c3a1852133c46f2c19054e158951682571a0440241298c464a92022c2fb008a0bd203fc07f07d902ee3f587cc811f059c030882680eb018405c812a806f01d48258283203200dc26d8eb5206e13541339028806f00dc7fa807520961e3c82b8735011e414c3a980bb06a21e2205dc0752096410c05d903709da40a438c905f0d76023c141901902523ad40198dc11b8a3d7c557814d108621049229193244e15b42b496d11cba39cc294866d0b2216249dc814b8196056a01bc0bb206e00dc81484ed208500de01b8fe102523ad403a904b206e1e44829814b029e05347978f5f00960cbc2a98a90829701d482581291d6a0a0c80c8033206e02ec25a85110f22414c82f87ef20b61f8480486bb249237342d485b10bc23e3c11d8632825302ec81b8507208502ee81b904301763ad4094807520960a0c80c80332326397429484e920bd04a647288430506406405d8eb5006601d4825878f155e415c7af93ef2052017c38c9043097e4f2481b85e1042e18dc35d905e817702ec7fa807520961e4482982e520121f8409440bb806e3f84141901900ea412c6e08dc5011e414c386815320521e3c82b8753206e02ec7af814b1e5e0cbcb7c414b8de64acc035871b113e23a425f8899232621ac2b4856d067e00e405c814b1aaa397414889570cda16440ef8918817740dc0ab858b20be1aec821408f891e01d603a8eb505460b847fa407585463fd415383c305463fd402e8283203200cc6e08dc501763f841a380751132227c8c9884911d2023c8218217043e08747c78fb702da4abc8e4902920b6497493186fb0d1e48a497485190cda16ac99243478506406401982a31fea135c8149043206e4abc9d283a71f6d01d61518ff500ba0a0c80c8033068e235c47092271096023c0469043042e08740a380751f6e4abc814925d0bc24d521a3c347205212347db807d23a240da246c34720520a8c7fa8283203200cc81b93a5074f21147af434781763f841518ff500ba0a0c80c80331b8624946ac92db1f6e0cf41db834711d6212c27d808f011a410c7c78217028e013c0b691c920b61bec97485a9038e0e641d3805900eb05347af405980ea0164aae434785463fd496d83b71ab20cf44928fb724ba498c2f0848d20a64d9c1a38dd5263512363478283203200cc6e08dc50dee48ac91485910cda4cd205dc0bb05470a0c80c872f05d20b8c1738eb51fc2402401982a309a6135c8149043206e4abc9d28fb71ebe087418d884323aa4eb427a42a3891a3e3c141901905c63f8437f82e91d6a0b9c804829709de40a402f8f151e5e0a8c42191d509fa40da151c283203200cc55796d7054513f6141901905c63f8437f82e91d6a13bc814805f1e2a3cbc01996c50496414c18985532622457c82b8b5d1ebd13be141901905d23ad401982e720120b8c7f084ef10864754b6293ad0252414a277c28320320ba475a8033155e13ba246c28320320ba475a803305ce40241718fe1043e24a4449884906363d7c24684fb89ae4b42170c2ef054f00dc7f0428380a60a0c82584ff20850a0e81b828309f2410a151cfb71a363d7a141c05300a2410c2e69487054d02ee01b8ff480b304fc141968c80a740dc05d904b00b23f8415380531c5e410a094c5e720bd016602c8f5f01760a8c24790531d6a00dc7fa904b025240a426c805f206e4fcc3c78f2f20ae02f40aa8d3e825300dc7fa904b02521cec1a892e68547412c1538d1d206d016617080591d6a) (ReplayFast.packedGroup 6 0x5ec6d189509363199c3348a9e864b17344d186912c9a1a441278489090e22b44d88324936f261c6d14325890612146d18da71b6234ac9e784e71b2e59641928db89363120c24280f31b46369c6d884e70959268e348824f0546120c244848715662a94a7389870cda05ec2da890b1b4622b22e6d4eb0b992686098812d00512666244848514a91736b7985cc92a3120c24484870cce283240bc5b50ba21b8649694b68ba7101c6ab45cd85462a5c0128217131226dc333868909061224351892d0ba216cc3d2916b06ca28b2012c025132a174c15189c10b9a199c4dc86691362115c7378483090a52c46a292130ed61ec44d082972afa266437087cb13461c4c39990e30b9642aa370c2a313821224242963f123e230c81289a30faa1c4c39990f28b9b0a8c4e08485091217343e0963f232224bcb5545cd8b9a174e41089aa8b9b0a8c4e0868909121214abe89990b9a11b452a89a28b9b0a8c4e088170ef626d42428487235615c22bac1312a4500965ae81d7004a25944e3402596ba075c5218575004a07349678a0e84e3120c24484871c4238749b940778eee45ac2e9938c804b11240eb81cd004a448c33f8951143100960e681d7004a01da0c8c0cb0321009622481bb009228641388465004901de0e681d70892076c344807723722864503867f24e6462406585cd142603bc01486ab0912121449589152c7e1f04202950a8b9b120c243866903231a9cb1a853280ef1214243811300ee1b8455389e30d5501de0e6801900f201dc2e681c7032229a22e6c483090a40342e6901e96bb290c24284890d1217b48c88b09925e1aaa57ec8ed14312bbe33e87ea955f1a7c4184aa387e6355a521c2a313f6530454b4a2b863a0e2a504c44908ca1b924c3c4570d0a2a041368051126a12cc385914492a3119401293488aeb15d41518489090a25444fd8987138d278e47f8572930f1a24a5b892b122a17b44b2c1cd259d254624184890d0a115c48d86890cce2b5c4f1491b8546287c476d2cf22fe539c38a935c8b73064c2dc457585461224243824f0d22075c4c3891f2322222413e84210c9a199c33689fb152e2a94410918b08ee2642151c29914fe246c507881f11da2a3c2ba8127148611c415193f10ef61f04551457591da2a3c48d8a0f0d22207c2ba8a710912121424385731afe240c53291911456343248dc91b11da2a3c2428487259e4d740e6811312ca29fa48dc29914fe0a644768a8f09121214243868f141226ac48d8a0f259e4d740e6811312a1282614c8b09150d246e4768299151e1a442ba8a71130e246c4788a089547122424284870d1e15c4a9385ea8b871abc33c93491f76094c29d915b0b8523b614c88ec924f14cc49385b491db29fc4768a0f28fe15d45388473155e4b3c30292d90e8a2a8a476d47f0c4a26ac2ba8a710d2a1a4c2428487141223b489a9197241215c4532877b277d20962448485104927e6241848513f116e63d685b89563342c3a54aa38d2e120c24286bb214e2a8c8674aafa6ba4fbc7894aa39a1648ba54ad4e9103e5392504c483090a2822141c69505052a3624680290952175a542c5c70ff9299e07e87772dc5298e3dd916a94b31a4452ac1e71b1a47f42f64a4d8992132c368800d095d29163098737255128ae3e085ea944f094c8918271279a170a510c4ab2cb21c3c3fe4a0da72616d2504c74509b927f640f94e902224b6439885872b661d4c08887590dc611cc96792d90d32095433b947f2a9a1ff48b086050b82169a4fccda31b4e4bac6da49f3886610b437349ef8eda1baa4f5c45513cb11c437349e3a95a448a490c2070fae583a48bc483090a1284ac585232152130c16249138f5a27f243ac3710806359a412c921122e17b22bac57528ce0a6441289e10906122431186290c5e2a3c54389ab0cde06342da891310ea21fc78e951314ca10f44cb4825904a0a64507847319e1277ea30951293a718a435f45758afa209434b8483090a121c33b881f053229e453f8a0f2afa11cc0888eb313c21dec51686710ece14c447991971b3215d24e6c4570dcd2096412947e93932a8ca7589f6937b12142438572936f26ac54394af13c126a633a91b0931702bc120497b815e0912412c6230c5218bc41289bd137227144d18691091212144c585eb122e25ec33789a91329262e3e0881f1a1920963148623090612244db85d1104a262c14c89c913c219bc0c685b493931a444c3891f1112115c37389bf88b233b24c5c62905322a1a412cab10cee262c33789f7151e120c4128d472832462482e901a936f188c4db86930d222aaa4dbc917130e0a6454749a988ae265e23686e69317120c24485b502f60634a7389f6930f122424281d70bd925ee24486770ba2120c2d987a50f5a389c4d045bd8d3a512a2dcc5b90c7a16f2196c3c5065925b627f86de92af13ec146493d8f4a1fa2499c3711e2d249608b951904f5248e6af942722712486243848910bd247623494f292330fe41fb8b7091d33fe480084d51ff5236e33b880491ab0684013454b8cee152c40187fd084e1144387927b27e1152e2a59658852b00fc14a48c988ae3842418c46708961a04418489b88a609c2448c47122f921aea2494eb1cca52c242bc13506ad215619f8063058521463848755052d004e0099148909b004c73348458026)))) (q (q (ReplayFast.packedGroup 6 0x121446186a71466594c496887904c609846d88da31b4e17f430084e70bee18e42f08dc50176367c2428da70012001c10b823119fe052424e81e9078a4af46cd449d90d2211c50040bb800e1b341df8ff3093a02ea4c4c9891382279c54780130a7219ac461841b0d1a1a9c496887904c205ec2e88999150e004c29c866b090612244f085b314ca295c3d284512009279e29c868d1312004c33588c31042278e29c80130cd60a8c24282711c765a7c72a49c1802614e433589c09313004c29c866b1312270646182a3090612146d88da32cca369a4c4c9c1151e270429c868d133229944e08539002619ac461842108365aac496887904c205ec242848912562454b1f9653039a28cc49888f113c6262408b8a7e93c710243e083ed13c625ee316897a93c7120c2428a7112ce13743ef8df6938314e4009866b118617d633e848310421f4471085cb1ca917c633e82c50ff9108e0c6842289a3467c2688079268514e61518a971042119c00985f5156619bc29c8ab7090612244f08a5d29ae27040c685b5121624542f88c3d14d927860098489122517c63e58489090a076c2f849d587e227261bc84fe8fd719f440087fd08521dc43b584f70e2649b427f47d18896532a2fac2a30cfa14e455b801309121214556868f152e112c3f588210d3e484c50f8a5d0bea29b474c89c103ae062c1fd85ed1bce088a2fac489090a1f2c0f385f5204915ee3478489090a121c8cb89150bda07349a185eb02261f046eb857a8b7711b43e8881c8a730a8c2dd8538902716847234539854614e434d881908ce2a5a27ac81b1afa109c27a86630eaa200a2ddc821152d14e615187d714da1f4c0098483090e2724559866f13aa201c40986eb0b76297422894d507ca257451e87ff0d02110c3b08aa501c214e49bd88fc8b77004c337844106d61eb41fb8199290a16ea409c80700260a8c5598a6d102629744edc36b07ee4992409c2a30f0a293c3ad8753102611444ae87ff0caa10eca88836114792756151869b14762a5a4e4c2a30d362bbc54b45cd9baa166c34f93430b9a18522ddc013090612240cc85ba938f062c1fd915c937b032c4dcc17b04d926de05395cb013600a24d8c57f2b81268e34e848f051926562cd84a12b2e14340da81a5098a00a40a28525241926462a68986883f1bac39d8e3d08e24b2a012c457083e341c012826c931f07e48bf810181de0404014495d900e1ba248fc7030e024512142c26f260a10a421380f301ce0a122acc4532889108e24184890cce16d220fc051267e521c8a241bd8b3619fc48f87bb2b4e06f46e891550bb906465399144804b15648a24013884600941518013156e0a8c34287cd152d004e20f81910cca199c3e68013150d24d634d93bf08da1f5c22b825326ca0dc49d483f1074a1cd41a6916b1c4613ba009c41f0322199433487cd14f2107c2cd84230322199422b82531cde1a6c33185250a461bac00945578aae4c1248bc69b0b3611cc2478dd5051a583c2e6c61b0c3e4fba0c8c41f08461a143e6819088cb1a749ee846522fe539c38a82888323107c2118489090e17344c4819113563e54507824f0d1a4dcc2108d7914fd06462e689350d36064426fc68b14fd064652b89890d0a094c24184850d4e24b449885d111e216e426f8a8714e2166c30f8663122e064453c45cd8906122424388ed141e093c34693730d4e24ac8cb895d0b9a26aa4aed4af29d626da2e6c68d0d362b5453293bf0ef6173453f49358d0a23b48a78a0f1356230c56a842114ca594c3eb846d06e2073420083ea923f1a142cd87bb037a187c2ec441f804a2a3c2118685004a120c244848710421faca6c8d452afa1a1c3b08a1b1556093c20f898f23164d248bf89c9126a032c3348e212771107e08b841f107624c435548ef88e61f5c93348c38912121c127868d26e520962d181ff034e31b240bc69b1061193635588ef125d173624284870ae1108e01289f7054627ec2418489090a121c34d8423138e093c34689e108ce1734b56882115de276c40c89f115aa265440b864d121e16cca6b87ad13a9205e71d86011ca9173633287ea88470a8c4fd86ab1256465c9ae811313da107e2428487064b1a2c2b94025854612242428025064a27ec34489e1102e271c34f92cf228e07344ed85ed0b9a247c20f842311861f2c55183ca902f0c944f0824f004a17340f385d313b5173619289e10b9a0a8c4fd8689004a20944108d571caa08d46c945cd864a2784151832513f600942448485102e1734b1f4817864a0a8c4fd844b004a19a44f3891f1186119c4108aaf29ae3a644e389d5204a276a2e6c44b0f964df44ed4325804a0a8c2e68325102e26444ae94af134525761518aa5091212144ae9197122a2ab434789bd0bda044c08b8119039a287c9a58a4e92bb1a14241848711e6242c4d8895d0a6526c61518483091205ec0d885b51565205e01285cd1362539c3448483091205ec0d889a3102e2a7a4d8c6890323120c2438669032245fa4aec2a30196036413984531479246e47a895c864b0094a578324922307b40fb8026850b4a6c4d0855b05090c962e683251346246c57e94e722fe05ec0658483091216d448888f911da284c9078a1693470a8c4d88ab30cda2a924a8c9a11a010c962e689a313621a441929449049e120c51c94e7130e) (q (ReplayFast.packedGroup 6 0x226a636cc6d1ac5322e3289390990318e48224c6da8da4a3a61ec6d10e5612cc2884c3b86e20fc25d8cbb1005130a6857949f2dce429a600c6510b4643a24abc46f12ad2f4e253957897631ab49854b5d89860a5a59ac65301912cce021826c8e7b131c16a873c9663007c2d19404965f103c156809b29fd2bce0fc8af2942703b45094b2786ee583207fc4530ca2168c44d912301fe071a58cc431289e1ab2588c69d08de44ec14481ff09f52c0e313930295fb189c2c64af383de00a2534c62700521bb4a7848ff8d1629a447f94b695c729a460d4acf81da0324329889a956f03b436b4ab3a80e4ae2556c21328a20ec2555c2ad22c60cd43f78e62954f251c9fa91450daa5292552d45503d12a7e41081e894bb0b3c17b49f9803200340e34555aa0615548a249e38f5a1fa20f4c9e303d209c440f8ac114b9278e0f4827119a2278c54f8c1f19ae045c34b881f13ca53bc21e84570ef627e45ef4a9f93c609c46688a9f03d105ce0b98352953f11bc6788bdf0ce2035c33b881f13ca3acc21e8c4d19ae534451b49e398f22a7c66889e3183d2a7e63c81e90cee207c7598a8986c2313252bc669092a1a94b1a8534942703fc01441e983d2337a150c29f0542284a52ac0cb22dd28363bb916b0b5b364469b82c483d309c40f48bdf0b5a295c62648698ece14da2d6c1e917be19ac138886908aa34dc66b91270b5a24b466888790eee45ac6c8916f07ca032c5278c968b5b19ac893892b125a21e447a868b0cd6093406b8a371462533ca9d920f0a32106c64b8761115a569c2d68cda90d3295413841e991da307c346827114aa29742418cd1146a24ac89a9197141a1174544400b83d221a40054a978326088a547c7ad032635d23cec79d02ea169a544ccb30912335a543cd3714ff1dcc3b6829694f34c3c3f24a719c9e3e9a536c25508020ab41b8936504264f94a108309034e00a2534c68b023229963c1944094bb0d9462643e187c21e7cac94a57aa42335a52ac36318f1293e22082629487286c36c4a418cea1acc3314a3d8c5e26a251cc44722ed28b624a8532943f18bc2c34a1b88a658ea50cd5f90db1230e34688c2942f530c3314a1390662332507d12711025602506cddf19ad281e3458cd6940b4a1c971952e811f05ecab04007800e023a03ac00700e920b6003882c8d9f001c36749fd800e5722414c0071051002e003800a906b001c41a4827800e209a466c007119924ee003893a9067001c419482b800e20aa4fdc7450fcd27e63498f3e93ef1a4c08b8f3e93db27b463c49f1983e27b69038cd693cf406c35d901093c7139c66b49e19b0a520470349c18196124c29949b5a4fe256c10849ab8d162fb24ccc68b1721262625086372d3525de7018a8891871a2c61446cd97a6357c645464d8596563408991fe8bfb546423545f588e60954225897f104234ec9e592fb25b1170ea0c8fbb0cf2094c34b853b1cc2208c98b8e0922b6170ca6286628af711bc4b4828903d613ea29cc461080a5c32273c6930939137e22a86e6893b1e0c0939207237a5102208d3d7241109c6593841104e22bcc4bb849c89a318cc822449d966a1a2c598441184e22bcc2088b3512ee2c9a208c411164d122618387a319d21dec089944082e705cc2444411882209c45798423904255f2208c4110845122603d821088472b8c1388af304aa108c5608b2f08e6044475992d90cfa2ccc51a892d10f256f458c94d5135e1216398921913960dc4acd4423964e09c45798aaf16061214571441190422c9a138c271164e1044410848908220a6459a971f165e28d4211892a89135134588448785760eb2211d135240e2cc2208cb27053220846ed96f3164e2b8c581829910422cd425e8b3106c2449c588892d10f2104458c8d5f08462b3a208c8210896484c599972908222b3a242cb2f021a4dda241c3071b41108e2258410854751bc51a42718d262cc211ac67729d229042c089fc8463128ca9841498cf60514254934680a71cdc26840138dd6245a003c0530a72137c00985390cd60934244848726e6001c00985390cd61224243824d26e61a9c495891500a605245388483090a08c47148e0509f23892118c053029229c424182311c16139471f423180a614e42418489090a139c2798e0f0fb658fc70d8601151d001e0038053090612147288e351c2e139c0a48a70800f001c2398053002614e4335848309121e9411886a7125624b42e885b314fe2a1c2bd87bb151e295c6999525135508c602984df0a71001e0038a0f00a7001c02984670462208411a869b15de28644f094d7140908d600382311042004c29c866b049a12242438a1b0d124dcc2fa89e28463014c9678d57104208d482241498a72120c24287450c9a1372029c0130a7219ac1268489090e014c2fa8aef0d0e4dca029c53902921a2c02989b48293208400985390cd609341518489090a121c9b982711caa38ec273863880a714e434586ab125a174455385390846004a003c0130a7219ac4618db11312001c00985390cd6230c20d868d0d4e24b443c826102f6120c24289f91b46369c2e586011b7e1f6c02940bb8dd20ee430840098d36166c33e87fd10061edc213842d0e76553440d4007802614e43358009000e106c4614009802614e433584211185001e4c485390d1a004c33582a30906) (ReplayFast.packedGroup 6 0x7346b34d998b36324c12a869d0cc6145c6c9c61f0b364d7449081131b2535e664980ff178e19ac34586a9125a21e44959197226a296c64a8d79180e045c6ef958104f6105464381cd2a261a6c5b88d978c4e2b3a6bcc69d192603fc5e3866b0d161aa4497887114b611cc6bc862716e254d4144818d19fe55826bcc0ff26ba044c34e8c93178e19ac34586a91256465c6bc8c87040e2b3a6bccc9301fe2f1c335868b0d5224ac496887911ea358c648935d022645ac3d28777125e20e42e8919714b60edc6b580b31af235d4322858f1b270c9425a89b29af307d434e817b048a0fcc1b187e52bda31843e08eb112ad359e34d8ace9ac719ac126868b146e035c28c94cf08365b7c9074d3f89fe1c6a567c7d7277e2b3c30b4cf1855656f2490d35d0d3a166c12a8663018a248423992cf1bfa07fc72d93d901212b3e3bd84b50af1296e07f86a114b612f45898adb16461a2c354892d10f256f4aa48b251a7e2b1a52dcacf0b361a8407f8a5b1ac61a346b3866b0d5224b443c8d790882357c51882630196364c08b883d039a19f42cd869b0b1636ac7a9902d0cc618848e38d3b170601e43eb877719e1364e69f8b849af3358c34680ff0d422b3c2cd8d670cd61aa44968879125644d46498d79022e560420a883d190e28dc13181cd0d361f5c64880cb25721ddc8b58d7f8b9654326b3c68d0d422f6c08b8d790d56117c22e892b17762f3489a869b277e1f5c13d858b0f0e07347a992a90c35358e56786a101fe296c60d8c0717421a2c6998b4f1a7f18845704acf8d4203fc52d8d3f0b161a6c355902d125624b431c913510f22bc46a3868d08d62b3c6b195bd18ee11c43a2902f0cd62194685914322d5358e6498c612b0211c46438d5588121932567cbc717ba1eb43a29035159e40ba6a3cc1d180e56f45d04d3f9582556a645c66b0cce2f72636c4d52055045608a8c7483f3185430881f925dd2ec6522935c962f1974b3a4af1998e2f5cade8c8e95c3162c8164acfaa66450a522c1f50d3a29149514a5b8d42162c7ca8a5a959b1c1c3a548518c02214252dd5351a75099e183826691ff1814967489b882633fc805488daa6a2f32432ca312d520664667478b894a14422fbcadb2b7a2c4a2a2c2572ae106b652d804711d103c65d880f1005104164468ae1159a062c58b40ff84a6114c34d878b01fe3e54082859b0cfe348c6de86211ac606c43318c6d04e603b45798613098a15140d6926b29ba10bc8d185f70cd22c822fbc86515d61aa449583a9a26a1cf2082c0ff075221d40fd846d0fae1a6c9df845304a61a843428d2b0bee162c01281051662226c3c4830723d60a5c53f91450e220cd49e68d551425226e0fd87330e6a185c1f6823b22452196346868b15e11cf6583920716450ea607f950107511b5e1858336875303fc35083a91a5617dc3e787d30dd629fc48f914505c2219431380b30a2917de6b386270d364c0c30a85a319150ea6355892f10720ea43e087cf0fa629fc8a287a50fc61f943a296ce8753094c07f8f951a561a6c34286a10b1600940828b311ace114c1d486630b420df404881410dae20742188acf0bee06b2048c30701211b5e695845304a61e24a9991451a8a203c79a43a98a4e0c240628ace820b04143bb855e835b114c0148a13035a09ca07fc6a101fe094c34d859b0cfe198c8958d511a7e226a07fcd470d36114c12986a12256162407f86391afe1a14a738987075225743eb87cf0fa617e427a8a7f0d8a202c47f9144875340e434d868522fe03b436b84c50c3616846c983a914fe1d1c39e43a98d36207421884530751364e342917f01da1b5c68b94e704a6203c6c992e713960e748a24d939a16027c2874d7fa2561a6c129912f0d0a35fa07fcd470d36114c12980ff208a1f5c3e787d3101635ac53f868529ce451436288ff928e4ac207fc0ff11fd35fe6958b309adf1a2ca204d6b882633fc7ff4d4788a6094c350912b0b121a148bf8a8129ce03b40b6912f142601bc03e8d472586149c539830b07530ea41994d478a1a23fa55bd5330f1123fe350912b0b1a40b237fc7250dfe0cb207fc615156e03fa428cdd527de4d0a3c5c69b08a6094c34288ff1ace351c95d859b1a4636f43108d63251e1f3c3e9895d0cc6184c63693a309ca21443c54d4791fe351c6b3c1f903de322a6a3c8ff1a8e34ac8bf81050d0a114c54086a10b12094c34d8b31142603b42938d558cc617de2fb94e69a972074b068735246d17de34d902d201e189c11d85f90bee08e47fe901d1d52135cb6793bf0eea49841f64d47aa0223fe342869b04a623fc2cd81bd0cc644ac8bf869b0d4234fe2c493cd277e34ee67f8d3188263ff247fc6850d36094c47f8d2b22562cc48974d2b8eda4f1c8a24d2982f633fc11148ff91fe345ea7381a72a8e45fc129830708e2454c1ce91450ee634364d7898291ff23b4350912b0b12050447f86ab1ea624ac497913510e234a41f98d171a1934a6a73817b029a08a247fcb8717062da447f8b848eb31d64692c0c50a4d33fe48c8cfe9a3731a41fb8c609a2f11b43eb845304a650f49b293a906120806104820100513436683846b169e0fe46084d0796d20fe46344c238d1a308a680c335066e0b7c96a4cff96ee0fec6434cf18c36185caa1865d1c89322e509917e956f185c64584c5156e))) (q (ReplayFast.packedGroup 6 0x1aa43c1892b232e4a74a204ea3844608841f98cff0106523a74cc745092a138a73ecb69170a1e0c73e4e89891e0a2259ac3a722c5209634e8825166a03cc07389a1091e0a1a59ac69d104a3a244a8848f13422cd2744c44f037209aa73ecb850d162e0c28c866926ba044c8d585769ceb39d46d38d1e9ceb369c739c36306ca30ca684c365188d2cd689d8431166a3422736c6051cda4b0a307c69d0c12183c3318e6da79a3752735cd1f0d42162427c4b338bfe09b215fc2bf009e012c136404180822cca733cd0b1c4939460868f231a3e59fc06a80d7188d223644696f49c8b187c95c4e3f840e1f5c2e64e0b8002382cb534e3b8ef61e4a71bd4030bb938d639686109af7016c10c8d7a9c5f21bc43885d1125e52843524447888e526a714ce170f1134b68eb8d2d0665389648f874a865b1c941964e218f0635ba70ec72f14fd386e9638d589c3319f433144c18e4e13026d3c0591b4e49d270bc30b239d385689f96c486b748641ad4e118d36201c30d401da4760b5c00e4e0f8fea1db4a024e0b8ec239aa703c59b12dd3816261872b0c2d37de32792c49bcf194432786129bc70dd453f46d7a5ce1b5a6ebc69b277d370e0a68f6c90bb1aac42e8150816b166c6e28dc30169374e8b9933f1009371602380430bad1b5e36b87889b8701bc039944a9b830c2c1624aad855a2ab26dcd2bd1b7136fe262808089671434289804d0e9212ca6dec335066e0ab415884350d5a1d7c0bc4db9959a1cb417d4acd85f62b341794db585f636c69fd82f29b4f208402c4da3843a3a226d0c65f1119366e6bc91010f1e44126bcc78d0f22440a6b3c257239535361568e6322c531b676a909291730cdc3868330911b581421d476f8052284c064475f8b42581495882968e4733346498a3117b5128e45c8936871b513c93b40ff98da413202cc059158201646b340a98d3a07d44ab40598d360164183838d089a1a8444685891b56024447f84a3135e47d4375875f0ca65444b4b405981522c1c02c8f9515d6117c07f84bd146614160938b2282071f8c1df87e880b302a4583838d00b2040cad38b5d0d561d8430f8931163e25343a287930f062c8a02cc0a9160e03fc25e838d0eee45ac02c8b2315d60ea66a69126820702a407f86a1071a1aac081892b07522baa235c67d1eb902a62358f95071a14148b587b90ede1c8c9c586272606050405447239f2a1a840a08115272d1416350846b0a0a189c6bc45058d4211ac7ca858d09f3050408a8f5289db32c46568495195511ae350869b071a11ac2cd87bb2b4e19f48b5876d16ba187c2c68dab0cc6149c539800f002e0314acf446b8d420e342f0846b0a521ddc8b587b900b2050408a876f1eaa00dc31c8f5309a6141c27684f90a0a39f47a88f4f1eae017c3918033259111ae350838d01fe1aac495892d226a21e40818d9b08d631dc5dd8c732e322da26cdcc1d17422d3cb8c8c18820709540818d78822b366c08a8c1a9b37045c08c8bfe9b3311348ab4ad1875e56bc90848ff8d361db43b989af0dd647d2251c2bb060e44b215cc8ff25b1040e34d847326ba4b3c92a8dfd2c2a55fc2fd80c50386198c3fa87f115a102a607882b90206128c054965695c31a8457040598d3654d402c935c9b274ab49084b5d8b361eecad3867d0d361db43b985d50bb21bac9ff861110262d726bcc5892059359e3508dda8edf201c3b747bd8f7a2f4a567c59b0c2201f495c4a5baaa202cca034921a2ca40e202cc47304aa1134967944f124201624d9c48f259d2606396861692430e6c93b488da2d61ee43d98d3e90cb1a04362476f8ede1baa1c6c0ff14b60e3425e8b1315b62c8c2208865164a449c495892d226a465c43c88f52d52098c0bd80cb2b322c8428c84550cfa550424985310ec22234575916f0e79223633e84551b25219634586e12b791c5e34585190ae50e3652d80ff1af20e3438b888d10ca19ac893892b125a44d443c8a312d5255240bd959918322e0cac08f3319592196345861f1742045c432861f0b3618fc3348bd90d3615b495c8611039a12d44c0488d98362f6c346866b2a3a28c4b548ccd02f6566238bca5b071a166c6bc82550d3a1c5c446866b224e24b443c8a312d5255240bd9599170626cc25a867d0cc6145c94e91ac911b095407f8a5b071a1c5c2cd869d0cfa198c28b84550d16187c4908d93254620ec2b68931146a2f6238bcd7901fe2f6c4f48f9517090e366bc8a5b01fe0e3438b888d0c4e1aac495892d226a21e44588d471bbe105420e8acf13d256f45c34acf97ba2cfc3d683fb2bc92236345888d0cd6449c495892d226a465c43c95bd1a8e045cac0883d1ace32c2446c68b17ba2e84333811710cb449c519883d125611740e6869b232e2b3c5e6471799aa306c5ed95bd0d1a1b8643c86e0871b35e452d80ff0d3a366434587170cd61104893892b125a465c43c88b12b7a55244328263170e032c31381f522d61ddc3d2935d02262b3c658836b07ee56fc1c6471781fe35e46cc868b14b62f7433394b7125624b449791970ba220e4269935d022622343d689dd07ee54dc3f287e90f821c5c6ea877b0aee51043a186450a3e23342db85b311be066c9144d9999aa33c45ed4d7994b603fc6498bc70d1619ac354892b226a465c6bc861f08aa19f46cc8c07022e560413d8c871acf) (q (ReplayFast.packedGroup 6 0x2f5a7c7c92d10f219a45ae4d0d97ea19a402c8f8b1a1a23fc7c78fa59cfa28d27c7c92d10f23942686c6690d1a23fc7c786a691ff1154238830724fe23fc32a80012d4e1d8407a912d100a260c15d87b309fd23fe238830711fe4e3c89680f5057634327c7c68d125644d49048bcd13d2321a7c5c0591ebf11a41838dd70f0e11544268133108a02448f5837705793d763b3953a9bdf1a346f74c37925624b489a88792412357c69a8c3694d721e45354bf5a9660162535cd5f1a6a2fd251dc4670d360a240ff93dd04aa112c4108d57147620649e587cf14d5234e334890711a652ea7abc4d920753d4634287cc9e9b1a8469ec5891a793cfe6998ba2977b318c6af8bbc9e73190c4344f2f9e5e3cc279ad28104d53cbe06c96729e2b24ac3bd8f149e331a2c78bca350f0624ac78ad1971add391e8cb9135049e14642b884b50c22185c2c781cd115a108413e4c0b8162056a5d2cc0b174a55245a94dd38f1e40ea1cbc3970a4d0d0681983411fd136f6b538335055e36f26c4c10d1e450af61d38a7f066e0cd418586ad057a0a5a1a1c74506861e4a636c37914fd2ae61fd8ab88ebb0f9472343978eba10ea1adc68b1469016602c869b1042119c40c87cf0f9a1954900873115de112c1ad92e70da61d6c6c487bf08760e5c6ab4a6d810631b24e3c0511ba51dbe356876e90a3113453640e3805a038a301c60310a1155622089c68097012c2aa4ed5889a525a4c7c1ef131d0f7e1ef91b29cd7369c55249ff88d227fa37dc6fb1e9906761fc9618807700ec0ce45e788ae179a71dd1e11009352e41a88ea927734d462446f388a20f9440045958cd619a45de43c986120c2c2934207970648246564059840e369c02c8e6a840f01641038c7317fe1a345b486690d5224ac89a920918d21a6c9df877b1262253449685d111ea465c51f85e118ea14642bb8571024604741e48c330ece0a8ca9d947b0f262eec06580df062e1bcc26a874104da0dbc25f817b11ca464c415893b265616543d38d74879331d45ff868d0cd21aa449591970d362da489a920918d24efc3bd85190ae212d423687d7125e21c449685d110f21a8422a83c901f209b40bd8ed518c20fec11181cd2a86185c30d861f0b1e2a3c63b43c998d22da45dd8d5f1a963182103c0590792081c73e86690d5224ac89a8e29240e0d846244e2986c22fe21e4c0590792333460c8c01aa32481a1e4c69b0d4201641e493bf0ef611b43eb84551cfa38ec33486a9125624b44979135232e17444388e290d0a03e4139817b1daa3c5422f920704fa09fc64981cd07f608a4041811308aa03e434282731daa03e423687d70d364efc36b815f1a161ccca9f85850c2e186c027861f18013c5673e86a11836301c28c83fb0ae2088c25a81cd0c2e186c78a95429dab094c23687d70d364efc1b893650372069c4e586ad0e6a082461d4e299cfa1aa44968879125644d47148e51240e2f6c4f48c929ca32e846af8c069c5311546a5c401055a47a41698e288793016473e8e3b0792333460c8cad03aa481c093878315a6221c31f948a8793016473e8e3b0cd21aa44959135232e3b549048c1b0f0635bc08980591cfa19a4354892b226a38ec76a8e5101f21154342827302f639f433486a9125644d49048c1b232e14643c18571096a35bc4978871125a174445d83f9044608a40e6808307f203e422d869b0d420cfc0af85851a96301c1b583c90f82185c30d8f158c3e163c5478c1c9a9703e422a868504e6094c34d81b9034e470cb7191630eda1dcc21886ad0dd6352c6df4e519cfa19a4354892b226a38ec76a9209125a21e45d08d5f1ca2301a76acc11240e32ba73ec68b0d1a306a728c6690d421aa4495892d226a465c43c88f52412306c5d087831ade0cfc72885850162056c065953b09021d84ad38c1c9ca30584819937f1fd138ee5c18b85169e34be33483a89a0f038457d4b5d9a6a357c61c439bad422f3219cd2d90f9e1f4c088847304aa11544d98eb314fe1ffc1ad867d0eb64f1c958839b067126ce07a80e9136501664768d0718e60164103c361188d016673e8d0717b231cc3558931129a27a46488ccd0f06178402c82071a5e333cad3876116ba1e4c30f8745198534be6398cad08b61aac49688790cd61a2c0c68f392a261064697420788e61a7412a8207277e1f5c1b889cb0e6a30ea697c1470d5624bc41c88711256465c4528c730f061a2c8df8cad1d460fe40e68229268600b4089857906920f144fd8dcc9a0f39445dd8c750d1619a473e86a5125a21e469a8c331a5e3184228869d04aa11cc76a8c750d1619a473e86a51a5e3184228892f1072341c71d92d902221f043e987e525ce57ba71dcc750d1619a473e86a5125a21e469a8c331a5e318402c8931129a1a7478a8c772b4e2d743b0876d0ee6187c3758c711baa1d1471d4f15a37e31d434586690d4a24b443c8d35186624bc438892b1a5e3184126851904aa063424095131d46032c20d81cd115a4d0c2c7812d1c1e5b8a789c4510f721ffa75ac2b5076539463508eb51b4e16247284eb59cfa1a7475a8bdb0d5627a41b0892d126224bc6498c4910f2253441c8f131e2a1dec6ea93bf0f8232bc1fc87e69e2b1e4c3b095a72dc6335406584809e271cfc3a28cc50162278276ac2070fae363c1b88c3b0616352a75ac6690d16) (ReplayFast.packedGroup 6 0x2bfc5654207925644d41034af998322be457fc66b17b12be6565892d10f21f5c5ec8d5f13fe324256fc66b15a92b2e34686a6952f2f944f48c9a937b2e8c6af8c08932755d4355460f9e7e3022232c67d2a9e00221cec3f5152d01064c9839d0d4216246d3860f008219a44de868b146a24b447a8acb08ca2b1c3b38dca95971a2c51a892d10f234d40868abb01b23c8a4dec993073a1a842c48da70c1e01045658b8501b211946c44993873a1a842c48da70c1e01044c9842316b5264e55f810d2e3a2ce2307c39d00820164a9a89930846183c56f89bd268604dc09c836516461d9c355892d116223d4a9d80cb04da2ccc1e18b13097e2c924dec1cd06ca2c8c3b386ab07f224b449788f510e254ec4de822295bf19a46578b1b0ece1aac06c936d1259183e21186a10b12369c34e8afb188231241fc86ab0d1624ac496892f232e23d443888390c1e4d0c08994410ef647d43e096b08c1f108c624868504aa0734a3a822704463114041817b04da032c3078e6d241e124c28649938d4201041ce85891b4e04344c981131e462b9406c80e115be2be456d4ae58cd22bfc5d78bb315ca449a57fc0d715fe2bec57cc6ab15cb3c544bf4993a6ba010245bc147044e088c041802f02be16142699242897f0fe421f836b0326575a1cec0410d3a264c02c43598e1606e63aa877882ab24b41ad4041808205545a7815500822be45a58f51166e35dc5a94155808205546d3805908e21a3433486a9125a23d40dc8ae52a8e539c8bf825308ae1a1408580cb2d2a0c34060843b2dea166c897839d228a1d84a9d8b8483733d340aac041167601640aa8b45116e009c5a286690d1a1aa4498894d125a23d449591970bc2269c5bb8b5b08ba2b4c0f181dd0ece28cc08984bf08ae11c434d91f506b20d5ca9e87cf0fa610d418782cd03720a5a013c68508ae094c238869b0fae375c9b28785061a0d345988c3b0412009c59948b780b22cec334868d0d5224c44a6892d11ea24ac45d91970d3617844d38b7116b61d9c5af8b7706d633fc22e8ad303c607745198113116e12fe3bd8793170a1d143a085190ae20474a9d84bf01be352a45bd1f5116e0d5a5afcb3b00b22d1434282530d361f5c6eb877b0f0a2cc45a286690d1a1aa4498894d125a23d44958b8516b6391c3b387932a761cfc3a280cb05962e04136861f0162071c02782f6968b1a3459f82a316b505560208b3b00b211c434d86a1060e3edc47f84551ebe104c67f8da1289234ec6ce85852c1a05543c28787100e2d1459f8b7716e2276c5c34b458cfa0b1430f8e5b2571055622a88ff08e21a6c8fa94950f9e1f4ca5f962d0266055453f8dbc96770164238869b0d1a19a457c86a9125e2084b568f5115de355c41c881907e61f042058b5f05462d14a238b3a96bf2ce45ac8b5713b62d7a57cc05910423eda572c92d10f22d6c69a8b3e95b3102caac404180822b645728af91b4e2eb61b28bf895f32b9456c80411b4e3d44410810d1e5d2b9656c804115d6369c355892d10f23d445724ad98082369c334868d15b21aa44959135232e48245d683651882375c3bd8af918912eb656c83650082369c56c868d0cd21aa4495913524125ab47a88821021a5bfc5d64af9822e35ba56cc68d0cd21aa44959135241224c44a680411b4e1a8456c8b1b24161f5c6eb80370ef6162457d87670f2640c43ed87ef20692b6634686690d5224ac89a920915f20a8c7a896ad15b12be66d396ad15f10fa616594f907d20734b808f489d6b11a492c4d0d8106057a4b9c30712e524f6a56826c80832fd468680411f4a24f44964d8b9cfa1a8a49ec8f5289245fc5fc8c1b01963d72475c827108106ee0dd81a90d0704bc276c13300510106334868d00821a9a105c7610f2224f48a241b98bfe0f9475a404180b201045fa868d125644d490488eb18823434498894d0ece1a14530892f10e224b447a8253028e19a43508caf2a7651ec06580d301be11c4136817b1d8a06f40dc81a709da02c46c5868304163f8609982cd06ad1a0e7f0812f02661a0a7f0c3572a7a0b343414d8b88e21dec3c287870f261b1439f8779056a362c17b834d25f93b162098cff044608a40e981cf0106209c420808d09a6135c2c28db9212923aea248d0c909711a416592d519d101066868bf500810f4606f807480831a3451a8059125624b42e884570d0a11a434682530cd23f841e8804106e24b8421d830d0a4e1a6c3eb8dd70ef60d3472392c318751bce34294b11cca1bca020c05904a61a1422b892d0ba224c44a686a112563f84a2483d10a3224bc41c887111ea465c1db868d0cd2178434d87d71bae1dec3c28e471ade15c459886390246134c7f987672a761e4c065831d0e3209b425f817b038e23ac020804f10964c9c11487df1d893fce6258c3907f6064c3d68a8f04461f942c9894e87a30f4466a87d70b1e2a3c4ff8c929fc301647efc4570d0a094c2cd83d09a330b2c68c43d1a416375cb7a87850eb2149c06383d12b193ede238869b29de1e1439d88190f9e1e1c22a8a7f02a534365fa8d0d1f6e3f7c3468a350d1a24ac496913510f248241cd4fb79a1a2fd47db8fdf8d5624b443c966e9f6f01646868bf50d1a1f5c6eb877b146a27fc605c68d125624b4498919711ea25347c78baf17b61d9c3c994412a761d1408980cb1816)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x34a246ccc6900b23042467c5ff04e21b3445bc0f908a64b3cb0f904f1e691b363348af88bff19a44288ba90d9a1a2418384710d4e24b443c85ff15aa394412a813526860d4c03d88d92c1921460f48adb1fb62c4a366cba90cd21a24353892d10f217fc0ed892f107221c43e191bf082633fc11380830f964a7c3f345ff990e55245e644478cd228d4495892d226a21e43669209116d080e5cf8d5f18090196032820312b6382c168c95b108a04cc426420380ca19a40208203088e17fc1688b0700b2214457545ff8cd209c463c85ff020a307a223c20300ca01042238371089a11b446789b88a730dc42368538937319a434486a7125a174443c892b089a11b4020894f12fa255c3dd95a70ee61db42d59371052e1004a4691e927520b6c9424957983a016463b494f977601645d0444786e211342368c79088e233e12a8743a56214e62008aed07ca1f5416991e8888f1aac495913513e1080e9cd80658cd20194223825308a602441bb85390e861a24353892b125a24bc89a85d110e2512458988cf0d3e0fec61b8b251a46255c0e68202919f2bac6b081131f191d0e020944904e1111e032866900821d0c5d486890d4e24b443c84470cd21a24353892d10f224ac89a884d022604d46b08e5082ab21e40aa8cd68e87541c032c669008201943a188cf0a7223b4414c3fb1051233e29c83fb192d1d0e0328743154619a43e183fb18c22c4c33486890d4e24b443c83fb125617445e3897d192a24c44a6919707e6253c46780f501d215ac967494f8cfa3acc3b087730fde16ac6ea937112e2324c28c87830ae212dc64780b1253e1e4a467c67d08aa11b44028b33066e1edc18584f68f871a24353892d10f2394441480592a922eea3a1c04117d90196334804100ca14e43a186890d4e24ac497919710e21f0c583805915d61a2459187832882044c9a181cd03fa080e1018223142626e2414cc0700b231823e1c0f911da19a434486a7125e20e4438892d11ea24ac8cb826d02f6579c111822917fe282c0ec81d118361a2428c8783288215c408f85e9096e1f943d291450ec254ec01688eb264d1d0e63c85e311da307a2f1c669020b590c0938cd680cb19a40208a6b17da1a24353892d10f20194082844795b6357c58941058d3e1a844108aef038a04143198fa280cb29ac33486890d4e24ac8cb892d125e21c422388390ba221e41db8c0d178e294c630824d12fa325446787a50fca1fa43e087c30f8e1d143a18dd50ef6324c28c94410ae201942f1894f26e6089c1118829005e3792467c67d08aa19a434486a7125e20e44959197119e20143f287730b5637549b8877b12e2324c28c94410ae20cfc2f18deb26e525f612685912a2612040c6897c919f115433486a71262253449688f51256465c12a846d062616a433e88050ec21dcc2d58dd526e21dec4b88c930f265104a3d87450fb60cfc08988cf20ea41849a183d30651303633486890d4e24bc41c88711262253449685d110f224ac8cb83b72a9227745dd8c3717ba30343d287e50fd21f043e187451baa1dec5ed8519288215c408f8065129e089c111802f02fe328e475808c986f1eb4ae94c0d88aa0954236867d100a1d843b9876d0b5637543bd87930e7e1d145eb80b126e20a5c4b8953f17b60bec194944107a6497a5f6c44717532f7c4f48c9694d719a453584470d121a9c4978871125a21e472880592bce31840c58bba94d729ac4618a3494d724ac496913510f229ac6069549175129ae346866914d6481c5f68d5f1945308e6a889c18c663eb2139c67f04e627042ee45ff81f2114ca1e826b0aea069c3568d8e85a303e420082ad22c6084c18485ff012e0b44a47493d886a10ac1d7452d819614b449e4bf5a42613425e0cafb1a6a2b6a5d9c95b18212d7e0eb822696a71f044ff4b4587f62ceeab495e692fb16d420d897c96670cdc19a843506120abc2b583ea95ff076c3e585ee95f3307c56a8cb295970b5c04b82f2952f0ab46a6971b076129deac289b494d7319c6998bc0916f2ea46af8c0c8ebf551c94094e68e6b24b461b8a6a80b3117c7e4404180822fd402c8b828d931a2c61146658b365bd2155c74521390166332805900822fd4103cd091641016602c86c917ea010460c868d0556081c35542ab97ea010434682ab00b20edc66686ab125624b449791970ba221c441c8dd7004e1dec64883fb1fbe333c0c98a8f0f5a16e411182290c8a164c3f487e509b6253c2b8466597ea010402c85e11cd619943648c188ccb0aac2f08e6b01f2114c5fa80410d1a1cd465681d508ba2b541fc86652b3a38b239ac5e11f1639aa155cbf50556369c0208b21188e2f64a908ccc86b3241489343159abe3242155c05900822fd45658135062a11bc9ef81cd1c861a7412a8c4717b232b4221866b07f25afc667859b0cfa198c155867d188e110c6af8261192205ec3dd95a706b2177218ac05900822fd4565846f026a4f7c10281ff039a390c34e82550d421784183845523460e9c18a835322de22e43bd873522c61d843fa875f19fe198c28b86ab125624c44979197129a21c454b87930d1615c42bb874100ca22da18ac46f026a4f7c10281ff1c86051c189830723460e9c8b1841319fe3cdc7b280b925b21f3c18a86ef056229dc8314acb80b201045fa8af918322fd4020868d040e) (q (ReplayFast.packedGroup 6 0x23d443c892b122a2ebc4be8c4b0f7619f4ad3876106760e6c0ed8f1d0f9605ec2f786450b1e38da1eac4930bb90ceead387bb08a20dc46c787570ef21c3420083ac82ab31344768bdf02aa34d2069c669009600bc069833b0d121a9c4978871125a23d44958915226a01941ea84490ece12fc60881db1e3a1f2c0bd85ef04da1914a7144bf8cd2010434486a7125644d42248767041e24b447a86a103ae36344e08dd1019654ec657444997f2111e6c68c4087ab19a4017804b01a60cec34486a712562454032837107320f5460e8591080238a45ff89ff269a343a1eac6690d121a9c495839907aa094c228936506e211b4342824f1f92075c210844725c20c3437986690d121a9c49589150a4e112428c93730b1e198c40489fe889333545a98d6c888f19a47e484210d121a9c49591351ac201640eb824f125a174448a89570b2235b45508767115a1f1c28c851d0a5a295c97b43d58d1219a45fc824f1f9210846258591115a1464624439986e210048ec433b8082012c01780d304a611440328669183e1a3436686a708da0dc449591350802178c63c92e10c9a1bca069c04b005e019433480410d42034c34486a7125624b489a88790ba259bc7e480591ac2363420a811307362fd419d8d3517761004ac6433b975e25f41308c4b02f609ce3dd81cf880224ca069cbdf183e313434682a280974c24017c02f11da0194017833b01a619a434486a7125e21c40258aeb168a2c4a025c6690d121a9c49688f5125e21c40e784710d0a115c2e8804b17f2301c60d876707f630dca9d8c1d019609b40bd81bb1e3a088c60881cd059633a41ab843512ba0fc2025c6690d121a9c49688f5125e21c40e7804b19fe2cea025c6690d121a9c49591351ac2044c7e4842103ae093c49788711262253449688f50096324c5298c390a32048c08e876726e614c429b85910b3200e4065883504da0b2c470817b06ae08843bd96d10f25012e33486890d4e24ac89a8d61022624bc4388931129a09cc3b381d707f60b2caf3822706ae05ec041877b04da1e4c025923884e719a47e484210d121a9c49591351ac2075c1278457125e20e4438892d0ba223d45148c490a32048c08e83fb186e4dccaf382271896163c2cc817b031e09cc13688350f4a032c47087e92da2483a0e7c6691052073c7148bfe839f19a402c95e718ea30cc0bd87672af609b2069c065005e0cec0208c1f0d9a0104032802f067631343b38c970d1a28d4496892f10e223d41db866919ae0d84a3d953b18f200e406580d3059609b40bd804115161a841fd82230452073c0e9882b1086226404682c309a618dc2c290808677108c224846704a6010435082b704e21a1441094b10fa21c2415f85891cca1de487f8fd50dc61d5c3a9843b2dde58b43ec8fc523da0f540eb8fa121460e0c57442b78892119c12988212962539c8bf94351aae21ac97393792dde10ec1ea94be805f0104017945510a100be0328669008200bc19d8ba90d121a9c496887916ba2f1c33486890d4e2ebc495891517b60d845dd8135268607343b3892d11ea51ec249953b01be034c065892f10e2174445d83fb186e088c1138bdd02f605fc041867d056e2f343e583cd052217ca15bc13526861a7c12a8ce905960c3418788570a4e15ac33180550b3a0adc27f433b808209ae34f8473289e4b3c9ae8255089625fc6ab93cb2e4900be0328669008200bc13586890f861a9c495892d226a21e47288d6115aa044c1cd82cb06ae1dec605426b97be307c3468f8f146900be0328041005d080e35084d0805f0cec33486890d4e0e64410892f107224b445888791aae0fcc1ce820f04d600bc5cd8203173a12fc0ce8ba70f4a19f43e8402f8d121a9c4978871125644d435081d715aa3584af382271f9627645e28123023a00bc31b817f09a6328a1cec44b29350e66410844b0cd21a2435395db0e690cee410844b1186576c223426b974a2b545e8418194ca2c8a032c669008201941ce844d261217fc0c081e916361a24353892b125a24bc48a88f510e220e40ed819d0f963c743d291590bde05ec59286450b1e09ca0c0c44d008203e40c092cf26ba413c19d826a8303010436686690d121a9c495891501f23744129818108e225cc8a9839904d9060646c895703b606022ffc065073a4c2433480410bfe2c6c56a8aeb04aa11cc34f92cf289e1b966fa89b51bf917fe2ff847304aa01043728307026a29dc9a146e5808217fc34f8473089a19a48df88b70d121a9c495892f232e21c4156894f259e1b941f982270446020c0bd89e11a1626e470b83e5119e50a24dcc4730d3e342c6ea91d32b36380414d83b2929f07340ed934318d2044c5328cae916f46fc34f8473089a32cc5ef8c790d560fe4495892f232e21c415688b726860734751822702f606340418cdb13c21eecad38d0b119f378c1d948b78226388466b46e5a8120bca2ffc44d008217fc183847124fe0ab48b1951701ea1d843b98983000226ba2ffc44d0cd21b34344894f11b21a9c56a892b125a24bc5ff88bb10f21744438845b12fa255c3dd8f1d1e3e0ab49f6439d80ca19a402094570bfe114c46786890d4e24bc43888b716362c4c0ed8ad5073a2bac59284730d3e1b9245bc6690d121a9c497887101f222dc4dc81db15aa301c1fa915104d926e6608826d03ae) (ReplayFast.packedGroup 6 0xe1c40f889b29d2160c40f84550cee2004401947f04d21db4384921307ca18d4847841f0e52279c815904d09aa2e021e7c3cf0e721ac223dcb6906c62b1a23cc47901b2035c59c44799576038455f43999046398434b853b04a619e47dd85c32dee4c5c8ad9504862b094c229809084e7083c2f1419183ae01620c4c3f500b31b346af401d82aa0164139801d005e01043508cd1195a076c0c4869f07f206420c4c20f18450166139802f17b2055400e804100b209cc0178189259e1a7c239944f04224d740f4868904aa2c84a8f8c47136a58520c4c399062a051c139815506fe00bc0c48bd887ff18f441f418983b61a2467b892b125e245443888390f960fe40ce91591e3a17cc3f385ef044e062402f86f109b2165c04687af12a6211a1ccc273003a00bc656431584e600bc0208cd080b309cc00e802f0082334402c8cad062a10145d143158cd62b5460c427382aa007401780410d4220849098273084611e4319820f154a01647e542738082208423d81551042484cb3d801d005e0104350820f04e60c5402c86331f950c5656a8c2484e759ec65d8bcf1972304cb55818d1f9224b420a95b882ab01043078155154a0074017827307fe33fc34f8cad0323076c342868904a61f2c355892b125e245443888390bde088c0ce858f02f61e94331819104d909ce55284231042083c1cc4155805e010418a81550d3e09ca307c60f11da1b92307c155056e0ffe017801d0082334402c83ff19123024202c6f30c7a2b521ffcc1913ae32b20aac01d008200bc0aa439980b23ee20aac1550d12183c1ff83992d7a34cc5e743ff99122b7c5e443998316275c5e741558e462fa202cc1db03ae304a00ec05911da055400e8059005e01041cc8c1919a25a040eb868d049e1a9c7e4883d1256108448a8ccf0b222a849b98569199905569cd801d805e007460c86ab008200bc02c801d19a2324449788711689007602c802f0d420adc410858907fe0554355892b226a208487f81d719da3f1422f801c87ff30241fd8405214500760aa8d610226075c34287d110425364384802f0d92115c02086a123da09b41ff801d2d2a56a410643ff98fa24945854059805e010402c872707fe2f6439a874319ed1d5e20083288e8724b443c866b07fe11446c783710936311c221972904c2333c0bd95a70f761d5c9b787788e6b33441ffc4511b1e20844bf83ff25b21d6c3ea84f707ca3c4c3868e628e4f0164372c69f005e0104139831597b219ac18a96ab125a21e43724315993e34cc3458ce084e700bc02086a110422bbc31981c51f4609cc5e4819317cd09ce0c5818d19390166017805927362f64017804119a233dc49688790cd630647e4841504c2544c0bd8273199d01660178059073a2f6202cc02f008219ac02c8cd12d5624b443c831480b319ac236802f0082208422587232d5624ac496913510f226f46af8fc900b2358420a8bbd0226544c64e8c9b15de19f4af0865b0fa2536458a87b10f6e21347be8e6513491c8e612868d1a66327a194d5a70f761d5c1d6832923751bce22e87cb19e91b8e37188768dcb0c545ec46e3922a456223dc47b04d50076129801d012249e44d78f2888f3119c23c82b68d9b062c71846c7988a34d45eb464992762f6a2ffccaf096e32aa2f1ccff08263e9a2ccc1db03ae304229bcc071742280c60e4531841e3eb2296ce731a3d13462009488897f3ce4151449b88e60954032c45500c911262c48d3a87c711cc0b9934287ab0cccae1880483a319f43b087ef07aa51ea069c5891b5501961b88742805f00bc4768064805f00bc0a380d300ca1a84086935d0226162479180d915c9034e334802f028e39ac34486a5125624b406986a100ca465c43c858911da1a7c2398255028e010435092cf289e40b46d68da90c6619f40e886e51a7507460a3935d02264b3c34f847304aa01040e8872312b607660858dfc83a3051c73586890d3e11cc12a86690a3251049b9877b0b1e375433183e307925832085c309054e37d2069c065016f208434f8aef0082080a032c02f028e19a40aa86890d4a24b44978879116223d42e8887101a60194224966f17f2282c12994e722fe551c22b80d902f6042c05b80bf1e3a304423693650876301c1b483fb186e10fc1c5838f04464f4c14f87a503b2074441a914511c21d84363853488930194017814701a619a40aa86890d4a24ac89a95e106770d9462440658d4200bc0a380d30cd2055434486a5125a21e449588bb00820cec2248471060e11540a38589207236ac81680910c660da424d917f00ca56aa24dcba11ca228dc5d984151e3d112601780d3067619a40a381550d121a94495919715c62ffa1e6c8e126550cee334802f028e055406986a10d121a94495913503ae35846c695e102260cec22a8589195e36ac7d58f4901210cee08a8d6082ab010455240d38d42051c69e40658cfe2034513404b882a28da017c065008200bc02580d302aa23b433486890d4e24b443c833b1a6a11245e681db0ece19a434486a7125a24bc41c887111ea24ac48a88bb07f2067478e87cb06c20f343f382270bde17cc02e87271ab21bc43a286450c8e192424d8530889334d4228847304aa0dc46c7840108920d845dd830d25c227fc2b587d51e351126687836117750cee33486890d4e24bc438892d0ba2))) (q (ReplayFast.packedGroup 6 0x1dc448086df25b213fc3f7937086231dac18845bba61a16ea4f0c55f0ac212a4292802883f3562c0fc49d993b21dac3b88d3f0dd61ecc40949d98d025a5c6c888650f721e1c38d49b98f6e2f4a43ec1fb10f9002e0c2800a935f1ecc4b984ff23d23f6416c83e4901b11c42288d212b06167673786810f0a1e1c4ae84ff0c320b142ce926d101a04ac2ee84370a8526b605682cb2bfa0bec179870709fe3f6427b891c92fb1a444be4983885633a24bec69319cd25ce340895d1fb213da425c2cb109625741ab495786c22f0a4a8c0cb127524466468d8d1951243e4ff89018ed61dc427b48f7982a3c7461748bd8afe4bbc30d434d88760d341f848a78ee2219242bc85712f9228e676888c9137257440c488d9982487c67342bf88ae1a14a5a82be8987130c3c4476f99fa47f4afb43d5815e49ba1bdc42f057710d41ba9048850304b405681b3047d02060408cd281f303e44d0895103e21dba0d1c40f1136068c76a42158226510466c408184d20854040426588aa0c1c199916f08e249fc15d89830f0e1e144d786550d89085610a8265196a51245f0845505020c1c238951722de14ec15680cb193258041b584d119ba19f440287b109fe2244a7082e31b350a0610a8cd90a32099465a944917c2115463d878305020fcc2078c9908820dac453837b19be3e543e98c210d26049c2bb89011162211c66e867d100a37041ea428199b231ec3c1845b015a14644b988a31842337c34981270aee240448488f511120a040e682470c42189c66e8ccb0b0a4b943a1479f8226049c9ae8c20842b1d8466c851904ca32d4a248be10ce21154000821507e6103c64c836b0f3e229c63d8307143a11c40488d37184229fc3d088bd111a337a45ec36b204a51c445e8113116b23d452f893a914f0dac22d878306f6337c34d8f9518421a4c0938577120224244588889108e56ec140437b8f960dea3cfc7730eda11543e086eb19be0dec3cf8c7a86f71a3c22d8783297a30849ae92cf022607342bb918d079508563b080010ee61db466c851904ca32d4a248be10ce2115445388b5060e287423880911a6e0da453f89ad06f61e84b008215111b1a6c7db91f50fea255c9e6888c842b308465a8cdf0f96079ca388fbf02264d5c10a48b5815a336428c8c7b12e6228c22d87831842337c34981270aee240448488f5111252ac14080cb039a058c12386270b09229e3b080010ee61db422a86eb19be228c3cfc0911a6e1e7c53f48a38d1e31ec4b987831842049c2bb91bd2bed211e22095d889a31104a0987ad23050996a248be10ce21154236925312a6308463d845f19b21e0c34981272882240448488791112229c14081cd108e31ec6108cd9024e117c0568409047e05ec45180cb04ca1064220834919320b0426848a3866e056c21a83091bb20f9a423c46d0b5610241f683eb05a631b2243d41328c22a62193c37108aa1f5427b83e5090d02064ec8a1d1842020465a845d189e1d9c1938be1108e19c42218cd90d2652ac47988fd226a22ec48a887f04ca05ec05688a3081e092411f81cd0502044ca6385850c5a26e2451ccb508ba3264b00836b204a504c66f8cdd0cfa18842cd82410bb207343db87b105020f1c27f93ba864f32d43b3917f29ce52bca8080cb02f6337464c96010cda1eb421f836b071e38e445a4081989e1d9c66c808117c2211c3388443295623f44518471015a0b2caa9840905e60a743838327000a0bfc1aa4081943a3084349851922fe539ca579501019624440bd88d519ba326404a813305ae020433684b5295623cc47b9197121e15c4537877b1bae337a4eccc4f137b0d8463d49b999ba189c67e8cde934b3dac09a81eb03e20e9c49d4973a6ba4b3c92991bf026204b40f5897292ff1a7c239912492fb2f0c1b08bb692e741b4014495788aa255a1eac45507a9255e8b796a71c1e04bc49d489b860e226a4a9c471060e11544268133108a11ec8f582bd05b21e1c448494f8faa2b3249dc0ad02b5244e26e805f11f320ac6b841b3834606cc01448d98d0a453ca5794b1294e3512467c1cd022618544039494916f19f422084552d52098c0bd80cb0bb21fbc8b7489b965e2cd2232c59b08c921f620495ce90d72fec3918c2a90a331646738851197d215e3c083610e46320a3c0cc5909ce30d23bec7810efa1b3a307d4950ef6183c708477f8dd6204a3b1c45500121db430c40899056210c044475188aa103c378451b83c623ac50043058a361dfc3b183050ea12146b048d34908f313c0708be0907f14e41b8830b26b520a62c889128f8f2a64a3094148f871a3ca7d47af8e8a1e4a3a1c66d0a3228b239cc72f1c491cd640d8819261a1cc490c87d90bf25532393c4510dcd09ae51d826a8d931a3c28c95dc890b1a74744442388560c34693441f883e1322134c6c904d22e3c2428b9308462d24391945716c51c8e338876701c2480c69a46f195565c6c556448584d22d54364844b171e2e4c273941f16d90ce6239811125b20954a6a89af06721212364cb8b04d30a6413486c90dcb2da4366c36116b51b265c18b5b0ece1b2459f86711a6a038443e88f929562e12364c45713c9183e25a85708b8700dc8b490408a77115429d4597a38a4aa4b23453b8ee6054a20fc867083d11ee1838469164d107e39992bd06ad09a622a89e508f6) (q (ReplayFast.packedGroup 6 0x30840ea8d9f04f1105e1e4866287cf32f42738cbe878f1dcc3db9144855f166cab0861a844b020410b80272bc61fac63d8c9919a63364610878328921a7c5f085bb031654d42ba92cf26ba1e7c66f81cd03fa1a3c4d09441120621c4112808308da115415782bd1a1654fa17fcce712fa321424e8ce484bb10c421a840907cd0206040802701fa1ddc560882117165b8c01384550eee03f48b78ac1104231ec1e38cb508b653ac5f0824d19b21e0c8b587a52c023264233844106d6308434981271a060cd417f829d2bf61094457864b04b90f1e013877701fa5b8c01384550eee03f48b78ac1104231ec9298c2108be3364093916b082e25f466f846d29d62f8464c8d03066a10d4185829d0e2213dc1e38cdd0a6a0b121e3c44115320f1c48583f3226a589229ac40905a64cf2040c02728ae0202233d35d259e07ac4d0802708971ddcaf642878ab619443278289050e10bc09889a10c1a05e221bc0072739105e6eb88751e6654cc9e38788882351240134407825e54f21bbc6211c0d06961bb81a528c908560ed821484e7393c139422f9a8208ba1ffc0af0c5a09221e6c57f2cbd0f1e0cc87ad28c62a62013c02728aa313a1c5c8072d2613fa15bc5f526b9009ea2a802684bb465c2bb4027804e28744de421583163c743e5868f03120ffc4364027842a313c013840d042a313ca598215187e009c6278bfb04ba1a046ab84071886275c3e68c5c84bb08545fd878118ad085610a825d004e1034610421584ba009c10a821722ea0204207917508a2243c23889d9196a337c4e28cdd0f7606dc1da8d21101a10d421b812f0266284212ec02704ba3084225836128ee300a12ec027042a52cc10b8081193253ac5f0825d196a275c4ed8cdf19ba07e6310859b13721a6c38d8d3f0f9e1ec40fc425d842e020420489ac842b009cb1789bc82d702c40ae402782d6009c6278bfb16c653044108467176e484c62d818d2736310c22e81d5138a317434d88190f820fe420b402782d64c2401341bd83aa0fe4b5f4027804e05ac5c58c21196a11740ea836118f606f4669868113b24ff466c897d1146337c44289c50f960d148c886f319ba05ec2f9858f0f7612dc2ee84a1199506f63b381bd07162f820decb8b196a075422e93fd042a337c0de8cdd0cda336428c8693241238b4441817b11ea538c13642158d0a075422e89c51b1a0d143798cdd110605ec322858f0c7a37443dd88f50bba032cad1402782d61144a4d816b004e0d8463d82098d0227fc2008901135e5a5a013c16b19a633641b0872318f62f84013868506e211444ff8401059626344ae966b293a0ad49e0820c82d705ac3408209189e2fec5b18c3f231620c43e88bb70d0e1e941ce8c43079a4822104c16b0d02082410a8c99181e2dd464687cd0fa232a448887a5110a20e40ce42158d0208548c587cd0fa21e9412e8b55175630540c5855510e623da12ec6810fa21e9441886870f9a462c15b83c704ba223466083cd910622c42aa43c79732275c5bf42b797aa2d245f987cb082108565c58c21196a0fd40ea821517c2062c20995ff0bc508565c58457259a05ec66c86932d790826104839d193108260b58209073a10fc5c58c2103160d8463d8cd907f61a4c12e8cdf056e073410a8e2c856f1f5c34d8b8b07f611b416583f106d210a493289d519b909761fd818b087e075c1a282158446107412e886e84130e7410a843f02d62e2c5f0825308ae03ec15f92cd19b20d843498c7b056e08241e3920a84130fec0bd81cd041238b4111841d10da21bc89a88b104f60e3c08987ad2b4a0f0c66e43c78fae375c236834d06f20ddc69f87711cde27e48f3855f25e215fc9778e10856f0fec22b92cd02f603ec3408cdf03ae088c43691351ac2044c42582cb0782057c1ab82f70afe1e1c712416b84d205ac6278c5717f630fc15b8bb7235219c46ab8d5f07e621dc89a920918865ab40c88c5c82d709a40b58535079a0f1c41084670f5e20d442883f5197921460c58443106a338c65e869306d64824441825d90f222c4515825c906b19c43918851197e1a6c22e81d529ee248a3d7c86b184d14d6650872319490f361ce83c799a60e2e3918cd882d709a410a838b02d60f34a6083c707ea32d21e6cbe117d62f54410846710ae2fbc34984110f825bbc40c87850c9e536467587d0878f0854134816b2982334c15f838b145a11c465a836b03aa11743b389d70826337c34d8cd90d2648242088887110a1f044a688bf103a0f1c3bd82c10f261cfc17a416b87160fec0b5438b99320adc5e5421598420adc5d5416b92ae05ac1ce8be082d70afca608cd30ece05ac66f8dd719b21dec34982150f5e1e4c665873f1a3108563428dd70ef6530466984571292252c8cb8871042a55a4ab0884a82d753046698a9303ae336451b841d2ad2088c43788f511621a440eb8767087e088c1c7838b10da1eb43d5831d053e44d448a94ab0a6a358431e8123023a05ac2f68835096e0f3251bc69103ae55a4716495792ae28b6a6087eb99a631ec2738cd88be317c43f5876b0ee21ec427f8712944f02bc0aec57f02b91ba622886e9100625c48f4490f8d02100c4d7890f2d2d26be22884710f7226ba4eac4711cde25cc4ea91f494072a64a41884693e3016c47c45f19b221fac2f887b70f0e1c4a4f3c69f0ed6) (ReplayFast.packedGroup 6 0x11cc8988289062200b21c9d213036e11341c94311889a0c440db8f9508ce0e4e2078aac86771134201949286233e540f48689089a0e4c1b18b1b164a1f2ca5b892b122a25946b64289805a0adc29641d986762c8a016c473021644c40168419259e07349ae811303b20f9c5c28b890f0623b459f866b0d46126c4958b770f964f6a0ecc02d14ce0072016c02d08e644c4366402d805a00749ae812d259e1a7c2398255051211440ec95a706224d92144c02d003a4d7409692cf0d3e11cc12a84510d0207641b885bb03fa559ca1541d98d021144a278255209e394c7118a10805b4fe41ef8041104a17840a3814908e6322c1a481d90d1600b43538905051107666248caf03b2335220cca6700810d261b08bae85133104b948cb0805b1a2c353892f10e224b42e888791256465c452845b06c2312c1fc8783031a544c24082290446106401681cd2686044c2bb8579069219146e684d70b6909ae32e848483b30fe4144410b82161a7c239825504d6369c0ec44858cf626242ee447586b25ca2085c69f08e609549678dfd021614b2233c47304aa044496c92190e620c2c4bb410b9b4e042a212c5691541104695b87e687eb241c47d91330d450a2622197292d7e21e40e6892d05121a1ca5b40138952129c00940f98ab2354c50d81a10ca603e2143c7cb0d4624ac49793db10725ac20a4c69d04aa0524ad3853f23bd0526228869f08e609543dd95a71cde477c1fa958b02921dac29281bf0c061bac14343f58d020fd2140d52d080607cc2ba828087eb1eecad3859b0a86466a1f3c68913310f7e20088ee82931a7c12a91df0a4a148c2cd87bd0dd6245c5678eb1037e0522143c9a3091e186c2d189a081e7453ca6480f301ce0a1a1cac62d1afd0e4e1b884031b1e07cc9f285af26850ce63c187cb2cb50b5612a82d4865717a4815430183ea1a7431092bb14b616f217fcd7313750b56239869f03b30764967428d855a11341d58aed02f61e9456e42798092010c0ad427386d6116c1808564842b40944b19618814b19ec546409983da57aa040c429105d014602884ae80cb003c6f8402b814a02640144027804e0194b8f802700ca03f43bb96e3004e01948b580fd0eee0cd43888d0306120c2c015869f08e611548b78081042e578c0d582c51a1657b42428b1926ba4b3c0fe8413237e0bec05881570c6e426a0d5d5330f7e1b5c3cb8dd48057009c03280fd0eee5b8c04082172bc6009c03284550eee1a0407e916b2bda340c19a843106160ac4015841303560b1413990030d36342c3c89000835703f48b795330f7e1b5c3cb81ab103900ae013806501fa1ddc19a82b11a060c241858431086a57b422a916b22de1a0427b8215058a0b4c99e83f105d600ac0ad42158f7e16ec0d5c65925ae158c2bf84b082f305e44d0828c80cb08540d58027067201920d5c0270102085c10a8065093611cc34f82ad08aa4d74967944f03565b8c58683330e2a0e9c1e483b30fe22aa20d5d35d025a1a7c156876d0ee61fbc3fa85271552394c4d0877f0dd6028c53f96c11ba901960329457004d019610a80650356020410b8027060e115423888ff27fa083c72782791b020e4c7018a8684f3083c53841ab804e08540d582a704f23082153d4d5055a115440187ff161a33cc32786550f664ac440d88190e620a5a13cc081004e085403281ab2892484ca6a876d07be09e43d983e5054e1cec847843112e24d9c1fa9162854f085c10783e6835730840138215055a020410b8455054e19f43dd95a703560ecc217843506ea0dcc8b18a7f19f20e9c16a809705ee342c3a386570c6e37ea0d5c027042a0a9cad3876100021eec040821700ca4ff4156817b037e06ac2088395084a03a419583a72c1a025c408880f101649b453f82d505ee1cb43a382ff2a86000c23a8c7a85ff085c9fe82fe884b08540bd80272b4e1d84000867d0102458c1e4866505fd1046ad387bb15562bb41d38375012e29fc16a948e854f020410b841100ca4ff40138215055a115421287ef2a221ecc3dc96e319e60ccc07a8439196a29240ea82a7074a119c1fa8d0b0e8e1a6c31c853088cf0b544a186ad0cae1a6cb3344258102085c2088065004e085415683df2d2e5b8c5868cf32852193c32a80f51b26070c00c894307ea342c65a81d51f621e344e58fb287eb009c10a82ad0102085c17b8159016218e481643df804e085415680650102085c22a876d0ee609e41fa820f1b261a6c3758813076629fc217837307be342ca1782f687eb020410b89c11f6a009c3b9876d042a020410b86eb102600dc53f87db1f5a3ebc3a3863887cf085c4e042a788aa2ab46c98fa684f3019404081d504f1019610a802708aa11b41538065068b195432d889b1af90a9e10a846d004e0a9c21c8064854f11b401382a700021d84a7e883e85ff0bfc1a2845f18f50b6e34291450d8a0e943ea82db267909e663783e7182908968279296842b009ca2b822519a610445f086710102085caf18c9904f232d41b5841117c2009c183808108aa11c466c8d5f2b6e085443b829d19be574419889b3184109e64a98026844b089463d8cd3082202040138cb517c219c410b841319322f840c5844106d6116c1fa845504c2276c43b887b19ba22ec459867d1e3e155466f87a5100a1db43b986eb04f217340e6805884f3)))) (q (q (ReplayFast.packedGroup 6 0x2e32144c66b0cce2e9a0d5c7a70b261f141b68794820b02dc144802d051a0a9c0d58bdf0cd604120d5c0b7054e00b4144828d065e02dc0d5840484bf106c1cd8a291d32077447c40dd81ba065c12f441b8d8e330a0d5c04108d6322c34686a7125a21e41d48ccd03561922202c04108d60efe645833b87522f6a197cc0106c2299c624431998022f6a153c02d183e00b405b8289051a0a9c2358ba1191638a4355892d10f206aa153c04114ce38a2146c2a7051a0cbc67d82d5803a2e22153c2a71512113ca808041259a0b5418bc92b0d550b56020845f0d1a44d4903827d170a07340ea8935195d0a9e1538c1e851b33ec14642a7aa020a361978040851339d40f440b78512515c05b428982aa318205bc15518c20a345dc8c310cd600b40aa8bfd016e0a9cb55892b226a363414442a782aa319c1538c650cfa1f32153c15518ce00b45fe868d296e24b443c8d35102e318a146c15529823182144c5d318bd0086057802082ab02dc2068154849306cc12441cf862e2342005c4432d4a033c130803500150556016815517fe02dca808c79177633dc495892d226a21e42e88d8d18d20dc4201896118ee164414681ce850321e4297852b04c6106c42f41cf816e31a44b08c7708da100c1b88bbb0cd611443468c33039e110cb52868104c2032c0bd90052ada1e943d985b309265c5400095670ac61fbc3b586e90e2508860f386f282ab00b40aa8bfe839f31cc5dd82a3186506ae20780ad0ea22a5ca478d85054e1ecc70e415598ea02dc235815518fe21d4634845d2ca628cc089868d18e639d4a808bbb054630cc63b86a7126223c449688f510f21a840e7862703560efc3a88e5f054e27bc88d41cf98e6161463887431d32032c68641abaa022eec313840f0ea242920aac87502aa31d4634845d0d1a1aac495913504fe047413e8931129a23c449688792a0211ac5dd8c8b035630cc3a88ac0835728fc0308879042e110cb52826101b6001c42081ab18e21d14b8a831b0f2615bc27041ab828e085c26980af0c4e15fc0458eec82ab21d463a86ab125644d46349581160d038e2c881d70cce1a3412786a52ca624ac4968421226a245442f84251ac102de05b815518ce02dc5b2802d17fa038c62f839d0355055605b8b6502aa205c0d5c0b718c103e607c95e082a3079c56940b7a61202da07cc881224d038e0eb8404816f00b405b80f914ce038c3dd95a70ec21dac00089c308a22ffc5b48c3317761a3433584430d4e2b544968c6910f20dc49b2826126d237840bd815b07660bac49940e381c61aac496887916d230cc63b97291775038e22892cd01f61aac49788711256245489a817b04a611445ff8b6918ee39f49048c6926ca388c0718c7903ae579c56e87dd22b1038e129845126ca199c4978871125a1744495913502f6096c34085292dea375c49a858f0c121d6c0e685fb0b6a35d43c4827b0446088424987e10e5242ec0718f3c82170ab4189852914c61ddc319903d1fae1be4152888f128a1da43a6874f10ca14e481f8733041e201c079c319203d02de29680b714c603e205bc6a11b4e2fd431986a1205a36bc2c4877722d640f43dc87b32a221e343c8903f2076203c3948a48805b02dc085802d01e6119c63040f3a7f203ca0a4c7a5268903ce239869f289e4d7409681b31f2a31e41408c690f961a2496781cd18ea03cc5dd866b0d4624ac48a8d6d0bde506c63b858f18e21eec33e862d0bb1042e01680b70216318451c802d016e042c15b8c608217103458392571776052463980d70cd2042c7358689158a24ac4968931122a21e442d825f02f60cec8df8c690f9605440899343039a35b41c98c7682a305440418d128217042c6194149955e4e145dd866b021630cc735916b14c65aac3d28c77125e2b7441c817b067646fc63487cb2c321f8c1f9873f0e8a0ab47268c7082170d9458340b7805a042c05b8b6505aa00b408580b7155e318205bc149016e03e20a4d3f90292299c61941498d3e2da41978bbb0cd609543508443029231e434496ab125624b4497891510f221c441c972904c231dc0bd87bb0512073c6344149865e2eec335814918ea11d463b410b805a042c5b281ab05ab00bc63141ab955e06aa144c67b15fe3c740ce858f02f61e941358662835700b45838c61035607a434488ed1776547c16a8c3283572c1c355892d10f2369c619952f11da2eea07ccb69005e31ca016c02d051206ac07c8467904225fa07cd2cf039a4d7408992531f2a0d8461c80f9192e321c6498bc70d121f2c3c1866b2cb506ae0d580b7155e06aa1f5c69f08e619ec1358e52835711cc144802d16e2119c242912b01fa2f1c3358c93224e24bc41c81ab192e11548b587771a061e94af68335086a0c2c184819d0562321c27b856b1a020faa0d5c0fd08aa45ac3bb8d032bda0cd418583090562123c0d586eb0b9912161b08c3888cf2dc40178c90851300b4144846706c628e45894467851200b423382b71625119e144802d056e10661b28c3885ff1e841be4289805a0a241b18ac316265c7c00e42898d3e00b41448ac3162620c400e4289805a0a2417f801d005a1a7c4188c39178e0c46a908c9285ff1a7c016836315862c4c0aa8a0905fd0a261af8b56805b00b4188828887bf014c9af8dd486230a049ae91bf259e04b4b15855a8513) (q (ReplayFast.packedGroup 6 0xdc49b0410ba6ba04e409b81b313b2043420783010c4e02a48fd967081534e2c05440d38cce3cac2c8932e80f72f04590406780ce0dfc19780d305a2019c1bf832f01a60514183814300820f9c8f2810b0a56051403d83b3075a1aa2085c0410a560b52069c37f065e019c350810b034e034c4ad41bf806e3eac2f4901c834f05140338e6b00f614ac085837f065e345c1d983ad2d55042e033837f065e248403386a100f60dfc7358da70215050e238927f089a03f40a196a70121050e226830701fa032424d83371172050c014414580ce0dfc197801d060e1ddc6cc8264820f2de459e8d3516b1027e0e688e680cf1144033804106fe0cbc083846906e2027c1298d512a8e539c75a92e10406069c186802905b61fbc3bc870d0802398a04fc52b00ce041c1b8837f065e11a4228809f2b4e1d8400087571d69027e033834b0d1200741d9837f065e11a4020807b04061a9c495892d226a21e404f84010c99041e295806700f600741a58b4f08ea109422e8b76813f2d4459b8d351695019e033809f0d42484c640409f80ce027c2bf903881d719aca11406786fe0cbc104806706fe0cbc04f847108a21eec73789d9071601ec107935306fe041c19740c9861a04bc29280eb019100ae2bf802b02c2058c099814482cb15fc906414382660aea083c4071fc2051401484a9037e028cb3840ab8d12230a033c37f065e082404f86a107b218cc0a3807b06fe0cbc1078fad08e2114405580672aae407c03481071ffe0b9416f82e71d563f5c81d80310dea136492582a8820f555c80f8463020e02c405182e9096240ec80884d52459041eaab901f059e0b342318daf1d56041c2bf8231079a04bc24e41078e963d5c91640678d420dfc197863300f6083c7d68147067a3fac03381071d56025c17880b101460bac265903b09623f5c80f8d5920221bd401f8dec820f041c09d8dcf0285041e1bf8899113e47544248a011f0e0e841d28fd720821bf401882a880cf0dfc19786a108a211c43198daf0a7210ec18692e100f6083c7d68feb00ce0cf47ff855507760b0c44e88c7020e025c01481e702ae05920f3c35707ca201c1484107a7d23aaa055c6d10da6229a04fc1e72426079cad3876b0ec2114473787bb06fe0cbc238807b0002027c48093650f6a0e2c186829705b230ec8b38356813f0f64295807b041e027c7d6951907c5027e1bf832f0d4211440f38e6f0f760e2c1ec807b041e4d4c23885a90c6e1284083809f05c60bb47f284f30529027e055809e85c7041c0f383d90d4218dc250837f065e14ac2288e6f0f76569c1c58a9f0ec200043b5807b05f60b8c35583ad925644d422742fb894219ec1679557052e143c3da853f10121982171c68903ce19ec03d837f065e0bdc1d085dd0b1e195c8fa86ab0f8224ac48a85990bdd041e1ec86a10c6e0dfc197852b08a2079c73787bb2b4e0e2c54f807b041e4d4c3b080010ed61a242388d51076a027c29882fb052e3f941ba8e03075a0c34171810706ae593c08984bd0d4e24ac89a844f1ac22baa04fc09f0a0e00a418685252b56483217dc2fb0a620b3414b8029061a380a1ecc37f13b20cba0f3c07b06fe0cbc350846313b2082431981e9041e3eb41f583d903ce076c5a743d987b2075c5bb43e387c607a21f5c59915790f8e2cc844e87b30d945fb43b38cd619a45a0434fab7224b21a5c04105a908162378255026e04e41a78a1083ff04d423793df040a07fc4d18145091d0ca61ab83530e52266a148c5a509fd09ae10d8da2819b110c335826080f701ec1bf832f0d424d7409a80cd1bb508463a38749052d067e237825502224b641a7878712ed01ee47680cd003a1a8424285e106fe0cbc23782550a5601ec09a81390b124b3c4da810d1e4611e45c1407b88a211bc12a9343033e3d6c970843b07ca09ac200829107b20ecc1089401287e01ec71982f72622569a148c3e5056a0b7c3bc83572d2e201c3c384ff0ca21d72135c45106522b420cfc43506e20f8a0b2c6a10c6640b2066c6a1090a17841bf832f041209ac9ae8139019a1eec96791e307d503361bf832f0d4212142f0935d04d608242288633259e0dfc19785e102720f7c09a846f04aa0cf40e687ed209e08444da91e3087613f480f8f8702ca0d3c1a5928d0d56375481f8feb1e4a24ac3e0871f00d60b1c01a89151ada22641488861033e03340678b0084d709ac96744fb89f61e343c7910e89f744543c8911084d70dfc19786a104121a7c22884850bc211bc12a904f1bea4d7409c84fb000628bc508826b0a6a0d3c3198d0b1ba640fa1f2c7b90f660f9427f958e8aab0accad682128a7310d41ba835589fe0d52135c67b0f7609ac8b0453588de095497083e5075d14c6167874705f505ce21a8172852b3aa4807901d1faa135c14a40138b36095433d96f50a46004a242c4850a570dfc231832e893b0d2c5084445888a2b6224dc307089a395a03ec07d07bd123e186930a890b12141bf8a1d065d12160f4837f065e276402044758c7a19a41108b7886db54646c6432f854e1784197836c889f2d3c6c68b7686db00b405b836d089d119e1d48b84889f2d3c6008b8486db0db415385e1005a1a8400e810b15811096b29840583ce2dda1b6c02d016e38a415380b70d9a117ca8c8cec865f20849098202854f4c24082428d803a) (ReplayFast.packedGroup 6 0xa1c14482b70523116c1b5868918920fdc3e5878307960fd44604289955e30ca143c289049a287496781cd005a0a1c139c45b06d61a241fb87cb04e60f2c323918e850f0a249298a1d26ba044c96781cd00160adc33586891a360a1c63a428981ba0a1450e8289056e0d22144caaf1775084ea958131025a12340fa86211316084a12fcc7318ea03847ae42138b362ec206ec8ed01b9082650c846f04aa539c342850108ae349c1868aa70875073ea73817b14dd06de4868a6e81bb06dc06e82b71895037606e81b70412073c12f8d3904262f720e7c0dd036e0824344951f039d082615b8b24836f03740db828919e20822144c1b71a722ebc06e827786ca2b6a118c7d7036506de06e823104be1a24795892d10f256f415b81b684bf0adc0f4423184620adc124c365175d05763d6815c8463037400582711e5624b443c82b70bed084ea908cd48413002c69c8203962607861888c38836f002c589951f187106ce20494f881bb0adc0db866b03664d7496781cd022628740168f9524a6037463b41b7836606dc5da41cf856e2f720dbca1d06c22efa0d9c1b3056e287401695bd10f23e544968f2b0cce449c66b41b3856e287405441af81c20dac1fb84d082bb0fdcb0c40dd81ba1a2450340dd9512037466a83391961037656b8a9881570dac1fb8a0281530d245dd409f8d1226aa005c37f013e002c01680a8813f02ac1bf8067013e33bc06e896100160a9c2f0866b02a103763fd809f813e0dfc005802d00ce037410195011741037603382032a02322c055c37f0016027c033950104060cec0aa409f86fe002c016809f015305541018e28813f0dfc04f800b06c2055204fc37f00ce002c0aa845f0cd628cc093840d189101a648a86890b2217ac33580dd1056210c46288e506360ff474c84108017002c03480ab00cd01a60058067015201a404f815d0ff605a61b28aea813f027c034800b0152484c54f868902d2547c3fd8aea82d31fec5fc415d973635245fc4151979a0db45ef406980ce002c055806881bf31041b68c4c8157103c0db87bb2b4e34841da93b3127a10bc1ba8373056a13fc824840709d9027e033846b001501a6033800b081e34843dd81b7127a027c0348dd1085e484c054838b2b55027e355809f0016019c2359213153e258449591351b1a1fec0d98b1a813f0c5c033800b08d6258489a87fb042502263c8904c80eb31040a88c4c80d3103c15a81ae8017019ca8080690152002c2318bf880d3002c0348463175d01a6346866b0d4e24ac48a800b00ce118c6258069189a271404f8c4080d3019c20786a100ce27640058c47011219ac43a8c4108ba594c34686a7125644d413f892d10f2312c06e892f107224c447888f500d21f0403a4089828e035c0868f2515fa3c8a03ac1dd039a018406e8a29178201d41ea8c4480eb1d1474c84950fce022428e80d10a6501a6005806710ea310422e96530d1a1a9c495913504fe01844ec8c470d36312c49888f1125a21e410b91f5033e31243bd811d1c8e189c12f400b8152002c0348463174101a6054800b05120934054806708c630743658c1913b2307c05596ab2a3e24ac49688792d4a306c06d80cf00d2243c6084069922a2bac2c88a0b042e1f2cb1f85ef00d212dc0f08c17105615fc057884301163bdc6888ef9100e1f0c2b38ef28017118c0058bdd06ca002c333868d00ce1a9c495892d122a21e4118917500ea2f7c4e2809f179901d61bf806722ea277434686670d4e24b447a8907126e093c19e82170bc221d44ec8bcd17b211740d587671466594c03081dd015a103c03a8bd70c4e2f6c08e953b01be20b476d8d1502d20c840e740758ece392c97c851907a1002e005806722ea19ac34680670d4e24b443c8d35199e27644878cdb06da32c2005c68d2a3e1a34a5b824904ee19ac49688792d320614b5280cf01b634d44978839126223c4495891500ce45d4005845d02ba0a4412784210d1a019c8ba845d02ba16449b98217121e29846578209107a079403a882b09a602bc2bf884301163aa20aeccd1121e32ca005c92b226a1a3413e827f0cd624b443c96992d4a032c69a892f107224c4478891500ce45d400589c5052201d4057811302b901d68ba86a10c6201d4148c09f195901d60e6817b22ea243c65585ff0e8a137427085b1010659f43f4400b925644d4346827d04fe0184089866b125a21e4b4c81852d4a036c0658d35067a085c6688a8b00ea002c1028a27199109de335892d10f25a640c2817b2d4a036c69a892b226a019c12491750d1a0cf443a89d9195a29d422e827d04fe073403a82050836189c4c54205925a21e4b5280db2d320614067851b0409092634686e10463019c231807b13b2243c13889c51635084e2238c4c841309dc2b485ec840b24b443c8931129a23c43a284e12e2a5b9204fc40306e227fc04f8d0e8407103403341e78d1a547a0d9cbcd2a4232ba0cfcc41141e3122085c1171465017e02f88e31ad102a650e80670216069c6f4869f08de58e4350935d026e06cc22880b3014e162c0548a2f040a067c1d787ef2da5069e11992ce8217019c207806702164d7409b81390491042e033950100ce4d7409c813703661a7c237930704aa114408581a703ce0eac1d8821306ea1ee427f8dd507c2566c14d82f883cf019c15986d8834f))) (q (ReplayFast.packedGroup 6 0x1e94167845f1802594c6628caf0e8a040a167ca3f18e231a463a874500c108161b0868d0cd61a9c4968879019a060cb5280cf006a24c44788a3f18e20b3c63a40a9815201d616c82050cd6037434686a7125a21e4045800b05be311c61c96a902f619f403a8f33189a030c335868d0d4e24b443c800b1872293c06896a903060654514833d028e0b6e166883311560d9a03ac00b1872311c34686a7125e20e4496887900ea0e6c310859b0d360fdc56985d9039a0b6a16fc66b0d1a1a9c4978839125a21e449591350d960334648817b0cfa0b7c6568f3319a21b2c0a38217199a0844171c66b059a1b2c34686a7125a21e4066818314ea5a9406780db126223c466182d58e8a12dc16a42df88ba36341fb827d19a20734310859b0d36176416dca9d0c290b66102866b01ba1a34353892b226a022c16c82b78d1a07e415b80de85b3081406e808b00160b42167c4b7059d0b5647c84e085a319ac34686a7125a21e4066817b2d4a032c0f9892b226a07e415d82d11992335c545874500c20adc65940618cd61a34353892d10f203340c196a5019e036c49788391262253422e8ad307ee28cc03081030fce27f441987ab0f521f243be88cd0eca1e4a168c66b0d1a1a9c4968879019a060c0bd96a5019607cc06780db125644d40a38217056e1a34353892b226a363449888f1195e32ac2ff8a61059f1d1427088f9059b048c0f2883c857707e43468c971b1a0adc6434205975e037415d8bd90cd21a3451a892d11ea1d9c1024211815e33a416584092aa60c3cafe821085770374346808b0d5624ac89a81f902a20ade2f8821388e2355206ec0531742022c10980dd17fe0ace0298e2881bb014c5fc800b180e19ac6c5892d125e21e441c80cd2d4a05ec06580dd03e6305a06ec1f9183e09cc06e8c10852b02bc2bf89948513096414441f38c5a26c206ec2b70be1022e04580531916002c06e81f318ee0a1e1d48cd483e71a34353892d10f2002c0f995bd03f702dc1d48c9283e70cec5dd419797f2306407084be8117022c64580530016084c34686a7125a21e40cb8bdd052a312a0cbc00b0116322c02982130d1a1a9c4968879032e2ebc5ec8767178e23d445881f317b61464a5587ad03f62f7c143887d07350a1e21f83f7063a57ea0fdc4710d1a1a9c4959135049e17843e181511aaa39520cbc295056506166458af106b23312045cc8b00a6002c14380dd0d1a1a9c49688790116325452780cb144e022c0058c8b00a6037434686a7125a21e41438c95149e5aa40c181471896036c06781f315e21d14056818519620b2caa984091b620d5a0c2ca830d1a1a9c4978839126223c4495913507ee363456987e719b6073428d87c1144a185a045cc8b0016014c06e868d0d4e24b443c828703e6051c10b95bd1872294c06696a5030a065c0678c9303f6134c057857f1ece3bb409188eb011507ee34686a7125a21e4ade8c9314a6051c64782bb192e07ec43e8c8683f71a340fd86a68577323c64985e10b22088425b841f190e438c15bc4092b190a1e0f9805317422ebc5ee868d296e24b4497883910f224ac89a800b178e11c43d6828715e215fc87f90fb0fde43dc0b580f7063e540c7ea42878f5a1d144f187e307e60fdc3e083e9179907ce0f9967b00a6002c109868d0d4e24b443c8287056b0a5462582b3ab7a30e214acd35019a333c0cc8c90850f07cc029821303e659ec5ed8baf17b21d9c34686a7116a24b2109cba117f21b2c60c42059276297c5ed41f39916002c02980dd0d1a1a9c496887903e608144a88a4e840b1a34353892d10f2002c61c89512d4907ee569845d040a28ca0f9cc8b0016014c06e868d0d4e24ac89a81f31776481c5ed41f39916002c02980dd0d1a1a9c35081fb178e2f743d6892f107224b443c81f315e103766458c0701ba21e44968d8a83f715fca6341f38c621d143f487e307e60fdc3e08bcd03f653e20f8c46d07e103765d095bd1839014e15b80528187192466640538426014c3508589205a030c109852c8187037402981a726ba18b434f8473260e188406181370cfa09540f885bf0b96198c293959b0eaa2014214962283e30374310935d02720f7c109800b0c42494c7008294818737541a88db480a70adc06e8287042614b496782b30186014c06e867b08e61a7c12a81f303e207acacd8e01051219743308d0b056a1284288935d026e1bb215ac2b304262b82159c0c301ba084c00592cf26ba04dc02981f30ab63804254829485374bc48d0429588e61a7c35081a70c5a4c1c2c58ffd22f630a4b674291a2f630a2061c0dd0426002c35080c2851319ec33185250149030e96c8dd508e61a7c967925303d60a246fe930d06fa030a144d2d91baa19ec36c87870f0a06d425482c50b3a176c2ee87f70b162c5a143c6210b361a740fa861325761cdc12a91df0a460b14ac59579148a150c9ef8427025509ce1fb87cb13f5030e29282552276495406192bf2c21097e18f909e8427037412f821304e60adc544427381ba097c1098a1d056e31e212fd25304e6097c15b828586c23102139ca1d01ba0a149ae92cf005a0734089825f056e0a441a4824d04e5097e06e8285143a0a1c15b8c330b2a1a245dd891b04bd0a1e143925305120adc6204289a4a628741438361155e31a2143ca1d26ba044c96781cd005a) (q (ReplayFast.packedGroup 6 0x3064346818729ce551c8bf809502f6039c46a807f1985076633486a3125a23d43b3953b19a901fe579800b1922333c3d696810e8a1a6c351892d125e174441c8d750fc6278c2c787c107e60fdc30d807f1959073e3d683f7042906c6029802b001652bca73954722fe05ec0d080cb035606c466d8c950ece234c1b088c118ee40943418211196106c600580530056539c0bd917f019604bc0d886690d4624b447a85d1036f1eb42db864510d106c63348767296e24b447a94ab192506ae334812f180e307c60e81a5836e52da0cfc7ad2ba9066e015800b057e52bca73917f02f6032c46a80a919b632541398d651961061e60c8c9119a20afca5794e722fe5a04667817b11aa29bc48588bb204a3594656412f8d121a3460f40df983a02a460b4095a9ce45fc46a80952a8e039c57981a1295e261c3138a69098a14342888a9105ce36fa054c669092a02a449686a30c86190449340a991ea17447f8407b8152014c5fc802b00f62bec06f85571896199cb4e8c33131e08c40cf40df80f602a457d802b00a6115c5fc868d01be1aac4959135250e30cc09781b11cde065c1368973020210243ba412f8152014c5fc807b005607a4355892d0ba2002c15f8c39042e312c33385910f5a16dc045c17b04da032c0058c3915f61aac49685d10b221eb433385b7030e066c49788390d1a093c51486a11892022c08b810b059a217421093730a4220b2054c6ab06ca01ec495913500a62bac01580a90aae2c944c7800b130a2c4c34d8b230e7a030c1188b1a81871eb4333843f0d1a24bc41c892d116224ac89a890708ba0fdc56981ab04fe57ec3f281e303ba04743e087c923ea0a843bd83030eca147c1b740a986ca01ec015800b162652bc49681e90ba22c9433381ce8117134c3a2858b2c42278a03dd4eb005501d664b836d190d00ae054866b049a01d40898053001639f4045802b14661aa441e842108ba24ac496919710f2030c15a807b188e310428c87171e66217c2f28c4c80f7002c054802b011619ac03a8113146610540298e7d0d5224b443c8263025e0ad4130817b018620f40e6845d00f6051c10b8d35195a3ccc66882e3081225ea097cc9101c230e2015c0a9005604bc03a80532c6e4a340a081130cd60764340808b042e449c519892d082a21e4131826102f656f40d281f903c2176c250862d0f6e1ec414d85d709fe1fbc32b94ee83c319ac08981d9107a07a40f28a33082a449c496887904c6098401a81670d42162c0f08c45096e1d1480e8863205d07863359127126223c4a9080cf130a0b5458f41a5964a0354625412f8016080a015c6810116014c73e80a90cd601d4089800b14661aa441e8459082a117422f892d039a21e41318261019605ec015857f03e6040c0d2812f1871069605795bd19620b2c20495532bfa09743a48354825f02a43358075022628cc20a80531cfa1aa4496887904c6033c1308035107a059c065892b232e073422e84210016294c6498c95190e04bc64b869b1b2d04be335824d00160b343e188330a2e224c2ae84931a82034c1478fd4820702dcade8c768057022c054866b00ea044c51980531cfa1aa44968879125644d422f800b005630e461995bd056e312a015c08b015219ac0298e7d0d5224ac89a8147001600ac09782d1020504be15d81fa8057022c054866b00ea044c51980531cfa1aa44968879107a073422f845d001600acade8c77196202b41658409129e06ca015c113146611740fd8c87025e00aa045c0531cfa02a433580750226085c0058c0714162fe40458c1b028e0a8c3548c19125624b4498891510f223c46a396a5019a032c06d80cf02f6060c15981f317fe305c0fc8c1f0e8a12dc8d684e10c8a27c42f640a9975e09dc03a8053174202a45ec86690d1a093c0898bdb0a3228d4519883d1256108422e9197115a2f3438b8d6f0bca1dec6eb8bde815301d45d780531742044c1b08bbb025e00ac5e6815108ba07e46458a32805702b420495cb059600ac56687870151065e0f681a481531f5448e407b801601ec5fc8afb188e30e43468a4b146101ee03d868d2a3e0a8c590407b8cd6065c57588fd10fe543a03ac05300ea02a473e81e10cd61aa4496887900f6543c06e8a31188d07860868adb175e2e845ed8bd901b24c4a06ec00b03c102a602986a100ea002c06e866b011602a457d8c391892067cb4e9127022e1104619892d1ea620f443c858b039a56f413182611896032c0bd862d034a123c37682408153014c73e80a90886014c045866b0a52085c0059521162626141b09127160e24b443c95bd2d4a098459280cf01b607e413882cd13fa238410284d3094218b424c9010840b54844c2866b224e24b443c96a5019e036c221826103060b344138841126223c4350858b163e3d4c3a284b70526138206ec07504922b6a054d51f1645022e5fc8c1b2a422baa03ac08b00ea03740548205188e30cc2738c48859f0d0c3a2852f09ba17a425c86cf0fc5081634682a306c231ca045c52900ea03740a380a901161a3433586a7125a21e40058a29187230cc52796a908be00d45199653023610da045c0dd0d1a02a433586a7125a21e40458075028e002c06696a502f6032c0f9866b03f6040e346866b0d4e24b443c80cd02f624bc41c892b226a19ec10b820513da18842cd8f330bb2) (ReplayFast.packedGroup 6 0x49c64996ab125e20e449888f1125a21e4b2981df039a046c090892b06da00ac10b8a7d195e11b4201896127520a1c3e0832700d20c2c6818ccc80ab00aca2d8007004202dc0158095015e027c335824d08aa301c60d8e7d03c21e0c893892d1262015443c85d1129a30742c8840f1b0a2a5c378873f0f4a2b043c985b30502306202ac39300550086015945b00420154003809f19e219ac143862d013e02bc22f868d0cd61aa4519892b125a044c093913510f209f452796a9039a032c0bd815f048a1024657836d19ae1a6ca2584e51c0d01560159457005611540038021013e33c4220837f0cd607940a38c75147e31dc893862d0cfa24b443c88b1149e5aa4065817b2d4e07cc639805518f2166c79996f50bb231a468d83c90f4a50c4afd40558cd6449c4968879149e0344b548183032a0b6a010c02b28b6001c057809f0cd6008402a8cf117fe307c60d8c1d051a449c60c892d1e3221e4089814b149d01f6a5b84a3108d0156003809f00564d749678f95025a04c42ad807d01ea01546788cda80431a2404f8007015e19ac05086a3125a21e452780cb02b600840898bff18363c6460c40a18d12178404f80070cd600ac9ae92cf025a04c4089855b00fa03d401086a3125a174454c80a100aa333c78c8cd480ab123402a40a1813e1a2433586a3125a174454c8879005603d400396a902f631dc02ac0af0c5a12941ff878b05da0152003c007014202a4346802b060e027c335845512a608446818d2d0d5224b443c94550cd6096c0c28c8f19565aa41b6817b06ee3322054c02b134a515460b40a18056515c04f80a1000e19ac63883a919890286015945b000e00ac0508095182d02861bf800718e2305c9ae80a90226331478c8cc2800f00ac00383070d42340c2c287451a6e14ec3a5902e800f00aca2d800706fe04141028155013e19ac01586a101420db41d4845f2ca607343a28caf089a11b41b8840312c24ea431887d5064e1b4c958874b1c91028604f8cf7125e20e4496887900560dfc04a866b0e8a028460887cb13f61f8c1f987a5152d0286015837f012a027c2018c1b0e8a33dc498894d125a21e44959197089a19ac3c187930d921d8460c86f108fd001e04f866b014207ec04f800701421d14678866b0d1a1a9c497883902860ea422f8caf19aa594c1b683f7039a335c08f87e6828719ac34686a7125e20e44968879125644d46348d1b02060db456987e713da073408fc7c10d364aea050c00700561154050809f0cd6096c355892d125e21e441c8c071a8e30443a283f700fe1fa460f87a50b3618848b58142800f027c335811f03f6027c0a3866b0d1a1a9c49688792d52293c01a8cf1125e20e4498894d11e224ac89a81e503d60ea422f8a7d19aa28ccb298f330172048400389ed13fa213c0728305059d07ae335868d0d4e24b443c96a90306293c01a80cb126223c44959197226a00ac10b8a3f18ea040c3a28f3313da12dc16684dd09c2124c0f58c730eee461428b8573017223e20f5c183006a034447c411f8056028404f866b042e051c5ff8a0b180e33c43a28c1d0d563ccc495892d1262306c60f919710f223c43c184b7149e5aa47ee84e1006a060c08f812511f10286350935d259e04c409681eb0ab60e9c05082650b0a058a132d35d025a4b3c225855a828719f42ec89c70ba9027e04f945b0055027e015944902860dfc04f8ba10056099418c8bba85131e943d688050cfa2f72132c4550d1a0c1c23889531a0605446d08bdb179a2f647db851906b61174334892b14662b4c8cb8113039a183a0a1c09f1742050c5ec8bc70056084405b84e717b5050e5e3802b028602dc53183be813f00ac04a89a517764d747ca811317b6027c78b8bd906fe02a2108c471042249fc13286830ec21dcc1bd800122a5029614480a4851b187c14a42778cf62782133c3fb13c5097636e83ce84af010414642158cde53d2108c0f50935081e00e83b2840b17841534203885a0d120fcc25708f507b612a826683cb0c4c0154145842e05120f1c37f065d07861bf82a682ef05dc17f415586fe0552017c529005d007610b801c817702ec40141dd88e219320ecc14709f106de3338e2e8363095c598419b8e6e30f20c3c4f5102905a6344892481bf207c2a540a980561ddc07e845522de45ac054935d259e04b4098855b091a12a40508c5081534f1c23995331f2a494c34f878923a6207204ac9a50059022e48984e280ff1a24a4c827280f70e141c18adc80a71a341a786a6805758bc06f800b00fe30e462587ad00a62fe4346807b188e19a435094b7125a174404a808b0056032cab58495188a189cad48afb17f231242c4926b2e0d00ae8bf802a811701fc0298bf918961a340058c39296e24b42e8809500560afc3d68217189a022c56e409580f601fc6238669001630e401594e722fe05ec0658a6f0152313404a8c448213045c08440dfa95e00aa03fc02b295e00ac06f807b00fe014c0b483652d021a34353892d11ea1d9c8bf80cb29562c8a073c365163d037e03d820700ff00aca57807f00f65a0401580530016539c8bf817b0196039c04a80df0d1a1a9c49688f50ba2076405481b7191d039e03d968100a604bc353892d125e174441c802b29ce05ec03f807b2d02002c0d8819b191e33245378cc680ff00ac03d80530016))))) (q (q (q (ReplayFast.packedGroup 6 0x67c0ae817b182e304413680b308da026420484f7123e0ac417e405f83d602bc0fe945506fe34ac02081e92d025aac495913500be01ec89781f9089d01eea2a804103d20db41bf8d2b2d025aac4959197125a07dc1f9820303be01ec656853b09ed080e06880058a7600120fbd4552d025aac4959197125a07dc3d68ccf03be33520fbc30708e20db4b55892f107224ac8cb892d08ae094c1bf94550fca1f0403d80d123d614ec069c4ff0f4501ee0b481df039a06cc656405fa8aa5a04b4e836d2d5624bc41c892d0ba224ac48a919718e631a45b48c7703be11b43d6859101a62b740cf849702f631c413680b301321f042d584f70fc61f94b1f82b10e3201ec02f87911d7d02662048099142607dca8541fda8aa01040f4812f164219a4b55892b232e44d4a2a8ac700562bac1b68b1b0e7a122459141eb815e0486a2a8121225651540a4c02b06ca2d6a090cac715d600ac2418b0718022c8a057c37f28aa052402081e9015e5a0409096ab125624b48cb887903ca04245ec81df17b504266788a31199d02bea2a8149015e1aac496887903ce01040f486a10b1240b4316810883cf2cfc5188b8282131aac4959197021219ac0f3410997422f6c5ec810917ad079e355892d10f211041318a3115ce5ad466640afa8aa052402081e9015e04bc5638aeb15b62c84015836d19ee2c8c58d892b02a3465c24440418082369c0154149a8aa05246d3802b16b62d3c56381e7167d05260f5837f28aa04bc0f4814919160484b55892b125a44d443c81e503e61154560877703fa2cfc109815083fb0c1c220826301960cda0f9c02b16b6547c59f414983d651540f481fb03e618fc3358b3f17422f6c0a8802b022e05a422a86ab1cde25cc4958037232e05220f9c1eb28aa07a40fd86a12d5624ac496913510f207cc59f844f0882543cb54826316b605ec06584550eee1674b088e6f1b22196436f41fba8aa2b1c0f9ca0d005507aea2a80af1b4e00ac5ad8b4f158e2cfc5b4868d140907962fb8b24815f51540f4837f03d65aac0f2892b024244d4057873d2d3a2eea0f5c66b097a2e845dd897917b507960a0945503d21a84b55892b226a078408a8f5503b2162c3168b4f08ce2da20f0c73d15d5077e1278689022e042c0b485190e2e10842f2885e83472e1c71f8b888313187c2c54185833a3c7457f87a502f63dba002c7a3059600120bcc00b00562d5c1af8ac282e7356c46541558e5e0fb20a5c5890a2905262f483248287592c62341318cfe39a2096c06f0419049e22e844126a104969ae8711071904861bf85370f5a3072068c0d11835047e3ac866282371dc43b586ea821f2d6c6208def1895041e3448b691a6602da057c92d015e21e464995bd19a904160c5819317b9040e0ed818881a332bc4eb8c92815f24ac496913510f2481c0818bba81534c8c26580a180f2056a04fc0b718d25af45b44095970a00bc666407d8eee4e3203ac021155e0dfc2f080070d422cfc335844119ee33c4496892f170e21e44588839149e5aa4065817b00fa2da403a8cff16ee01fc3e58b810fca15fc250814880eb04d49a180c900e901f6065800700422abc04a8777066a45ac03e829d0f4a52e45bb4095800e1b3203ec57508e61a7c3bb95ed1a061ab421a81fd0b3e05e203ac9e70aea15ac0fe84a904ee0a6c2bf863680d303f402ac77708aa45ba01ac689296e199c3d6890d2ba500860038067006a2084a6080210d1a010400e806904ae2dcc5a38cf105462e545b0867d00aa2e446978b6a80d301d40038067006a5304103882100420074b55892b125a44d443c8d8d020e2dbc5bc8b3d19e22df433e805500d234bc5b34075873a00d2034c36d16f500d60038067003a2e0c5b880210d1a09d41a58a35125644d4227803516d2254c5ad82a3167e0afc22b82530ece11b4498894d125a174447a866900820b2c5c294ab019609b40bd8a6f170e06ec6748357086a1deca518807069a1e4c1e09238806b001c00e8b83004234bc5c24021a8aa001c00e8b4f11da001c00e8b4f004204d42378007008200745c1834b167e1a241518b5b109a07b40b993428043007400380210dca001c103801d17060d2c59f8689049a1104354892d10f2098c130803501a2060c00380670d121aa449588bb232e2da44d38147170a01a43c18519022604943648571268623e44198b81039a227c058807508b624648a54075800e2e1425d84550d121a7c5bb82c90aea16ec0fe82bd0faa0b4c7688d0526e901a678b8b848043078c0168b4c800f00ac0108975013e01a40158021060e001c335845508e208444a9807d190e01d422e8ad30d36189c7db8da1119e28ca03ec09f00d219ac34680210056001c1838d030d5224c44a6892d11ea22c443c892b1176254c108847108aa11046788a4f2d52032c0bd96a7066245bc048829d0ec20da40bb807d08ba0fdca5c8a33022652541a9877b058256243c9407d995e32b4658947b0c5a19f424985d680d300ac0108975005600844d280690346301a034c37f005600844d28307000e027c33584551a0630644a98e7d18220fdc1b5807d183a18b433e8055146a24b443c88b70cbe51cc048405592a611c422a83070406200c4008091021e1dcc7948f21112100860159457013e015401080b70cd601a40f081fa80d3027c22f866b1466) (q (ReplayFast.packedGroup 6 0x2c9204ac6ab125e20e443883fb03261eb4133822304521f9439f81cd01061f049a192331ba901de73594550a5900d6029806107f600741bf9455006a2c94355892f107201dc047c365189501de695916b09061e94a99878914f10186029945500c2001c4768076811b115407e877722d645bc9e395330f1237543cb87bf0e220cd203bcb8719e22cfa030d45500be322c0308e6b00562d6c5638993167d0186a2a868900be0dfc355892d10f207940f984550bc2014c12a806122d64f1ca99807701221e6c03dc53b0f7d01de8b5877708aa11cc34f87891baa474c09284f680c35154344837f0d5624b443c81e503e624bc41c81e702122f740ae8bcd08120d8c0028bba80bf23b4029c05f00a6515404c805328aa017c030801d00f6051c34083fb0d1a34cc5ed831917761aac495892f226a21c44e78bcd00ee2f7c3eb8dd70f0a1e1c16282cb26e234fc73784a70102023c8cd40778d1a34cc355892b226a273c5e6892f10e22eec4ee83fb042e1a842f08d612bce2d7c091811d02fe063c41588431132023416182cb09a618dc7f5405f80f6115c029801d00c24b340d4817b1cde39c407d825307f6515404a86ab125e21c41118229039a020c02f8c1f0d36477c29185250dd600a456782af1c8a173c26392a9228a14fc0af405f88ae0074966817b28aa1aac49788710446073441c81a91cde39c42cc80771c522ffc06481bb00be00a203bd16b00ee1e942bf87e90e8a305a04ac06100a6007403d845728aa39f496681a902f639bc73882530d020fec10b837f2d7a025404f8471019206ec01480af0d36477c38d8d3f12ba1ec48a2958b26e214fc7338413055632aa057c01d28aa32cc02f86ab039a47da04fc1a902f6115c7378e7104a65154057869b0b36477c29185250dd600a456785cf228a35148b5809f1bae08049b883b91c2102be66b8c0118f101ee029945500f6041410b86a106fe071400e80611f0e18e42bf8f8480f7014c10b801d00c2115c966817b028e0fec01794550d5624b449785d110e220e4111822900f6016c60e85b904ce00cc3a28d831cb901ee02983fb08ae007403092cd02f651541bf82171cfa1aac49788710452020c11181cd10725af405780c301a20afc083807b1962104c133873f05f901ee6eb87d70d36115c96689f901f6094c03d816f06f2479c69f87712d764bc445e410782f65af4129821728aa027c355817b07f624b449785d110e25584083409f850a027a083c69b003a1a0410b94550d421f5c6eb81070b1e2a3c63b83611895041e30a861b2a9a130c31c40d181f6115c966817b28aa1ddc8b5916f1a5654cc3c48dd7195e300404f40c387f6085c017945519b61eb4a5b81b7125a24bc11485d1107216e454782670fca00cc2c987410e8a255472e40af80a6115c00e8061259a05ec04ac3fb00fd0186029945500c2025404ccba11cfa34ca04ad4550d1a34cc56d8bdb0d5624ac89a95e11cd60922030d45500a600748958061175a2baa045c59903d10186a2a805329ce05ec00e917f01de115c129868107f601841e18e6f00fe07a434d859b2dea148c53986eb100a173c567407fabce21c45844061a8aa014c10b94e702f61a34b5e801d2256115c129837f225e1d7c0b7806103d214b403d8b1b06ca043a03dc4710fae0d346eb4061806a075c592816919a9017e4b982d70129014e02f80210d02001c0a39455169e269c03d8b5b087e014c5c4807f167e19ac6788b870b362e141b0912716d224b4498887911e25aa4131817b032a060c067959917021d14030808b16ee124c9058dd70bba1fcc2ce407f8d360084003837f28aa094c22b836116d201fc8ef8e6f0a4634fc37586dd0f624514ac593710a7e38945c0841319fe0aaa03fd455000e008422b92cd170a0d845b4817b01f61a6c34689a70d422e1c3558667018624ac4968b77232e17443eb8dd71e4e1dec322858f0aee15c408984b502d618e43084053a8aa017c003807b16b62d3c03f8b3f013251540038b5b087e19ac67b892d10f2098c065805302f633c45c3836d16ee00841bf8361020e17c43fb87f3045e558a04cc43f0cd633dc496887904c6033c0658053030606540bd9455000e33c45c3836d16ee11b42f089a700421a847378b8506c20b34083882b0b3a25cc44c881d0cb2059431b82c305963faa03fc00728aa2d3c1b68b770bc201ec346802108ae4b340bd807f170e1aac22b92cd035239bc738817b06fe0afc2368b5b169e24ac496913511621b345b480c912e606ec01482d7012a07341e0827d083a02641f98aca813310fc1c787a526e20ca417b409586ba27240f8407f8cce069203dc007169e008422a80fd0eee45bc5c28c0116d1017ea2a81eb03fa052402f80af03d607f4a2a804103d2115c129837f078e1aac49688f500f62d3c60c81310cd2032c04a8bff0122306c04c920f182205dc249807f1b76305a04ad4550d5624ac8cb8ae280f7515402081e90d5624ac8cb892d00f62e0c33481df012901eea2a804103d21aac496892b232e0db489a812f250e01ec1e3845701320344656866903bd02660988253060e11c48f584ff2b5501eea2a8c730cd2077c63a405f83d602bc342845706fe017c015912f003e349a02fd45503d601040f496812d5624bc41c892d0ba202bc1bf8d2b00be2d3c60e8c190356) (ReplayFast.packedGroup 6 0x32d44eb8c2080cf00bc241800718421a44a57800719b2334c66e866d29ce05ec53781511215017e0038b28805f00bc02dd4ed00a500be476802f00b6001c02f8d492a02329a030c00708f9016e017805b005e174c02fc0072a02326202dc05b000e11f457a89c51639016e0038c8d138a303a017c8ed005d014e40f8052805f5164017800706fe52bcafc912b152a45fca738cdd057e308407781a10052073c6b28cb480a745fca578d4529621c2434282530d2e53a4a9993c70f7e179c90b915b0d6101060038477165100be017804128ae014a020d4af008251fc50f94e88083001c0a0868f1842334c5948c7b19ba162412781170a321644336817314c900be017804100a7208446c4041805e00d440f88d8806b001c66c402f805e515c8d78cd4805f00bca2b836318e900bea2b800716522bac1c381cf163500b61629370802718cc7c3400b912e127a003c02d0026002c2388307089a00bc0034021860e1134238802e800f004c016800b00ce001c183844d08e20ab48b180212a2e56ac4508e02805f0954015ce03004311341568d3714fe545a00ec4090009004e00994550042301c0168a1d002651540108c07005a2c4c00e802b178e03743bb81ed22d636443cd802f1a6e0a5a017c77708aa054a015d45500262c4c2418418803b004ca2a8b130042301c34f8255005a1a8400e804119222dc464b8669005623b434486a908aa2f1c495892d1926162412680d710f223d46b180eb2a76483c64a817b0ec2124c140867d0b1e20142eb86630f6e4d740d3862d0eb204e464784cb05223752010c68d28aa004c529802d067a00bc003802116e201a46498c390d5624ac496913510f2273c6438035178e19acb9496a5019a325406d80cf02fa17c40298833113e5c5418e82c3059607747f78fcf05da1fbc4808e0c80a7074c091827a806b5154009802f000e2dc401086ab125644d44e78c87125e20e44388931129a01a4346847101f609b415f817b006a325c3eb8dd70ef60b2c1f483f30452082c04192390f2500d6017802101f609b40bd8069057e5154009800716e2324c355892b226a273c64380c901c601fc64a83f315960f0a017c68d00265154589802f006a014c5e3866b2a3e30e473580f91925014e8958418806b004ca2a8b1316e200ac22a877709061aac5e3892d0cd621e4649810b082a2954131402fa8aa004c589868d0082324464b8669146a24ac496919703be324a016c013016e00b4a2a802f000e078c6038c01192500be00980b7005a51540178145180e17f4589402f802602dc0169455005e0d8c575402f806a19ac00980b72d3a00d43359455005d00d601a8013016e00b4a2a805306322e82029c013005a048201ac013005a02dc0bc9455008204bc73586ab125644d48cb81e11b4a045460d8a65183100be58383a91645004e029802f006a016c02f83fb004223b4003867d08e61a7c12a837f28aa27a43558bdf125e38fc8ef88711072104c292801300c22ebc1b08bbb026a07fc9a180f7014607340b58db90446089c5eb817b14da584c8cd406188aa1ddc03e82890afe1fa43a28bd680bf0084476867d28aa1a247ed86ab125624bc48a88711072017c3d28061179a09cc0c284a117ad0186a2a88ed004245ac5d7867d06c22eec09a89e727ce33a202fc5e107f61fa40ce873f0e8a2f345eb80b10aea15fc25083df0a1d016e01780350042014c47680070cfa16a434f825506fe515403a8b85167e2e240d1868b0cd6477c67f86a90a4a24b4497801310f220e4b54817b2a82466c5c087a526d500d602994550d42017c01a8217259e073401783fb06fe016c03081e91c7e104c6b581891ff90186a2a83fb00c23f6c1244061897a016456d405b803a0feca2a84551cd645ac7378fdb0f4a1ec456d86ab125e20e43f287c11baa0d8c27f8bba806b017c0179455006a016c0a4916b0eee16b473586ab126223c449688790eee51541b18c75177601843358a4f0e8a12dc0a784e080c32da45dd8c710cd65aa4527862d094205ec065829a80b700bc01a805f28aa1a8425e8ac715b600ac735877722d61a240fd96ab160e24ac496919710f25aa4527817b01960e54b088b230536145c3c184a10ae212dc58f403580be00bc029803528aa01040f486ab125a21e40f3868903e611542398255011a0fdc02d935d032e0d8c030830700ed0236a2a804103d21aac496887903ce24bc41c867d0d1207cc75984550d3e09541bf836300c20244046805b02ee1f2c33187e50f4a20147208e0e811b0c1c22a847304aa4d740cb8077a3d604e49908a7f07ad01865dd84412839016e5e68a31195900d6a2a804103d2017c0178053164212f456396ab005624ac496892f232e21e447a883900b62c6c1fb803480b71a24a2a935d00b6044c5918a65160d00d6a2a8b2115b612f4b54817b232e19f47598455088201040f4825506fe00d4a0e80911646016c58d81770f96074471d405ba8aa2c8c3448488806b465c344945526ba044c0c0402f80a60dfc030801d006a0234476814728aa04141fd8217005e27a43558bdd175e24b449787ad087e22c42e8887110720e442dc82230452099c14f84db1aba016c6c1403580c20fec10b805306fe51543508035038a04147bf8f871b0e104a01ac06128aa0dfc02980351cd60afc03b8095011e))) (q (ReplayFast.packedGroup 6 0x2fe12080be833b009c0c4845528d6195c041802703121fbc35f4083804e06442c0818908aa1aec35788030ec21db400080c50106198a062ca730a4e03140ad4083804e064435d818908aa200c2c185c10f32020c53f83a304ba344c31a85f92d8238f20cdc1592499065e3a2807e832353a40134187ad4e142c17780a3012e0cc435683c90362171c31a4179838a5a440a8916282ef03d48ed806482bf45cc0af84ae82e7009c09340ff80fe03fc80d41658e1648d20a9c4b700fd04de097806101b9042eb1e8ac68207143c614807e81cf5a1403f40e3825e017a061c49500fd02be371951280ff02bc061813701ce330c338807f103e054c9098c8f02e618ac30e8b8119920fec08181910216305c1c38c4506ca038a0a9c13700fe207c663815302ca323a0a9c173026e039c03f872708e211b4239810b182e27146648625170207540a94173826e51fc03f4165826e02bc06189db1052042c9058cc881cf04dc03f881f1582311434b871d01cd04de14c8136824b035caef40af82ca0e640b28125231604bc057416582ca53ac092416582ca01fa092c12500fe04de4108136824b207c09286790d2e161c360416594462732092d45f1c12041640f94b1133a1c244e6846d0cee1a5c3bc8e652946061c40a85f92b3503ae2fc863481c701f458f40db81b22f9c06a8c54817f059408e4023804609ac0924007800e036c07581990209001e00380e3017d030e061829917ad042e6558299021504de03b8027015d049e030805fa8aa017a089c0dd08820322068c2e906ad031e47481ad2281010607c80ef006a049c064402b818e10ea010c02124a61a7c237802702e60344020819708aa07b4183825526ba0a2c09b802b08aa0c1c9ec817722d6383c1eb4021804e017c0b98041000a065c0108589022601846984113804e05cc0688041032e00842c4800503da4b3c1e98ffc8043001434f80d103da0da422a8113090600848b58d91019203749ec926502f204020cbc69f08de05cc06895f503d905f6030817c832b0bf498a82f2831f3ea410c8f82831319dc01341858e424cb20a1c0d9028603545ec41838956596453d418186c631da0bfc6b52585038e0c680e281b3035c06c80cc82fb0374064810913b604020bcce6f0f6225b20b9c02706ca017a0b7c651271105ae00f852682d33ebc10c8f8882cb3e1c75582191f59057e38788da82bb353c9a086b082a7330c6388cc52816305a016c02d052d054621c8416829f166c2d181c6829719dc713414982ae4d720a2d0ed0f22439a09ad4e90b02047203ec02700fa207ca08867326ba11cc34c82551fda206c6ee86bf0eb21d4c542407d826a01f4a3f94e90b0618d209ac47328221a6412a9535026904e640f8110826b19dc40f873528fd04c633989d2819b033414c8bae825f208403b412580463a5c10f8f788233009c00240b786c602da002c11900be0fcc1b180b7000a01d208cc11900c2017a091c3fb01ba0184013805e8243140c02384b0800f001c5f8411d800e09a208cc0072c01044e003895e821f001c61a410b800e32da084c0071969041e0038c2c820b001c5cb4101800e337207ec00719bd03e60038c2081ef001c5c540ef800e334a076c007187d03ae0038b7481c7001c65340dd800e326206dc007169103460038c4e819f001c62d40cd800e2eda064c00717c1030e0038be2817f001c5e540b7800e31ea057c0071659027e33c914f004902763e9939e8133188c34a89a8811f1a440eb8dff1be61f74716408d88e24fc2013c007004d020e0038455004e279422a8677103e200c400876d2a66072c97386b080fb001c11a802680a7001ca3f8026804b014c012807d005e2a94a7382390456247c059808e80fb01f4a7381a1004a247c8bf807b005e2a9490e8083228a38948bd8f950d361cb43978e6523ea263c91f81008107009403e94af2a66389203ec02f154a189ca7381a1295e009448f917f0d0a01ec34d807d011a08b470282e7010645142a384ee81074514464931106ae020a046c02f154a189ca7381a12a8e52bc8bf868504a6091c534898f01825bd42c48609096501f634d8253278e1efc3759217160603040808526804b539c03e8237047652bc04c802500fe162c046407da9ce01f411581a12a8e01ec8bf84570d0a00bc5528253013600a406080bf2dea14b423882311b4101f604c807b057e01f204cc02f154a189ca7381a1295e45fc34d8099046e02742628101130e052a04ec5131322144204cc02f154a189ca7381a12a8e52bc8bf8a69018203bc0e489870166091c3048510812b15349ea408f9c4a45ec4c0408d9dda5a2c87a408380be001cab2407f800e332a03ec2f30e720bf203dd459005e2a9403d838108a619e450d912b04de44a435e86950c4a2a046958017005e2a9412985870a4e2c0c262809d0336144448f866080f701f4241802f154a094c34d807b1a8a45143b9876d0dd647d427f917f0b4203b4707407b84a6114c048879b04de01ea03ec00700be114c1378d2b225600bc5528c7b193233743d68cd902323e542c4814125062adc7b64077800e11da017d501005d019e34c857a805f014c01794db000e326401794db005e019c521820880cf017c0338075800e5682033c05f00ce001c01783152c020da40038cb51842537c66c4069800e) (q (ReplayFast.packedGroup 6 0x402067c14700ce189c017862d0c5e516c0a38077153e0d9406780cd024e20a40764067a8aa019a017c02f1549044685b90d702ee3bda087c0c10221032e817807f201d027e08d818480cf019c087840f013e062473982ad0195027e0be8625013e02ac087840f103e4fc404686b1085e39cc394914315d902ae700917a813f043c207817d013e18943158067008a051c6c280ab0a59043e0a3817d0c4a07a404f862b00ce01140c08189030e04fc055c10f028e593c76b80ab1c262972087c1470d7602347008d4f0322025408784b08323046c75b40ab828e593c76b8f112aaa02aa09fc06702fa18ac04f81470c4a07a40c08189027e05f4315809f028e18940f481810d2e11c4685418988120b2caa98acd0e561ca448e4187828e05f431281e9013e18ac0c3818186c6060463088290271061e4f5817d80ea02dc0a38045024e00740be80690c4207a2034c06901b906167528ead02be3a9a087d6371ced019e0a38067030a001408741858c4208cc0be87d7036602da0bec147024e052c0be410f847a08e47bf82331f4e059c0338147024e085c0f4810f0c6216a41f78ffb030a4004177872b1fa200ec8a19006830b057c7fc92b5200e00ec7e891d722d63502087c0370bd24c8c08741498b222962087c067028e08f40028ffa80cf019ca7486bb028e18940f4862b047a08cc02296cd20563d840a9811519aa306cae78591044217fa033d4e9008a026c31586251bf2051c35a86bb0d5e11c49f891c7230248f450b4045828e0114087852d00ce11cc26f413986c62eea087d45d00cf0114033945b016d019e022836306ca043a022c0452e220082022c04508de137a022c8dd02723964237952507be019c34c8149008904e64b483510271011605382f7008a58ac6a093070305052623786992a4a50dc685813f8e96380440f808c823f065c0a990208237046c80981772041046e0bc807f201904462a08526817b02f49358b11027d041e36884cc8207259c1f640e1801a12c2065c2fd15ee0652061c69f022102ae2678102814b307414c810680b7017c40f80c316422b0457d805b13ca0d84583405b81862c8402f805b014a02ac40f86770b521a5c213845708a24a4c3fc881915b62c4c9e395330ef6121c54c82e10196242c9488563232e2c8c28b868f02a615c2061c05f00b60294061845708a2115456d8b130f8e2bea061c05f00b6029437389e5132e11cc5838b1b15d614143b7405b80be207c9058b1b01862b6c02d957d139a2b1c575847103aa2c1c0708b2128162c8a070ca9500bd030e02f881f24162c6c33b869701862b0457d84430d7e510c15c8ac7037a2baa061c05f103e482c05586770d2e2c8435f805f0cee16a43128623023a042c51080c3031a3fe450a8f808157017c40f86770d2e1ff407a899d10022c4c56d842708aa206457d80ab03d2482c08d8b1b035e2c82055c05f0cee207c400845515f61a5c2138819133a2b6c07a8b130ffa121c05580e1163624045904111a59e044496c935d0292047a082c01f103e382454a810481af2e8406b8c18830740ec80f815f2021012e0258dde82ff19ccb6a407f89b601fa042c08500fd05e626c807e82ef135c03f415f89aa01fa043c621010d0546183842280c7018c0c2409f828e027a0a5c14700490526305879c82431c1409040f5829605ca04ec69b0139031e3938172818b18a40b79596814b0a640f440598316075402c863b2d7901661fd8058810f166c56792b903de0292041c07700bd014e33a83352d921582021c3970cc5008e043807e803f009ca3f80270322160c011801f099a1b4436e932302b25a9c2c0818908aa1aec9e1861d10020f248b187be803f008c05684550312064401380530d762004357802302b21604a2f801f0b9e010a00fc4550312009c0c885810046056402986af0d762004401876d030e04742c180832d4e055c03f80c50b82171c30e81510a4e066c00f804f018e03d447440c7804e06442c18196818b11540c4802703221604011815900a61abc35d880110061db40c3858300fe18d40628745023a031c07acf8904363eba062c027032216040c4845500a61aec401876d0d5e06c401180c5070e50ba063c1b1018e066c18480a3012e00a2063c0c700fd03160c881490045010e02181788107011c0af404f80de50044b5820c8047009ca3f804f0106009c0c885810312115435d86af100620043b0876d0002031433185c7242e493c2d38171047e008c08e404f8106009c0c8858128be062422a869500a61aec312861d1006200408e87610eda00040d880c502fe008c8e481c301ea013c198843113e9020e013818908aa020ca3c40e982e205d405f4083804e1a5c041404f809e05dc13c4083833a060c07487bb0106009c0c885830b02517c0c4845502a234b42eb819f0ec21db43f78001281e198c293800f003e07020cfc189004e1154a354183804e06442c0818908aa1dcc388880306661acc0a840e98312009c0c8858308aa16040c1808301d21a540d09533074a067c0d1d6f100fd068603f874b09925a12074c189004e06442c0819d010605440d086630d7e009c0c8858108aa1fbc19b833301d20e8c9e385268343009c0c88581031205442c18455030601fc219884500021d8419994fd05da54cc3df8a4709921e5c9f0419f9d36) (ReplayFast.packedGroup 6 0x1c04382802f010a4322069c88b1272070a042c02f0e0e1c1483387490e0a002c017805d00625b1444589391ab2373c19e91b721950176173907b05ce04ac83c402f805e01743a48177001604ac815405d8e9200bc0bb82e705e21c1c38080ef20fe41a4b75805d111624e46e790df21c646dc403833d2b9a4382017c2f1005e3b94178802f001601dc35d8eea80ef0734005402f80160b9c1788749005e01dc766808505e20b9c00586bb1da502160dd858a805f235c445802f00160bc438387010e921b4c377803b010a00fcb7582a92732127c77e837f1cf216a411d89f9038a4c74024810f0c6a18e433c80290d5e1512042c2f11d7a072435d8ec680ef1c1c178806b005e24e46ac92c1067a46dc760803d807e002c17887010e921bbc8db8eff1e0e08ecb75889311be00ec24f85a90c721aec787402f85ce0bc438387010e061d2403b803d005e06bc7748ecf1e125b1492d888b12723564960833d236e3c3203bce8f1d1a3a2c749806b007e5b1444589391ab24b0419e91b71d2900be03b85b100160bc438387010e923aec7738389063e00bc8bc40778b6200f417382f10e0e1bbc01d849f11ae238449c8837051e3ae40358d5925820cf48db8ec080771d24005802f8a5206ec2c3401b80d61302005c2e705e21c1c38287010e923f54069801b01825b144458939037a1d2438282f105ce1c1c7ea80850016006c381818901a61c0406096c5111624e4017889311be05dc7cd86fb035614a40d6804100460472017cedd20ee429c6e78d59038242ca00dc08500161c1c7ea82e705e21c1438087030e921bbc957801b21623b7483b90b51f323f0418f8167065a35ec10c803b216e00bc2d486010c69006e04284b500161c1c7ea87010e061d2436880fb026e441c03b801b1f3d04de04280fb00161c1c178870501a63f5438187492d8a224c46f81ad0da21bbc0178023029a0474294849f25523d142d88dc281f70214005870705e23f543818ef51d220e240dd81ab026e017a042c70705e21c140698fd505ce1c043a4808501f63bc40dd81ab00be1e3477993ef1dad03ee042908121ee5b1444589391b9e43e49f78f6704a21c9487e880721fd02168568eed02ee4332005c23b01f6002c3838fd505e21c1406987490e020304b62888b1272021408e40c1836e42c2042c2e705e21c143a481bd0e920bc438282e7010a07446e7819b236e0cf41638725039e0442005c0fb04761c1c178870501a63f5417387010e921bbc2af8049001618e431a81d326b2181438a816d250203040888161005246641bf840b00ae0aa4296888b067a24e40de95cd03a1002e29486ef0b52002c0e881d51132373c0cd91b7067a356486890a7230e5b120ead19323aa127cb6290b080171bbc76e800b0379074e17380fb05e21c043828b171bee08ec38380d31faa1d2431a861b03a63bc470a81bc83a7403c0db81770f1a434c40390d883a341dc0bb907c839f373c0cd91b7100e0cf46ac90d88337066c85941bd9dba3b8c76581bd038735640e0c33d236d03ee3a481c3255e1c1c178870501a63f5417387010e921b440e085290abe4aa4b5991c51a9e03ec11d86d10dde18e42d481cf06ca165c02f41cfa446224c46f849f1dba41dc7e0832d216d03ee00c804904760a0ca1f9199038e03ec20590311dae0c7c57d41c19b561d2436986d10381070e11d85c90c721adc81c401b8b62086400d412b8d760722033d3a505ce070c033812a839b1d240e4c0270b1504ae013812b0b19070e35d8d4f01190706b5991c52d864f0a0dec1bd1dc63b2c5958ef2837b05dc0cd8dcf20f906ee3818701034e009a0dbd0d102ee3bc20d9cea902ee4072077c0ef1df906c6358808d236d06be83581771d8506b606781ab8e0206a638181a7903e4d8a0d2c11b0d76060a0d0cc1f03aa32ca0cfc17721d506760cb902e833705dc869419583ae1a4422180af2e521f0443b93f1226a26fa07ac7bb01e904160828026830b039c8b981848313435477a81772169040e1f78102830f4d04a19881c830b065c8874181a36e48720becf0b21de05dc8644119a1163dcc89090ef10b23f32089cefd217a01fc887402b8056198a07ecefd217a03be0bb90dc81a73f54ac8803f1db9032e0cb904c8103032c7544077a1ee434484c8fc2806b033c016c01d01a60084013805f02e6044c0698091023203dc07c80dd02fa03f46eb809d006a1dec3c289f701de00d408b86931bae1dec03b802d1106221c43c883b2266357a016c0350d261a6c6eb87d704fe09ec20e81cd24ca04042cd802d1c8a384473792bd010105f60eb8ab910da44d409fd5e10069034e013813e8193166c70c409181c6032203dca5100be01d40b9807b228a115c1298a5129ce04fc18384710122359c3cd8947225e0f1c069413f816e017a02acaaf08e61a7c02a802124a9015602f8aaf00ea015405b411ba03a403c0af902e81db3be40bb90d881c7009c07140cf804e017a034c53d0b89019e2139300808b00dc7ff87df20750106b17801d816e051c093814b008a019c03a80dd003a01a408481e90d36033c0438040819f15b40204067828e0014022812700ce03e408080dd24ca56f420e8877226a377c01a4067828e049c0a580c8805f019c3178147019e049c06e80670c5e18b40a38627005e033c0f480c91052)))) (q (q (ReplayFast.packedGroup 6 0x31400140998132000a027c04f0005014e0298002839351f4001415d82ba000a0e1c9cd000505be0b78002826304c400141c1a886000a046c08d000506f626f80028377290400141b7947a000a0d9c9f3000506be3588002835b265c00141ab93ca000a06fc0df000506a654a8002833f26a400141298252000a0cdd14d000506264ce80028303398400141739c12000a0b6ca9b000504f609e800282cf519c001416387b6000a0b0ce1f0005055635e8002829f4c5c001414d870e000a0a5d40d000504fea3f800282774a2c00141379e5a000a09ad2a7000504be938800282571a5400141278d5e000a091c61d000504463158002821318a400141018c4a000a07dc623000503e6339800281ef18bc00140ef903e000a076c6990005039e411800281c7160c00140dd8b02000a06cc57d0005033e3618002816f1b0400140a18d7e000a048c6bb0005022635c8002810b1ad400140838d66000a03dc679000501d633b800280e719d40014061803e399202fc6970005016609a800280ab53a400140418006065c823903b0d76022201ac51101cd00b602f8eaa80431ccc00ed1c500e60282003d0550f1a4162002c0a30109000e067812f0006007407b4003825e051c003827500060012003c12f01f2008405b4005a9ce00d2001c147025e00140a3812f0006020c0168a9f000e21b489a813f01f1001e0a38083005a2a7c0bd822303ae04bc07c8003a59e00b40038217209e37d4001935c805b038c0168217024605cc0a380f92a6a0154020402d842e051c030805900ea00b4129868529ce45fcaa3814f2dea29cc03d4075ad5a01660a3808304ea20840a38059006a44ac03a405f9ffe08747d64059806a017c030814b089101062099318806b00d4048805f00c2010406e80f901ee016408440d58202207c66a81010cee2b0406a8eb301490356667810108aa27942738c7681a7102400580c1816205543a540b1801645ea013c02716410216026816280ef01ac005847122f6060440a406b80162ac2033c473018d009e14c805e8027036462980d517c9001e00980070d3e2bba009c8ed0069001e9298027024e23b40e280072a6a004a021c15321b500c686180311e0100ae015804280c7431c0cf8f04807b00f4284805d8e5200fe005874a807b13c40589015208e057c811402fa19643c40bb8f0e801700bc3828749007e4af41748701018201740058111100e1e3401e40578366403a01ec19b1de5002e01787030e0a1d2401f92bd05d2062400587dd007900fe02e8707005e3f5400587050e021c0c3a486d100ae427c8589107210600fc9d6888b1272019c26692a91de23da49768063100e414a033c00b005e1c0402b909f0e06441c3838fd50e0a42c401f93ad111624e484190d100d63564960806680c7018c77990a125da442c6a790f880af1bbc38187010e0a002c01787071faa0c7c02b888b12721b443a482f3099a017403b83410f1a434c6ac908480ef46dc403833d1fd2356486b90950fba435202bc057054a5adc848405d8e0e00bc7ea800b0e0a1c0438187490da2017417984cd221242e484390d900ae222c3c6893903864432033c33d236e441202ec02f0e0a1d2417492bd01da42e202bc03f0496097c9d6831f220d00f6848909502ee3b6201dc78d21e2423483990cb2d0e3dda019c78d223100be3818701005e069c067401584660054910403182ee438a017c1470e921c040d4858a80171c04178803d00ae002c0a68eae801700f4017833f001500be380805705ce3fba005c7030e02015c82880310dde1d2438187010e0e0bc40178057276200ec01e805d0066002c24f88d712720944392808480171d24380800b005e00c402b96b327621b448e28db70da616a42d880671f8e3dec11d89f9287e18e41cf83db021e3b22033c0310b6216a437787490e061c0438382f1005e015c9d8803b00161b448e2805d01a601dc8378f931a9e019c11d89f9287e414c200839f078a2c145648c6a81a7222c49c813b010b414c6a7903c80ef00cc377848a80bb3afc74e8f091dfa00fc6a79053027622648c991d50916127a02bc03d006200bc17382f10e0e015c03b8e9f1d425bac89f805c80ef015c01e800b005e4e9417887070e92053403b8fe31b2a1aec2c2805f02b65acc2a08551278501de01880572dd6222c49c803d005e002c173805d1fee1aec03b405d8da21b5412888550e4a0edc44a803680af00f401882e70e0e015c7eb8feb2dd6222c3c6893901a640fa02bc05705e23c0202bc70720e200f401882e7029a422419f96eb063e223c4548366807b002c01793a51eaa002c0178057274a0b9c01e8f4a80af4e943808f58807b1e340178749276200f4018800b274a1c1c38087031a9e019c8db8f631e8e3dd418f86fe807b00c4005802f274a0b9c17887070e021c0c3a486d11d0239fc7428e872dd6222c449893911be471401d80570df64b0473d803d00ce3a0a018c00b005e4e943828f4f010a017417387070e0a1c0480a8fd31fce00c4b62878d1116405c49c80d3900e0d1c128408585e21c14752405d8e0a406a017c05d0e0a00bc806405d8e0a0bc4017805d010a1d24005812b1dbd017602e802f0e0a1c0480a405d8e9202143828707001600bc02e80770d764194018878d2d8a034c85f4085805e0bc43828ee12156) (q (ReplayFast.packedGroup 6 0x4440208e010079010605990390076049c08883dd01fe46dc91a403da46a03fa01dc0b100ba06ba01cc05f016d00d602b81df010100ce080812b1c0e12a4018c107010d00be02f80a0805703640624021820a2a9200fc06d01790076091806e8033341c56d4011802200da00bc18f02f205a2008c32b1f71001600080050961003e0008054801b00042c34007820204440b084cb0da20382000c00700620374071800d0002177c00e80a909e2018409184fa8003000407180dd001a350c68e8040800303bc0078011002e00cc03e80e3000e018c00682f10092025c051803f0db6049c08880010296055c07c80dd003208340b5804e803300fc39786d10182046200bc0dd01c6018401f80e301fd004600780070296003406e803d00c2007c3a992e70daa06c43ec8007001a055c4c18618801f00340ab80110192003a008c761000e16a40188147019e3d0c7b890c701720c8c29780390dee214c072400f801a055c0718019007e0bbc397803a801b00c4071815b002e003400881a30122003c3c6802e801f038c06e800d0062056c00881a3001e00fc030809102f9003e018815b0022003400780348023001c01880dd01c600740548dc90db63494026400f801a01dc003400d802e0034382870b09f60244031400d802e00c40ad800701ba038c02884af001e004400684eb00b20134010802a80b33494a8486db00b2024401f806380e2006404a4059ad36450c27d402b81ba02fc00380f9016a083407680ef0141008607c8127248d005e071805d004200c40ad80dd01c600ac1a882f723ae005c386801e80570084018815b01ba038c8db801f002e475c25796c1001a027c032401781c600d406780910055001e071801700ba001c06e806101c600fc00b4007800e024402c903c806700cc88b402b80c63c0c862817721c9005e00b80ef2099005e07180dd002e12ac06780ef00c2007c00e878f0055007e06e801f0125033e07180cf0f2200f4089809100420642067c791012a024427d40958f1e4482038c019223900ae865815f21e100663c8878d223d005e36986d100be005c04a81b11036109c03a81ca802f005c0488018802f005c04280198042034200bc0e3236e033c09980dd002e47e40d8801908e2017c36a803101be03440ad8071086a10ac21c802b0bf2169a06fd2bd26820d4c21c8606819f038c02e92ef01a2024406780fe81a3033c071805d0305033e07180de8193038c02e40218062038c010409f81da0bdc17e82dd2369007601880e3003901de01880e3024602a40488190809b04ac064404982ae0342018c0e30092049c0268159025601dcb598083006101de0248083024e01da03fceab207601fc808404980920214044804d02b2038c04f81df0061027e042808900ef01340ac80e31e02444c03f90c28093038c024810f0db604fc048803f009a05640718053a09a033c75b4049809204b40718053012201da029c0e3007e1ca4396804d02b203f43c690df00a642fa024c0f10cbe01340ac80e30092024404f93c302b9018e3c88062809304d409680f1009a05640718113006a01249a080598f1a40fa024c0e3009a056401a92bd01ba03a402c859b0c1202fc02481c7005a02fc1d082f6826b03c409f804d02b2038c04881350dba05840c8413582020444048804d02b2038c2d3801909960642096c12d01ba0184071803e825b038c06e8061009a056409684c9013d04b607180ef014203c432f804d02b2058c04f40f18cc636bc33180911b8d033e03f901a809b0374071893f27aa475c02691550da603e408780f1024e16fc3318253085a10e406789d081e34ef407180dd01e201340ac81850f224ef481d40f1927e1b4c08786d122aa475c9ea91c5149a04ac0a5859b03a2094c2168439019f0cccb5140b5822204fa053c0751005013e1198663258605d402789a102590256048813e80df04ac07c80b480a705dc77f4045805212d4080812b00e606dc022859b1b8a267c083816c808b014c073804480a7040405681e1019d011608080ad008a0ba40ca81d5007e01bc0f781f502de1ca4053858700a602740a040458202011401484b50305014e07883570a59011601484b50256040405680470922521c03981550142025429e8045026a5bb4172880700a6202c7ca8145a26e14b209ac101008e45040908940820f04ac579860b03b90116248807302020732014c12b0202011403980a101ce00a2022c0450166029c08084af095a041c0bf4029825604040568f95014e026c02280b309d204d40908491290e12c436884cd00e6055404a853d0a8a00a40a080a1278a051440383512dda0bd2014c02901e2123c2964135826a052c2cd85870a7a06ea0a2c1450f1e1e34872404583c602cc0f294070202079c05984cd008a170c207953283cf02cc080812b0b3625bc1158ab283cb078c05981010305078e00580b302021d2c39690a90166002c3a5872d01621ca4080819504560ba417882ef20fe425c8348f9d21be4384494913f077907860e080730b0d077e396803e83bb01cc12c916c8097049447988fd226a21fc02541d5825600fc0588e3483a704acb304195807e02c44c0417f933e166c115817e8007065400141a7834e000a0e8d6e9000506c60d88002834b069400141cfad9a000a0bfc17f00050736b7d8002818b) (ReplayFast.packedGroup 6 0x30a005c0ef156a000c56080270199000e00080150026019412d80ef00ee000c04080a500161d84006844318363064042805717f1003600080ef002a0204052801300ca01043d2801e801703bc0d380a70f4a10f4020400384b6005403b80ef0062010c001800b02123d02005c0ef036601d4061400384b60062000c0ef007651540778075001600340009039005e020406c80fb199e003c0018064801f01d4005800d0002311c017808101f6021a006c0ef005200e408e400180160004025878d00160004022869300c6510420a890911120132005d455001a002c01094c1004a09d400b820f001e03bc7dc401788da070a007c1d70809002e0cd8025001606a408e400ba98201ec13a800b025204ec03e8471002d002e00080450036539c012825300f609d4028805900e211c40e3805300d6003c38a8079005600b400592fd0aa601fa005c715013a11c41298173005a074c30b92fd100e266c00584fa8023085c008401b81de3d82000d4550002004e009801581de00ea000c00104ea005410b8bdb08ae004607781ad00210056000801500522d0a00ac0251709004e07d813e801303bc03781b900110006a2a8029002a020c12d801b00aa0364009800100ca03ec7924001802a015406c811d04b6020c009801b009e3c9408480008037020c12d801500ee010a00ac13f0076024400a85e1033a077c02e803f203a1cbc7f4834100350056048801500c902260488f86810f03540278064810709d422a945500d303bc0d5805100d23d82039c0ef007100562f0800504ea2e140119709002a3aa201cc0730076036401c4061821204f202bc08311fa035443f8480801b0184006401f80ae003200ec01d0019003e007801e808f003c0234015801e0052025c04b0019021606b800c8027004c006406b801e02f202fc05f00d5008e011800c81070494006408180be04c203fc00f02a101f60ec800c80e3003cb1b4069822a0032032c00f03d1018e4fb800c80b7003cb4a4059801e48f2026cddf0019011608b800c8087003c086402786ca0032008c00f041e022c7dc400da8aa003c02d80ef164a0164007805b164a066c007805b164a03bc5918011004e019400c810d027e04240068f3a804f003c56d8aeb001e016c59280f516260044013872313ae2bec0a68b1a806f017c22a859b024601d4077807100de1b7405d908e806311cc0de402b81f6005e02f819700d600c482640118022005c015805f08da01ac0cb920b207600c6048902e8057026400bc05f001e09c40088017005611b4591819f00be065c0358187008500ae00782710022005c2368b230062017c084819700d6061c0a9803d1c561524867401780be06043ea96ad01ce118403981cd029e0364264806b2bb600f4216804c8023004402f88308023003c022827100c62bac58d845d0022083c56381db19da2214438919102163c7467e87cb02f62c947d68227006e00ac6a780b1002d018e0078b1b00222b1c1fc8473008a09c40ed80ef018e23b47dc8b130826089456d818b1f2d011609f800f024600c2008c05f001e01cc0088aeb08e6018c7ca913b01b209c4433806b023e2c8a008c00f163601f406c8081002200c602d8b248023017c06c8197008a00140188195002236cc034807e8103003c591827102a60524592800f01ea275c589407d800a059a03bc0d900a901c6077876280df048c232406d804a44ba004c0ef0011019603a8eb2802300441204063800a04ba012c00f2a0258bc0124019801e050c00c802680c30d940668455035604e202cc14b03d1015e00780ef0312072422a810d02863cc2029c07b12b101460078140803b003c2cd8123042e008c0cb801d03aa3bea027c69103ae0634337808f082a0104b5f87dd015d006e70d801a809b14f40428127000a15240758662807700ec39f80ca807700ec826404980be198a023c0472aed01064ef8214807b060c08d809101fd00d60c98199166d00ce2cc81a080030004019803516020d8458780e7088a04da01ac0330002043406d80e71e6100ce6678c4b0e463352014c13f000b03bc002400781de00ea002c005006603dc01480f70075001600280f72d95001600380f703be002c05880330222001401d80910081001600080050069001e01980f7007a0244024805301ee001a024c03d012200cc07b802980523ada01ec0f7033900ce119803c806300cc0da812b006100a68268179205500460598011096a00a49914011802200f405692cf2c5e012404180890b0e01140f4804f01e606944038d1d0a9a36bc026824305d60b9419a880b0289013e05680490b0e0114b1781e9007a02c4079404d8a7a198c03494c4809340b401ec0f7015a04049918011012200f408d80b1008358bc08081bf03d100f608080f7015a0044048823d02224ad40b28fab26460484b1781e9206200f401b88071af100f62f4854e802302cc81c8011007a0104024804d0222049c0289235009e3802028c03d01624c8c07f404f936e572ca6181dc809b0104039802e809302340084041a07202b42c34011815a004401ec1010052070425a8de6802302cc01e8409020600f405980d3002210241218183267e250201ec0112c5e07a404d80b300be028407c8073092200f405583ef030500f60d792ef01e5004605981cf2c5e07a400880b30076))) (q (ReplayFast.packedGroup 2 0x12401b8008801b00040018ba108ae0042003c00100062e840058d51180e0fec0cb801d08ae085c0d68007082600cc1078fbc8017002c228806700d1002e0008003042e0034052800b038a2e7401a8f8501123e42005c00b04a601d410b917f29ce01b498e805b02e234ac2938048801b0954005807501de) (q (ReplayFast.packedGroup 1 0x65c77d8eef01223c12003c47300be011c6f4803d23e20fbc6ea4003803a002a000c001001603bc0308006800300040018ba104a6002c07c800d0b36) (ReplayFast.packedGroup 0 0x9f800500e60474a2a80ef001602040008473042e008c02f8003000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41436 : (runProg 6 (evenMask 217) (s41436,get4 s41436 0) p41436).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1.H1 := by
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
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
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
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
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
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
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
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
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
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
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1478 := (m.upC 28 0 [24, 12] (by decide))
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
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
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
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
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
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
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
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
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
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3898 := (m.poolC true [11] [16, 32] 0 1 (by decide))
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4141 := (m.poolC true [13, 26] [16] 0 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4145 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [14, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4425 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [12, 60] 1 0 (by decide))
  have Z5899 := (m.poolC false [17] [12, 60] 1 0 (by decide))
  have Z5903 := (m.poolC false [18] [12, 60] 1 0 (by decide))
  have Z5923 := (m.poolC false [39] [12, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5939 := (m.poolC false [54] [12, 60] 1 0 (by decide))
  have Z5947 := (m.poolC false [58] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [60] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 18] [60] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 27] [60] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [60] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6111 := (m.poolC false [6, 15] [60] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 39] [60] 0 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6291 := (m.poolC false [10, 63] [60] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6295 := (m.poolC false [15, 17] [60] 0 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6299 := (m.poolC false [15, 18] [60] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6307 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6315 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6317 := (m.poolC false [15, 39] [12] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [60] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6323 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6327 := (m.poolC false [15, 51] [60] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6331 := (m.poolC false [15, 53] [60] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6339 := (m.poolC false [15, 57] [60] 0 0 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6439 := (m.poolC false [18, 57] [60] 0 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6495 := (m.poolC false [27, 33] [60] 0 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6499 := (m.poolC false [27, 34] [60] 0 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 51] [60] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 57] [60] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 58] [60] 0 0 (by decide))
  have Z6565 := (m.poolC false [33, 63] [12] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [60] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 51] [60] 0 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 57] [60] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6603 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6635 := (m.poolC false [43, 53] [60] 0 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6642 := (m.poolC false [43, 57] [12] 1 0 (by decide))
  have Z6643 := (m.poolC false [43, 57] [60] 0 0 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6659 := (m.poolC false [51, 54] [60] 0 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6702 := (m.poolC false [57, 58] [12] 1 0 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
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
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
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
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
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
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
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
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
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
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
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
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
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
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h16 h24 h32 h40 h44 h56 h60 h64 h80 h84 h103 h120 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u88 := (R u24 Z1201 24)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u62 := (R u126 Z3158 126)
  have u63 := (R u127 Z3211 127)
  have good : Claims4 f s41436 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u126 (R Z3207 u125 125) 126),(R (R Z7438 u16 16) u80 80),(R u1 Z3 1)⟩,⟨Z554,Z4196,Z554,Z554⟩,⟨(R u84 Z1441 84),(R Z5227 u103 103),(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨Z2223,(R Z6530 u64 64),Z2223,Z2223⟩⟩,⟨⟨Z139,Z3460,(R (R Z7605 u40 40) u44 44),Z139⟩,⟨Z750,(R (R Z4524 u32 32) u103 103),Z750,Z750⟩,⟨Z1659,(R Z5560 u103 103),Z1659,Z1659⟩,⟨(R u126 (R u109 Z2363 109) 126),Z6735,(R u126 (R u109 Z2363 109) 126),(R u126 (R u109 Z2363 109) 126)⟩⟩,⟨⟨Z291,Z3682,(R Z7803 u40 40),Z291⟩,⟨(R u29 Z1044 29),Z4806,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1859,Z5974,Z1859,Z1859⟩,⟨(R u113 Z2549 113),(R (R Z6868 u44 44) u64 64),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z463,Z3996,Z463,Z463⟩,⟨Z1309,(R Z5002 u32 32),Z1309,Z1309⟩,⟨Z2071,(R (R Z6234 u16 16) u80 80),Z2071,Z2071⟩,⟨(R u56 Z2793 56),(R (R Z7192 u16 16) u80 80),(R u56 Z2793 56),(R u56 Z2793 56)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u127 (R u126 Z3294 126) 127),(R (R Z7455 u16 16) u80 80),(R u65 Z29 65)⟩,⟨(R (R Z587 u16 16) u44 44),Z4314,(R (R Z587 u16 16) u44 44),(R (R Z587 u16 16) u44 44)⟩,⟨(R u29 Z1476 29),(R Z5263 u32 32),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨Z2272,(R Z6567 u64 64),Z2272,Z2272⟩⟩,⟨⟨Z178,Z3506,(R Z7708 u40 40),Z178⟩,⟨Z901,Z4596,Z901,Z901⟩,⟨Z1749,Z5620,Z1749,Z1749⟩,⟨Z2435,(R (R Z6780 u16 16) u80 80),Z2435,Z2435⟩⟩,⟨⟨Z317,Z3733,(R Z7845 u64 64),Z317⟩,⟨(R u24 Z1109 24),(R Z4850 u32 32),(R u24 Z1109 24),(R u24 Z1109 24)⟩,⟨(R u45 Z1886 45),(R Z6026 u64 64),(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨(R u49 Z2588 49),(R (R Z6937 u16 16) u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z486,Z4071,Z486,Z486⟩,⟨Z1347,(R Z5062 u32 32),Z1347,Z1347⟩,⟨(R u109 Z2121 109),(R (R Z6310 u16 16) u80 80),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u113 Z2939 113),(R (R Z7271 u40 40) u64 64),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3351,(R (R (R Z7471 u16 16) u44 44) u80 80),(R u65 Z62 65)⟩,⟨(R Z613 u80 80),(R Z4378 u32 32),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u29 Z1506 29),(R Z5443 u32 32),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2302 45),(R Z6606 u40 40),(R u45 Z2302 45),(R u45 Z2302 45)⟩⟩,⟨⟨(R u65 Z227 65),Z3578,(R Z7751 u44 44),(R u65 Z227 65)⟩,⟨Z936,Z4737,Z936,Z936⟩,⟨Z1791,Z5693,Z1791,Z1791⟩,⟨(R Z2485 u80 80),Z6802,(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨(R Z350 u103 103),Z3801,(R Z350 u103 103),(R Z350 u103 103)⟩,⟨(R u24 Z1155 24),Z4912,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z1954,Z6090,Z1954,Z1954⟩,⟨(R u60 (R u56 Z2633 56) 60),(R (R Z7021 u44 44) u64 64),(R u60 (R u56 Z2633 56) 60),(R u60 (R u56 Z2633 56) 60)⟩⟩,⟨⟨Z506,Z4103,Z506,Z506⟩,⟨Z1374,Z5109,Z1374,Z1374⟩,⟨Z2165,(R (R Z6341 u16 16) u80 80),Z2165,Z2165⟩,⟨Z2999,(R Z7354 u40 40),Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3413,Z7499,(R u1 Z99 1)⟩,⟨(R Z694 u16 16),(R Z4469 u32 32),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1580 93),(R Z5510 u32 32),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 Z2326 109),(R Z6670 u64 64),(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z267,Z3641,(R Z7780 u44 44),Z267⟩,⟨(R u84 Z1018 84),Z4761,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R (R Z1843 u40 40) u44 44),(R Z5790 u103 103),(R (R Z1843 u40 40) u44 44),(R (R Z1843 u40 40) u44 44)⟩,⟨(R u113 Z2514 113),(R Z6847 u64 64),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R (R Z404 u80 80) u88 88),Z3863,(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨(R u56 (R u24 Z1205 24) 56),Z4960,(R u56 (R u24 Z1205 24) 56),(R u56 (R u24 Z1205 24) 56)⟩,⟨Z1974,Z6150,Z1974,Z1974⟩,⟨Z2734,(R (R (R Z7081 u16 16) u64 64) u80 80),Z2734,Z2734⟩⟩,⟨⟨Z528,(R Z4147 u32 32),Z528,Z528⟩,⟨Z1401,(R Z5143 u32 32),Z1401,Z1401⟩,⟨Z2189,(R Z6422 u44 44),Z2189,Z2189⟩,⟨(R u60 Z3067 60),(R (R Z7409 u16 16) u80 80),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u127 Z3243 127),(R (R Z7442 u16 16) u80 80),(R u1 Z16 1)⟩,⟨Z558,Z4208,Z558,Z558⟩,⟨(R u84 Z1447 84),Z5238,(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨Z2230,(R Z6542 u44 44),Z2230,Z2230⟩⟩,⟨⟨(R Z162 u20 20),Z3467,(R (R Z7617 u44 44) u64 64),(R Z162 u20 20)⟩,⟨(R Z773 u80 80),(R Z4528 u32 32),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5589,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u45 Z2383 45),(R (R Z6749 u16 16) u80 80),(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨Z295,Z3688,(R (R Z7811 u40 40) u64 64),Z295⟩,⟨(R u93 Z1076 93),Z4816,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1863,Z5987,Z1863,Z1863⟩,⟨(R u113 Z2553 113),Z6875,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z470,(R Z4007 u32 32),Z470,Z470⟩,⟨Z1327,(R Z5006 u32 32),Z1327,Z1327⟩,⟨(R (R Z2080 u103 103) u120 120),Z6258,(R (R Z2080 u103 103) u120 120),(R (R Z2080 u103 103) u120 120)⟩,⟨(R (R Z2836 u103 103) u120 120),(R (R Z7196 u16 16) u80 80),(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3318,(R (R Z7459 u16 16) u80 80),(R u65 Z34 65)⟩,⟨(R (R Z591 u16 16) u44 44),(R Z4325 u32 32),(R (R Z591 u16 16) u44 44),(R (R Z591 u16 16) u44 44)⟩,⟨(R u93 Z1485 93),(R Z5286 u103 103),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2279,(R Z6575 u44 44),Z2279,Z2279⟩⟩,⟨⟨Z182,Z3547,(R Z7734 u44 44),Z182⟩,⟨(R Z907 u20 20),(R Z4624 u103 103),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1756,Z5638,Z1756,Z1756⟩,⟨(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R (R Z6785 u16 16) u40 40) u80 80),(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R (R Z2459 u16 16) u40 40) u64 64)⟩⟩,⟨⟨Z321,Z3756,Z321,Z321⟩,⟨Z1128,(R Z4854 u32 32),Z1128,Z1128⟩,⟨Z1924,(R (R Z6042 u16 16) u80 80),Z1924,Z1924⟩,⟨(R u113 Z2602 113),(R (R Z6941 u16 16) u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z492,(R Z4078 u32 32),Z492,Z492⟩,⟨Z1353,Z5067,Z1353,Z1353⟩,⟨Z2136,(R (R (R Z6317 u16 16) u40 40) u80 80),Z2136,Z2136⟩,⟨(R u60 Z2950 60),(R (R Z7298 u16 16) u80 80),(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3357,(R (R Z7475 u16 16) u80 80),(R u65 Z66 65)⟩,⟨(R Z617 u80 80),Z4388,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u93 Z1529 93),(R (R Z5456 u32 32) u103 103),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u45 Z2308 45),(R Z6630 u44 44),(R u45 Z2308 45),(R u45 Z2308 45)⟩⟩,⟨⟨Z244,Z3589,(R Z7762 u64 64),Z244⟩,⟨(R Z960 u20 20),Z4741,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R Z1812 u103 103),(R Z5711 u32 32),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u49 Z2492 49),Z6809,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z354,Z3826,Z354,Z354⟩,⟨Z1174,Z4916,Z1174,Z1174⟩,⟨Z1961,Z6106,Z1961,Z1961⟩,⟨(R u84 Z2670 84),(R (R Z7068 u16 16) u80 80),(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨Z510,Z4124,Z510,Z510⟩,⟨Z1382,Z5118,Z1382,Z1382⟩,⟨Z2175,Z6350,Z2175,Z2175⟩,⟨(R u60 Z3008 60),(R Z7381 u44 44),(R u60 Z3008 60),(R u60 Z3008 60)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3427,(R Z7532 u44 44),(R u1 Z103 1)⟩,⟨Z715,Z4487,Z715,Z715⟩,⟨(R u93 Z1590 93),(R Z5521 u32 32),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u45 Z2331 45),(R Z6686 u64 64),(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z276,Z3649,Z7785,Z276⟩,⟨(R u84 Z1025 84),Z4771,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1847,Z5879,Z1847,Z1847⟩,⟨(R u113 Z2518 113),Z6853,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u1 Z420 1),Z3875,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1254,(R Z4968 u32 32),Z1254,Z1254⟩,⟨Z1990,(R Z6166 u64 64),Z1990,Z1990⟩,⟨(R Z2759 u62 62),(R Z7147 u40 40),(R Z2759 u62 62),(R Z2759 u62 62)⟩⟩,⟨⟨Z536,Z4156,Z536,Z536⟩,⟨Z1408,Z5159,Z1408,Z1408⟩,⟨Z2209,Z6438,Z2209,Z2209⟩,⟨(R (R u60 (R Z3078 u44 44) 60) u64 64),(R (R (R Z7415 u16 16) u40 40) u80 80),(R (R u60 (R Z3078 u44 44) 60) u64 64),(R (R u60 (R Z3078 u44 44) 60) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u127 Z3247 127),(R (R (R Z7446 u16 16) u44 44) u80 80),(R u65 Z21 65)⟩,⟨Z562,(R Z4212 u32 32),Z562,Z562⟩,⟨(R u84 Z1456 84),(R Z5247 u32 32),(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨Z2236,Z6550,Z2236,Z2236⟩⟩,⟨⟨(R Z166 u20 20),Z3493,(R Z7689 u40 40),(R Z166 u20 20)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z4532 u32 32),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5599 u32 32),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u45 Z2395 45),(R Z6756 u40 40),(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨Z299,Z3712,(R Z7819 u44 44),Z299⟩,⟨Z1091,Z4820,Z1091,Z1091⟩,⟨Z1868,(R Z5999 u40 40),Z1868,Z1868⟩,⟨(R u113 Z2557 113),(R (R Z6886 u16 16) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z474,Z4031,Z474,Z474⟩,⟨Z1333,(R Z5030 u103 103),Z1333,Z1333⟩,⟨(R u45 Z2084 45),Z6278,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u56 (R u24 Z2853 24) 56),(R (R (R Z7201 u16 16) u64 64) u80 80),(R u56 (R u24 Z2853 24) 56),(R u56 (R u24 Z2853 24) 56)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3323,(R (R (R Z7463 u16 16) u40 40) u80 80),(R u1 Z38 1)⟩,⟨Z599,Z4332,Z599,Z599⟩,⟨(R u93 Z1490 93),Z5418,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R Z2289 u124 124),Z6586,(R Z2289 u124 124),(R Z2289 u124 124)⟩⟩,⟨⟨(R u84 Z186 84),Z3564,(R Z7743 u40 40),(R u84 Z186 84)⟩,⟨(R u84 Z922 84),Z4651,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1762,(R Z5656 u32 32),Z1762,Z1762⟩,⟨Z2467,(R (R Z6789 u16 16) u80 80),Z2467,Z2467⟩⟩,⟨⟨Z331,Z3761,Z331,Z331⟩,⟨(R Z1142 u88 88),(R Z4877 u103 103),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R Z1945 u40 40),Z6058,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u113 Z2612 113),(R (R (R Z6945 u16 16) u64 64) u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z498,Z4087,Z498,Z498⟩,⟨Z1357,Z5093,Z1357,Z1357⟩,⟨Z2156,(R (R (R Z6323 u16 16) u44 44) u80 80),Z2156,Z2156⟩,⟨(R u126 Z2978 126),(R (R Z7302 u16 16) u80 80),(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3373,(R (R Z7480 u16 16) u80 80),(R u65 Z70 65)⟩,⟨(R u45 (R u29 Z637 29) 45),Z4404,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u126 (R u93 Z1533 93) 126),Z5464,(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,⟨(R u109 Z2314 109),(R Z6643 u44 44),(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨Z256,Z3596,(R Z7771 u40 40),Z256⟩,⟨(R u84 Z970 84),Z4751,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R Z1817 u103 103),(R Z5719 u32 32),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2506 113),Z6816,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R (R Z375 u16 16) u40 40),Z3840,(R (R Z375 u16 16) u40 40),(R (R Z375 u16 16) u40 40)⟩,⟨Z1193,Z4928,Z1193,Z1193⟩,⟨Z1965,Z6118,Z1965,Z1965⟩,⟨Z2705,(R (R Z7073 u16 16) u80 80),Z2705,Z2705⟩⟩,⟨⟨Z516,Z4136,Z516,Z516⟩,⟨Z1388,(R Z5130 u103 103),Z1388,Z1388⟩,⟨Z2180,(R Z6374 u44 44),Z2180,Z2180⟩,⟨(R u127 Z3038 127),(R (R Z7400 u16 16) u80 80),(R u127 Z3038 127),(R u127 Z3038 127)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3434,(R (R Z7551 u44 44) u64 64),(R u65 Z117 65)⟩,⟨(R Z721 u80 80),(R Z4515 u32 32),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u127 (R u93 Z1594 93) 127),(R Z5532 u32 32),(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,⟨(R u45 Z2338 45),Z6702,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z283,Z3656,(R Z7793 u64 64),Z283⟩,⟨(R u84 Z1035 84),(R Z4776 u103 103),(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z1851,Z5935,Z1851,Z1851⟩,⟨(R u49 Z2524 49),(R Z6858 u40 40),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u65 Z441 65),(R Z3930 u32 32),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u93 Z1281 93),(R Z4980 u32 32),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R Z1998 u40 40),Z6190,(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R u126 Z2777 126),(R Z7162 u64 64),(R u126 Z2777 126),(R u126 Z2777 126)⟩⟩,⟨⟨Z543,Z4163,Z543,Z543⟩,⟨Z1412,Z5173,Z1412,Z1412⟩,⟨(R Z2213 u44 44),Z6494,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨(R u126 Z3196 126),(R (R Z7419 u16 16) u80 80),(R u126 Z3196 126),(R u126 Z3196 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u127 (R Z3260 u125 125) 127),(R (R Z7451 u16 16) u80 80),(R u65 Z25 65)⟩,⟨Z567,Z4227,Z567,Z567⟩,⟨(R u29 Z1470 29),(R Z5259 u32 32),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2240,Z6562,Z2240,Z2240⟩⟩,⟨⟨Z174,Z3500,Z7699,Z174⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z4536 u32 32),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1734,(R Z5603 u32 32),Z1734,Z1734⟩,⟨(R u109 Z2412 109),Z6766,(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨Z310,Z3719,(R (R Z7829 u44 44) u64 64),Z310⟩,⟨Z1101,Z4832,Z1101,Z1101⟩,⟨(R u45 Z1873 45),Z6010,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u49 Z2578 49),(R (R Z6932 u16 16) u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z478,Z4055,Z478,Z478⟩,⟨Z1341,Z5042,Z1341,Z1341⟩,⟨(R u45 Z2096 45),(R (R Z6298 u16 16) u80 80),(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨(R u113 Z2927 113),(R Z7249 u40 40),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3333,(R (R (R (R Z7467 u16 16) u40 40) u64 64) u80 80),(R u1 Z42 1)⟩,⟨Z606,Z4343,Z606,Z606⟩,⟨(R u93 Z1496 93),(R Z5432 u32 32),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R Z2294 u124 124),(R Z6598 u64 64),(R Z2294 u124 124),(R Z2294 u124 124)⟩⟩,⟨⟨(R u1 Z195 1),Z3570,(R (R Z7747 u40 40) u64 64),(R u1 Z195 1)⟩,⟨Z926,Z4676,Z926,Z926⟩,⟨Z1773,Z5673,Z1773,Z1773⟩,⟨Z2475,Z6793,Z2475,Z2475⟩⟩,⟨⟨Z343,Z3765,Z343,Z343⟩,⟨Z1146,Z4906,Z1146,Z1146⟩,⟨Z1949,(R Z6074 u44 44),Z1949,Z1949⟩,⟨(R u113 Z2616 113),(R Z6994 u44 44),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z502,Z4095,Z502,Z502⟩,⟨Z1363,Z5102,Z1363,Z1363⟩,⟨(R Z2160 u44 44),(R (R Z6331 u16 16) u80 80),(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨(R u126 Z2990 126),(R (R (R Z7306 u16 16) u64 64) u80 80),(R u126 Z2990 126),(R u126 Z2990 126)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3385,(R (R (R Z7485 u16 16) u64 64) u80 80),(R u1 Z89 1)⟩,⟨(R u109 (R u93 Z664 93) 109),(R Z4428 u32 32),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1553,(R Z5483 u103 103),Z1553,Z1553⟩,⟨(R u109 Z2319 109),Z6658,(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨Z263,Z3633,(R (R Z7775 u40 40) u64 64),Z263⟩,⟨Z980,Z4756,Z980,Z980⟩,⟨Z1828,(R (R Z5727 u32 32) u103 103),Z1828,Z1828⟩,⟨(R u113 Z2510 113),(R Z6831 u40 40),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z392,Z3856,Z392,Z392⟩,⟨(R Z1198 u88 88),Z4954,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z1969,(R Z6138 u40 40),Z1969,Z1969⟩,⟨(R u113 Z2719 113),(R (R Z7077 u16 16) u80 80),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z521,Z4141,Z521,Z521⟩,⟨Z1393,(R Z5139 u32 32),Z1393,Z1393⟩,⟨Z2185,(R Z6398 u64 64),Z2185,Z2185⟩,⟨(R Z3049 u124 124),(R (R Z7405 u16 16) u80 80),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3452,(R Z7590 u44 44),(R u65 Z127 65)⟩,⟨(R Z745 u16 16),(R Z4519 u32 32),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R Z1655 u80 80),(R Z5536 u32 32),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u109 Z2359 109),Z6726,(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨Z287,Z3675,(R (R Z7799 u40 40) u44 44),Z287⟩,⟨(R u84 Z1039 84),Z4801,(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨Z1855,Z5958,Z1855,Z1855⟩,⟨(R u49 Z2529 49),(R (R Z6862 u40 40) u64 64),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z455,Z3980,Z455,Z455⟩,⟨(R u93 Z1293 93),Z4993,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R Z2002 u40 40),(R Z6206 u44 44),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R Z2783 u120 120),(R (R Z7173 u16 16) u80 80),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z547,Z4168,Z547,Z547⟩,⟨(R u60 Z1423 60),(R Z5211 u32 32),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨Z2218,(R Z6502 u40 40),Z2218,Z2218⟩,⟨(R u126 Z3202 126),(R (R Z7434 u16 16) u80 80),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u126 (R Z3208 u125 125) 126),(R (R Z7439 u16 16) u80 80),(R u1 Z4 1)⟩,⟨Z555,Z4198,Z555,Z555⟩,⟨Z1442,Z5230,Z1442,Z1442⟩,⟨Z2224,Z6534,Z2224,Z2224⟩⟩,⟨⟨Z141,Z3462,(R Z7607 u40 40),Z141⟩,⟨Z767,(R Z4525 u32 32),Z767,Z767⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5561 u103 103),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u109 Z2364 109),(R Z6741 u44 44),(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨Z292,Z3683,(R Z7804 u40 40),Z292⟩,⟨(R u29 Z1051 29),Z4807,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1860,Z5978,Z1860,Z1860⟩,⟨(R u113 Z2550 113),Z6869,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z465,Z4000,Z465,Z465⟩,⟨Z1321,(R Z5003 u32 32),Z1321,Z1321⟩,⟨Z2074,Z6238,Z2074,Z2074⟩,⟨(R u56 Z2797 56),(R (R Z7193 u16 16) u80 80),(R u56 Z2797 56),(R u56 Z2797 56)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u127 Z3300 127),(R (R Z7456 u16 16) u80 80),(R u65 Z30 65)⟩,⟨(R (R Z588 u16 16) u44 44),Z4316,(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,⟨(R u29 Z1478 29),(R Z5277 u103 103),(R u29 Z1478 29),(R u29 Z1478 29)⟩,⟨Z2273,(R Z6570 u40 40),Z2273,Z2273⟩⟩,⟨⟨(R u84 Z179 84),Z3534,(R (R Z7711 u40 40) u64 64),(R u84 Z179 84)⟩,⟨(R Z904 u20 20),Z4599,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨Z1751,(R Z5626 u103 103),Z1751,Z1751⟩,⟨(R (R (R Z2456 u40 40) u44 44) u64 64),(R (R Z6782 u16 16) u80 80),(R (R (R Z2456 u40 40) u44 44) u64 64),(R (R (R Z2456 u40 40) u44 44) u64 64)⟩⟩,⟨⟨Z318,Z3735,Z318,Z318⟩,⟨(R u24 Z1111 24),(R (R Z4851 u32 32) u103 103),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R u109 Z1905 109),Z6030,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u49 Z2589 49),(R (R (R Z6938 u16 16) u40 40) u80 80),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z488,Z4075,Z488,Z488⟩,⟨Z1348,Z5064,Z1348,Z1348⟩,⟨(R u109 Z2122 109),(R (R Z6311 u16 16) u80 80),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R Z2942 u125 125),(R (R Z7277 u44 44) u64 64),(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3352,(R (R (R Z7472 u16 16) u44 44) u80 80),(R u65 Z63 65)⟩,⟨(R Z614 u80 80),(R Z4379 u32 32),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u29 Z1508 29),Z5449,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2303 45),(R Z6610 u40 40),(R u45 Z2303 45),(R u45 Z2303 45)⟩⟩,⟨⟨(R u65 Z232 65),Z3579,(R (R Z7753 u44 44) u64 64),(R u65 Z232 65)⟩,⟨(R Z957 u20 20),Z4738,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1799,(R Z5708 u32 32),Z1799,Z1799⟩,⟨(R Z2486 u80 80),Z6803,(R Z2486 u80 80),(R Z2486 u80 80)⟩⟩,⟨⟨(R Z351 u103 103),Z3803,(R Z351 u103 103),(R Z351 u103 103)⟩,⟨(R u24 Z1158 24),(R Z4913 u103 103),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z1956,Z6094,Z1956,Z1956⟩,⟨(R u60 (R u56 Z2639 56) 60),(R Z7026 u64 64),(R u60 (R u56 Z2639 56) 60),(R u60 (R u56 Z2639 56) 60)⟩⟩,⟨⟨Z507,Z4104,Z507,Z507⟩,⟨Z1377,Z5110,Z1377,Z1377⟩,⟨Z2166,(R (R Z6342 u16 16) u80 80),Z2166,Z2166⟩,⟨(R u60 Z3002 60),(R Z7372 u40 40),(R u60 Z3002 60),(R u60 Z3002 60)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3417,(R Z7521 u64 64),(R u1 Z100 1)⟩,⟨(R Z695 u16 16),(R Z4470 u32 32),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1581 93),Z5512,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R (R u109 Z2328 109) u125 125),Z6674,(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩⟩,⟨⟨Z269,Z3642,(R (R Z7781 u44 44) u64 64),Z269⟩,⟨(R u84 Z1019 84),Z4762,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R (R Z1844 u40 40) u44 44),(R Z5791 u103 103),(R (R Z1844 u40 40) u44 44),(R (R Z1844 u40 40) u44 44)⟩,⟨(R u113 Z2515 113),(R Z6848 u40 40),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R (R Z405 u80 80) u88 88),Z3864,(R (R Z405 u80 80) u88 88),(R (R Z405 u80 80) u88 88)⟩,⟨(R u56 (R u24 Z1211 24) 56),Z4961,(R u56 (R u24 Z1211 24) 56),(R u56 (R u24 Z1211 24) 56)⟩,⟨Z1975,Z6154,Z1975,Z1975⟩,⟨(R u56 Z2737 56),Z7091,(R u56 Z2737 56),(R u56 Z2737 56)⟩⟩,⟨⟨Z529,(R Z4148 u32 32),Z529,Z529⟩,⟨Z1402,Z5152,Z1402,Z1402⟩,⟨Z2203,Z6426,Z2203,Z2203⟩,⟨(R (R u60 (R Z3073 u44 44) 60) u64 64),(R (R (R Z7410 u16 16) u64 64) u80 80),(R (R u60 (R Z3073 u44 44) 60) u64 64),(R (R u60 (R Z3073 u44 44) 60) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u127 Z3244 127),(R (R (R Z7443 u16 16) u64 64) u80 80),(R u1 Z18 1)⟩,⟨Z559,(R Z4209 u32 32),Z559,Z559⟩,⟨(R u84 Z1450 84),(R Z5239 u103 103),(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨Z2231,(R Z6543 u44 44),Z2231,Z2231⟩⟩,⟨⟨Z163,Z3488,(R Z7626 u64 64),Z163⟩,⟨(R Z774 u80 80),(R Z4529 u32 32),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5592,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u45 Z2384 45),Z6750,(R u45 Z2384 45),(R u45 Z2384 45)⟩⟩,⟨⟨Z296,Z3707,(R Z7813 u40 40),Z296⟩,⟨(R u93 Z1077 93),Z4817,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1864,Z5990,Z1864,Z1864⟩,⟨(R u113 Z2554 113),(R Z6877 u64 64),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z471,(R Z4008 u32 32),Z471,Z471⟩,⟨Z1328,(R Z5007 u32 32),Z1328,Z1328⟩,⟨(R (R Z2081 u103 103) u120 120),(R Z6262 u40 40),(R (R Z2081 u103 103) u120 120),(R (R Z2081 u103 103) u120 120)⟩,⟨(R u56 Z2841 56),(R (R Z7197 u16 16) u80 80),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩⟩,⟨⟨⟨Z35,Z3319,(R (R (R Z7460 u16 16) u64 64) u80 80),Z35⟩,⟨Z593,(R Z4326 u32 32),Z593,Z593⟩,⟨(R u93 Z1486 93),(R Z5287 u103 103),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2281,Z6578,Z2281,Z2281⟩⟩,⟨⟨(R u84 Z183 84),Z3550,(R Z7740 u64 64),(R u84 Z183 84)⟩,⟨Z908,(R Z4627 u103 103),Z908,Z908⟩,⟨Z1759,(R Z5653 u32 32),Z1759,Z1759⟩,⟨(R (R (R (R Z2460 u16 16) u40 40) u44 44) u64 64),(R (R (R Z6786 u16 16) u44 44) u80 80),(R (R (R (R Z2460 u16 16) u40 40) u44 44) u64 64),(R (R (R (R Z2460 u16 16) u40 40) u44 44) u64 64)⟩⟩,⟨⟨Z323,Z3758,Z323,Z323⟩,⟨Z1131,Z4862,Z1131,Z1131⟩,⟨Z1930,(R (R Z6043 u16 16) u80 80),Z1930,Z1930⟩,⟨(R u113 Z2603 113),(R (R Z6942 u16 16) u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z495,(R Z4079 u32 32),Z495,Z495⟩,⟨Z1354,Z5068,Z1354,Z1354⟩,⟨Z2144,(R (R (R Z6318 u16 16) u40 40) u80 80),Z2144,Z2144⟩,⟨(R u60 Z2961 60),(R (R (R Z7299 u16 16) u40 40) u80 80),(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3359,(R (R Z7477 u16 16) u80 80),(R u65 Z67 65)⟩,⟨Z618,(R Z4390 u103 103),Z618,Z618⟩,⟨(R u126 (R u93 Z1530 93) 126),(R Z5457 u32 32),(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨(R u45 Z2309 45),(R Z6635 u44 44),(R u45 Z2309 45),(R u45 Z2309 45)⟩⟩,⟨⟨Z247,Z3591,(R Z7765 u64 64),Z247⟩,⟨(R u84 Z967 84),(R Z4743 u103 103),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R Z1813 u103 103),(R Z5712 u32 32),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u49 Z2496 49),(R Z6810 u40 40),(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R u24 Z356 24),Z3828,(R u24 Z356 24),(R u24 Z356 24)⟩,⟨Z1186,Z4922,Z1186,Z1186⟩,⟨Z1962,(R (R Z6110 u16 16) u80 80),Z1962,Z1962⟩,⟨(R (R Z2675 u120 120) u124 124),(R (R Z7069 u16 16) u80 80),(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨Z511,Z4130,Z511,Z511⟩,⟨Z1383,Z5122,Z1383,Z1383⟩,⟨Z2176,Z6358,Z2176,Z2176⟩,⟨(R u60 Z3009 60),(R (R Z7382 u44 44) u64 64),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3430,Z7536,(R u1 Z104 1)⟩,⟨(R Z718 u80 80),Z4492,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u93 Z1591 93),Z5523,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u45 Z2333 45),Z6690,(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨Z277,Z3651,(R Z7786 u64 64),Z277⟩,⟨(R u84 Z1029 84),(R Z4773 u32 32),(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z1848,Z5899,Z1848,Z1848⟩,⟨(R u113 Z2519 113),(R Z6855 u64 64),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z429,Z3881,Z429,Z429⟩,⟨(R u29 Z1255 29),Z4973,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1994,(R (R Z6174 u16 16) u80 80),Z1994,Z1994⟩,⟨(R u126 Z2768 126),(R Z7148 u40 40),(R u126 Z2768 126),(R u126 Z2768 126)⟩⟩,⟨⟨Z539,(R Z4158 u103 103),Z539,Z539⟩,⟨Z1409,Z5160,Z1409,Z1409⟩,⟨(R Z2210 u44 44),Z6439,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u45 (R u29 Z3124 29) 45),(R (R (R Z7416 u16 16) u44 44) u80 80),(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u127 Z3255 127),(R (R Z7447 u16 16) u80 80),(R u65 Z22 65)⟩,⟨Z563,Z4219,Z563,Z563⟩,⟨(R Z1462 u124 124),Z5249,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨Z2237,Z6554,Z2237,Z2237⟩⟩,⟨⟨(R Z167 u20 20),Z3495,Z7691,(R Z167 u20 20)⟩,⟨(R u49 (R u1 Z850 1) 49),(R Z4533 u32 32),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1712,(R (R Z5600 u32 32) u103 103),Z1712,Z1712⟩,⟨(R u45 Z2397 45),Z6759,(R u45 Z2397 45),(R u45 Z2397 45)⟩⟩,⟨⟨Z300,Z3715,(R (R Z7822 u44 44) u64 64),Z300⟩,⟨Z1095,(R Z4827 u32 32),Z1095,Z1095⟩,⟨Z1869,(R Z6002 u44 44),Z1869,Z1869⟩,⟨(R u113 Z2558 113),(R (R Z6902 u16 16) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z475,Z4032,Z475,Z475⟩,⟨Z1335,(R Z5031 u103 103),Z1335,Z1335⟩,⟨(R u45 Z2089 45),(R Z6291 u64 64),(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨(R (R u56 (R Z2861 u40 40) 56) u64 64),Z7210,(R (R u56 (R Z2861 u40 40) 56) u64 64),(R (R u56 (R Z2861 u40 40) 56) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3325,(R (R (R Z7464 u16 16) u40 40) u80 80),(R u1 Z39 1)⟩,⟨Z600,Z4334,Z600,Z600⟩,⟨(R u93 Z1491 93),(R Z5420 u32 32),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R Z2291 u124 124),Z6590,(R Z2291 u124 124),(R Z2291 u124 124)⟩⟩,⟨⟨(R u84 Z187 84),Z3566,(R Z7744 u40 40),(R u84 Z187 84)⟩,⟨(R u84 Z923 84),Z4655,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1763,(R Z5657 u32 32),Z1763,Z1763⟩,⟨Z2469,(R (R Z6790 u16 16) u80 80),Z2469,Z2469⟩⟩,⟨⟨Z332,Z3762,Z332,Z332⟩,⟨(R Z1143 u88 88),Z4883,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R Z1946 u40 40),Z6062,(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R u113 Z2613 113),(R Z6951 u40 40),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z499,Z4088,Z499,Z499⟩,⟨Z1358,(R Z5094 u103 103),Z1358,Z1358⟩,⟨(R Z2157 u44 44),(R (R Z6326 u16 16) u80 80),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u126 Z2979 126),(R (R Z7303 u16 16) u80 80),(R u126 Z2979 126),(R u126 Z2979 126)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3375,(R (R Z7481 u16 16) u80 80),(R u65 Z71 65)⟩,⟨(R u109 (R u93 Z654 93) 109),(R Z4425 u32 32),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1534 93),(R Z5473 u103 103),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2315 109),(R Z6646 u44 44),(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨Z257,Z3613,(R Z7772 u40 40),Z257⟩,⟨(R u84 Z971 84),Z4753,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1818,(R Z5720 u32 32),Z1818,Z1818⟩,⟨(R u113 Z2507 113),(R Z6817 u64 64),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z380,Z3847,Z380,Z380⟩,⟨(R Z1195 u88 88),(R Z4929 u103 103),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z1966,Z6126,Z1966,Z1966⟩,⟨(R u113 Z2708 113),(R (R (R Z7074 u16 16) u40 40) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z517,Z4138,Z517,Z517⟩,⟨Z1389,Z5132,Z1389,Z1389⟩,⟨Z2182,Z6378,Z2182,Z2182⟩,⟨(R u127 Z3042 127),(R (R Z7401 u16 16) u80 80),(R u127 Z3042 127),(R u127 Z3042 127)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3437,(R Z7563 u64 64),(R u65 Z118 65)⟩,⟨Z722,(R Z4516 u32 32),Z722,Z722⟩,⟨(R u127 (R u93 Z1595 93) 127),(R Z5533 u32 32),(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,⟨(R u109 Z2356 109),(R Z6706 u64 64),(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨Z284,Z3671,(R Z7796 u64 64),Z284⟩,⟨(R (R u84 Z1036 84) u88 88),Z4778,(R (R u84 Z1036 84) u88 88),(R (R u84 Z1036 84) u88 88)⟩,⟨Z1852,Z5939,Z1852,Z1852⟩,⟨(R u49 Z2525 49),(R Z6859 u40 40),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u65 Z446 65),Z3946,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u93 Z1286 93),Z4985,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R Z1999 u40 40),Z6194,(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R u126 Z2778 126),(R Z7166 u64 64),(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩,⟨⟨Z544,Z4164,Z544,Z544⟩,⟨Z1413,Z5178,Z1413,Z1413⟩,⟨(R Z2214 u44 44),Z6495,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u126 Z3197 126),(R (R Z7420 u16 16) u80 80),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u127 (R Z3261 u125 125) 127),(R (R (R Z7452 u16 16) u64 64) u80 80),(R u65 Z26 65)⟩,⟨Z568,Z4231,Z568,Z568⟩,⟨(R u29 Z1472 29),(R (R Z5260 u32 32) u103 103),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨Z2241,Z6563,Z2241,Z2241⟩⟩,⟨⟨(R u84 Z175 84),Z3501,(R (R Z7705 u40 40) u44 44),(R u84 Z175 84)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4564,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1735,(R Z5617 u103 103),Z1735,Z1735⟩,⟨(R u127 (R u109 Z2420 109) 127),Z6770,(R u127 (R u109 Z2420 109) 127),(R u127 (R u109 Z2420 109) 127)⟩⟩,⟨⟨Z314,Z3721,(R (R Z7832 u44 44) u64 64),Z314⟩,⟨(R u24 Z1106 24),(R Z4838 u32 32),(R u24 Z1106 24),(R u24 Z1106 24)⟩,⟨(R u45 Z1879 45),Z6014,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R u49 Z2579 49),(R (R Z6933 u16 16) u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z479,Z4056,Z479,Z479⟩,⟨Z1342,Z5058,Z1342,Z1342⟩,⟨(R u109 Z2110 109),(R (R Z6299 u16 16) u80 80),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u113 Z2928 113),(R Z7257 u40 40),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3335,(R (R (R Z7468 u16 16) u44 44) u80 80),(R u1 Z43 1)⟩,⟨Z607,Z4344,Z607,Z607⟩,⟨(R (R u93 Z1499 93) u125 125),Z5434,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u45 Z2297 45),(R Z6599 u64 64),(R u45 Z2297 45),(R u45 Z2297 45)⟩⟩,⟨⟨Z218,Z3572,(R Z7748 u44 44),Z218⟩,⟨Z927,Z4733,Z927,Z927⟩,⟨Z1782,Z5674,Z1782,Z1782⟩,⟨Z2478,Z6797,Z2478,Z2478⟩⟩,⟨⟨Z347,Z3767,Z347,Z347⟩,⟨(R Z1147 u88 88),Z4908,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R Z1950 u40 40),Z6078,(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u113 Z2617 113),(R (R Z7015 u40 40) u64 64),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z503,Z4096,Z503,Z503⟩,⟨Z1368,(R Z5104 u32 32),Z1368,Z1368⟩,⟨Z2161,(R (R Z6334 u16 16) u80 80),Z2161,Z2161⟩,⟨(R u126 Z2991 126),Z7323,(R u126 Z2991 126),(R u126 Z2991 126)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3395,(R (R Z7486 u16 16) u80 80),(R u1 Z90 1)⟩,⟨Z671,Z4444,Z671,Z671⟩,⟨(R u29 Z1564 29),Z5489,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2321 109),Z6659,(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨Z264,Z3635,(R Z7776 u44 44),Z264⟩,⟨Z982,(R Z4757 u32 32),Z982,Z982⟩,⟨Z1834,(R Z5732 u32 32),Z1834,Z1834⟩,⟨(R u113 Z2511 113),(R Z6832 u44 44),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z3857,(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨(R Z1199 u88 88),(R Z4955 u32 32),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z1971,(R Z6139 u40 40),Z1971,Z1971⟩,⟨(R u113 Z2720 113),(R (R Z7078 u16 16) u80 80),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z522,Z4143,Z522,Z522⟩,⟨Z1394,(R (R Z5140 u32 32) u103 103),Z1394,Z1394⟩,⟨Z2186,Z6410,Z2186,Z2186⟩,⟨(R u60 Z3054 60),(R (R Z7406 u16 16) u80 80),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3454,(R Z7596 u64 64),(R u65 Z128 65)⟩,⟨(R Z746 u16 16),(R Z4520 u32 32),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R (R Z1656 u80 80) u88 88),(R Z5537 u32 32),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u109 Z2360 109),Z6731,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z288,Z3677,(R (R Z7800 u40 40) u44 44),Z288⟩,⟨(R (R u84 Z1040 84) u88 88),(R Z4802 u32 32),(R (R u84 Z1040 84) u88 88),(R (R u84 Z1040 84) u88 88)⟩,⟨Z1856,Z5962,Z1856,Z1856⟩,⟨(R u49 Z2530 49),(R Z6863 u44 44),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z459,Z3990,Z459,Z459⟩,⟨(R u93 Z1299 93),(R Z4994 u103 103),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2003,Z6210,Z2003,Z2003⟩,⟨Z2787,Z7183,Z2787,Z2787⟩⟩,⟨⟨Z548,Z4171,Z548,Z548⟩,⟨(R u60 Z1429 60),Z5217,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨Z2219,Z6514,Z2219,Z2219⟩,⟨(R u126 Z3204 126),(R (R Z7435 u16 16) u80 80),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R u126 (R Z3209 u125 125) 126),(R (R Z7440 u16 16) u80 80),(R u1 Z8 1)⟩,⟨Z556,Z4203,Z556,Z556⟩,⟨(R u84 Z1444 84),Z5235,(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨Z2225,Z6535,Z2225,Z2225⟩⟩,⟨⟨Z150,Z3463,(R Z7608 u40 40),Z150⟩,⟨(R Z771 u80 80),(R Z4526 u32 32),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5572,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u126 (R u109 Z2365 109) 126),Z6743,(R u126 (R u109 Z2365 109) 126),(R u126 (R u109 Z2365 109) 126)⟩⟩,⟨⟨Z293,Z3684,(R Z7808 u40 40),Z293⟩,⟨(R u29 Z1057 29),Z4814,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1861,Z5979,Z1861,Z1861⟩,⟨(R u113 Z2551 113),(R Z6873 u64 64),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z466,(R Z4005 u32 32),Z466,Z466⟩,⟨Z1322,(R (R Z5004 u32 32) u103 103),Z1322,Z1322⟩,⟨(R (R Z2077 u103 103) u120 120),Z6242,(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨(R u127 Z2828 127),(R (R (R Z7194 u16 16) u40 40) u80 80),(R u127 Z2828 127),(R u127 Z2828 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u126 Z3306 126),(R (R Z7457 u16 16) u80 80),(R u65 Z31 65)⟩,⟨(R Z589 u44 44),Z4318,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u29 Z1483 29),Z5279,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨Z2275,(R Z6571 u40 40),Z2275,Z2275⟩⟩,⟨⟨Z180,Z3536,(R (R Z7717 u44 44) u64 64),Z180⟩,⟨(R Z905 u20 20),Z4603,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨Z1753,(R Z5627 u103 103),Z1753,Z1753⟩,⟨(R (R (R Z2457 u16 16) u40 40) u44 44),(R (R Z6783 u16 16) u80 80),(R (R (R Z2457 u16 16) u40 40) u44 44),(R (R (R Z2457 u16 16) u40 40) u44 44)⟩⟩,⟨⟨Z319,Z3737,Z319,Z319⟩,⟨Z1114,(R Z4852 u32 32),Z1114,Z1114⟩,⟨(R u109 Z1906 109),Z6034,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u49 Z2590 49),(R (R (R Z6939 u16 16) u44 44) u80 80),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z489,Z4076,Z489,Z489⟩,⟨Z1349,(R Z5065 u103 103),Z1349,Z1349⟩,⟨(R u109 Z2128 109),(R (R Z6314 u16 16) u80 80),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2946,(R Z7286 u64 64),Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3353,(R (R (R (R Z7473 u16 16) u44 44) u64 64) u80 80),(R u65 Z64 65)⟩,⟨Z615,(R Z4380 u32 32),Z615,Z615⟩,⟨(R u93 Z1527 93),(R Z5454 u32 32),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2306 45),(R Z6614 u40 40),(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨(R u65 Z233 65),Z3582,Z7754,(R u65 Z233 65)⟩,⟨(R Z958 u20 20),Z4739,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1800,(R (R Z5709 u32 32) u103 103),Z1800,Z1800⟩,⟨(R Z2487 u80 80),Z6804,(R Z2487 u80 80),(R Z2487 u80 80)⟩⟩,⟨⟨(R Z352 u103 103),Z3813,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1160,Z4914,Z1160,Z1160⟩,⟨Z1957,(R Z6098 u64 64),Z1957,Z1957⟩,⟨(R u60 (R u56 Z2645 56) 60),(R Z7045 u40 40),(R u60 (R u56 Z2645 56) 60),(R u60 (R u56 Z2645 56) 60)⟩⟩,⟨⟨Z508,Z4122,Z508,Z508⟩,⟨Z1380,Z5115,Z1380,Z1380⟩,⟨Z2171,(R (R Z6343 u16 16) u80 80),Z2171,Z2171⟩,⟨(R u60 Z3003 60),(R (R Z7376 u40 40) u64 64),(R u60 Z3003 60),(R u60 Z3003 60)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3422,(R Z7524 u44 44),(R u1 Z101 1)⟩,⟨Z696,(R Z4471 u32 32),Z696,Z696⟩,⟨(R u93 Z1582 93),Z5514,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2329,Z6678,Z2329,Z2329⟩⟩,⟨⟨Z270,Z3644,Z7782,Z270⟩,⟨(R u84 Z1023 84),Z4769,(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨Z1845,Z5802,Z1845,Z1845⟩,⟨(R u113 Z2516 113),(R Z6849 u44 44),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z406,Z3866,Z406,Z406⟩,⟨(R u56 (R u24 Z1217 24) 56),Z4966,(R u56 (R u24 Z1217 24) 56),(R u56 (R u24 Z1217 24) 56)⟩,⟨Z1976,Z6158,Z1976,Z1976⟩,⟨(R u56 Z2738 56),(R Z7127 u64 64),(R u56 Z2738 56),(R u56 Z2738 56)⟩⟩,⟨⟨Z530,Z4152,Z530,Z530⟩,⟨Z1404,(R Z5157 u103 103),Z1404,Z1404⟩,⟨Z2204,Z6430,Z2204,Z2204⟩,⟨(R (R u60 (R Z3075 u44 44) 60) u64 64),(R (R Z7412 u16 16) u80 80),(R (R u60 (R Z3075 u44 44) 60) u64 64),(R (R u60 (R Z3075 u44 44) 60) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u127 Z3245 127),(R (R Z7444 u16 16) u80 80),(R u65 Z19 65)⟩,⟨Z560,(R Z4210 u32 32),Z560,Z560⟩,⟨Z1451,Z5241,Z1451,Z1451⟩,⟨Z2232,Z6546,Z2232,Z2232⟩⟩,⟨⟨(R Z164 u20 20),Z3489,(R Z7629 u64 64),(R Z164 u20 20)⟩,⟨Z776,(R Z4530 u32 32),Z776,Z776⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5593,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u45 Z2386 45),Z6751,(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨Z297,Z3708,(R (R Z7814 u40 40) u64 64),Z297⟩,⟨(R u93 Z1082 93),(R Z4818 u103 103),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1866,Z5994,Z1866,Z1866⟩,⟨(R u113 Z2555 113),Z6878,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z472,Z4024,Z472,Z472⟩,⟨Z1329,Z5023,Z1329,Z1329⟩,⟨(R Z2082 u120 120),(R Z6266 u44 44),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u56 (R u24 Z2844 24) 56),(R (R Z7199 u16 16) u80 80),(R u56 (R u24 Z2844 24) 56),(R u56 (R u24 Z2844 24) 56)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3320,(R (R (R (R Z7461 u16 16) u40 40) u44 44) u80 80),(R u1 Z36 1)⟩,⟨Z594,(R Z4327 u32 32),Z594,Z594⟩,⟨(R u93 Z1487 93),Z5293,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2283,Z6579,Z2283,Z2283⟩⟩,⟨⟨(R u84 Z184 84),Z3555,(R (R Z7741 u40 40) u44 44),(R u84 Z184 84)⟩,⟨(R u84 Z920 84),(R Z4631 u103 103),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1760,(R Z5654 u32 32),Z1760,Z1760⟩,⟨(R (R (R (R Z2461 u16 16) u40 40) u44 44) u64 64),(R (R Z6787 u16 16) u80 80),(R (R (R (R Z2461 u16 16) u40 40) u44 44) u64 64),(R (R (R (R Z2461 u16 16) u40 40) u44 44) u64 64)⟩⟩,⟨⟨Z328,Z3759,Z328,Z328⟩,⟨Z1139,Z4863,Z1139,Z1139⟩,⟨Z1931,Z6046,Z1931,Z1931⟩,⟨(R u113 Z2604 113),(R (R Z6943 u16 16) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z496,(R Z4080 u32 32),Z496,Z496⟩,⟨Z1355,Z5090,Z1355,Z1355⟩,⟨Z2145,(R (R (R Z6319 u16 16) u40 40) u80 80),Z2145,Z2145⟩,⟨(R u60 Z2962 60),(R (R (R Z7300 u16 16) u44 44) u80 80),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3366,(R (R (R Z7478 u16 16) u64 64) u80 80),(R u65 Z68 65)⟩,⟨(R u45 (R u29 Z628 29) 45),(R Z4392 u103 103),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1531 93),(R Z5458 u32 32),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2312 45),(R Z6638 u44 44),(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨Z249,Z3593,(R (R Z7769 u40 40) u44 44),Z249⟩,⟨(R u84 Z968 84),Z4744,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨(R Z1814 u103 103),(R (R Z5717 u32 32) u103 103),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u49 Z2497 49),(R Z6811 u44 44),(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨(R u24 Z359 24),Z3829,(R u24 Z359 24),(R u24 Z359 24)⟩,⟨Z1187,Z4924,Z1187,Z1187⟩,⟨Z1963,(R (R Z6111 u16 16) u80 80),Z1963,Z1963⟩,⟨Z2681,(R (R Z7071 u16 16) u80 80),Z2681,Z2681⟩⟩,⟨⟨Z512,Z4132,Z512,Z512⟩,⟨Z1384,(R Z5127 u32 32),Z1384,Z1384⟩,⟨Z2177,Z6362,Z2177,Z2177⟩,⟨(R Z3025 u63 63),(R Z7391 u64 64),(R Z3025 u63 63),(R Z3025 u63 63)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3432,(R Z7538 u64 64),(R u65 Z115 65)⟩,⟨(R Z719 u80 80),Z4495,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u127 (R u93 Z1592 93) 127),(R Z5524 u103 103),(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,⟨(R u45 Z2334 45),Z6694,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z281,Z3652,Z7787,Z281⟩,⟨(R u84 Z1030 84),Z4774,(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1849,Z5903,Z1849,Z1849⟩,⟨(R u113 Z2521 113),(R (R Z6856 u40 40) u44 44),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3898,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u29 Z1267 29),Z4974,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z1995,Z6178,Z1995,Z1995⟩,⟨(R u126 Z2769 126),(R Z7149 u40 40),(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩,⟨⟨Z541,(R Z4159 u103 103),Z541,Z541⟩,⟨Z1410,(R Z5166 u103 103),Z1410,Z1410⟩,⟨(R Z2211 u44 44),Z6442,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u45 (R u29 Z3125 29) 45),(R (R Z7417 u16 16) u80 80),(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u127 (R Z3258 u125 125) 127),(R (R Z7448 u16 16) u80 80),(R u65 Z23 65)⟩,⟨Z564,(R Z4222 u103 103),Z564,Z564⟩,⟨(R u29 Z1468 29),Z5253,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2238,Z6558,Z2238,Z2238⟩⟩,⟨⟨Z172,Z3496,(R Z7697 u40 40),Z172⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z4534 u32 32),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1723,(R Z5601 u32 32),Z1723,Z1723⟩,⟨(R u109 Z2409 109),Z6760,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨Z308,Z3716,(R Z7823 u44 44),Z308⟩,⟨(R u24 Z1096 24),Z4829,(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨Z1870,(R Z6003 u44 44),Z1870,Z1870⟩,⟨Z2575,Z6907,Z2575,Z2575⟩⟩,⟨⟨Z476,Z4051,Z476,Z476⟩,⟨Z1336,Z5036,Z1336,Z1336⟩,⟨(R u45 Z2090 45),(R (R Z6294 u16 16) u80 80),(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨Z2916,(R Z7214 u64 64),Z2916,Z2916⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3327,(R (R (R Z7465 u16 16) u40 40) u80 80),(R u1 Z40 1)⟩,⟨Z601,Z4336,Z601,Z601⟩,⟨(R u93 Z1493 93),Z5426,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R Z2292 u124 124),Z6591,(R Z2292 u124 124),(R Z2292 u124 124)⟩⟩,⟨⟨Z189,Z3568,(R Z7745 u40 40),Z189⟩,⟨(R u84 Z924 84),Z4656,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨Z1765,(R Z5658 u32 32),Z1765,Z1765⟩,⟨Z2472,(R (R Z6791 u16 16) u80 80),Z2472,Z2472⟩⟩,⟨⟨Z334,Z3763,Z334,Z334⟩,⟨(R Z1144 u88 88),Z4889,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R Z1947 u40 40),Z6066,(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨(R u113 Z2614 113),(R Z6984 u40 40),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z500,(R Z4091 u103 103),Z500,Z500⟩,⟨Z1359,Z5095,Z1359,Z1359⟩,⟨(R Z2158 u44 44),(R (R Z6327 u16 16) u80 80),(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨Z2982,(R (R Z7304 u16 16) u80 80),Z2982,Z2982⟩⟩⟩,⟨⟨⟨Z87,Z3378,(R (R (R Z7482 u16 16) u64 64) u80 80),Z87⟩,⟨(R u109 (R u93 Z660 93) 109),(R Z4426 u32 32),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u126 (R u93 Z1535 93) 126),Z5474,(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨(R u109 Z2317 109),(R (R Z6651 u44 44) u64 64),(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨Z261,Z3620,(R Z7773 u40 40),Z261⟩,⟨(R u84 Z972 84),Z4754,(R u84 Z972 84),(R u84 Z972 84)⟩,⟨Z1821,(R (R Z5725 u32 32) u103 103),Z1821,Z1821⟩,⟨(R u113 Z2508 113),Z6829,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z383,Z3850,Z383,Z383⟩,⟨(R Z1196 u88 88),Z4932,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1967,Z6130,Z1967,Z1967⟩,⟨(R u113 Z2713 113),(R (R (R Z7075 u16 16) u44 44) u80 80),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z518,Z4139,Z518,Z518⟩,⟨Z1390,Z5133,Z1390,Z1390⟩,⟨Z2183,Z6382,Z2183,Z2183⟩,⟨(R u127 Z3043 127),(R (R (R Z7403 u16 16) u40 40) u80 80),(R u127 Z3043 127),(R u127 Z3043 127)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3439,Z7586,(R u65 Z125 65)⟩,⟨Z724,(R Z4517 u32 32),Z724,Z724⟩,⟨(R (R Z1653 u80 80) u88 88),(R (R Z5534 u32 32) u103 103),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u109 Z2357 109),(R Z6710 u64 64),(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z285,Z3672,(R (R Z7797 u40 40) u44 44),Z285⟩,⟨(R (R u84 Z1037 84) u88 88),Z4779,(R (R u84 Z1037 84) u88 88),(R (R u84 Z1037 84) u88 88)⟩,⟨Z1853,Z5947,Z1853,Z1853⟩,⟨(R u49 Z2526 49),(R Z6860 u40 40),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u65 Z447 65),Z3976,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u93 Z1287 93),Z4986,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R Z2000 u40 40),Z6198,(R Z2000 u40 40),(R Z2000 u40 40)⟩,⟨Z2779,Z7168,Z2779,Z2779⟩⟩,⟨⟨Z545,Z4166,Z545,Z545⟩,⟨Z1416,Z5209,Z1416,Z1416⟩,⟨Z2215,Z6498,Z2215,Z2215⟩,⟨(R u126 Z3198 126),(R (R Z7421 u16 16) u80 80),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u127 (R Z3263 u125 125) 127),(R (R (R Z7453 u16 16) u40 40) u80 80),(R u65 Z27 65)⟩,⟨Z573,Z4232,Z573,Z573⟩,⟨(R u29 Z1473 29),(R Z5261 u32 32),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2269,(R Z6565 u64 64),Z2269,Z2269⟩⟩,⟨⟨Z176,Z3503,(R Z7706 u40 40),Z176⟩,⟨Z883,Z4572,Z883,Z883⟩,⟨Z1736,Z5618,Z1736,Z1736⟩,⟨(R u109 Z2421 109),Z6774,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨Z315,Z3722,(R Z7836 u64 64),Z315⟩,⟨(R u24 Z1107 24),Z4844,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R u45 Z1880 45),Z6018,(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R u49 Z2586 49),(R (R Z6935 u16 16) u80 80),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z483,Z4062,Z483,Z483⟩,⟨Z1343,Z5060,Z1343,Z1343⟩,⟨(R u109 Z2115 109),(R (R Z6306 u16 16) u80 80),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u113 Z2933 113),(R Z7258 u44 44),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3339,(R (R (R Z7469 u16 16) u44 44) u80 80),(R u1 Z44 1)⟩,⟨Z611,Z4351,Z611,Z611⟩,⟨Z1500,Z5436,Z1500,Z1500⟩,⟨(R u45 Z2298 45),(R (R Z6602 u40 40) u44 44),(R u45 Z2298 45),(R u45 Z2298 45)⟩⟩,⟨⟨(R u65 Z221 65),Z3574,(R Z7749 u44 44),(R u65 Z221 65)⟩,⟨Z928,Z4734,Z928,Z928⟩,⟨Z1788,Z5675,Z1788,Z1788⟩,⟨(R Z2483 u80 80),(R Z6799 u44 44),(R Z2483 u80 80),(R Z2483 u80 80)⟩⟩,⟨⟨(R Z348 u103 103),Z3773,(R Z348 u103 103),(R Z348 u103 103)⟩,⟨Z1148,Z4909,Z1148,Z1148⟩,⟨Z1951,Z6082,Z1951,Z1951⟩,⟨Z2626,(R Z7016 u44 44),Z2626,Z2626⟩⟩,⟨⟨Z504,Z4099,Z504,Z504⟩,⟨Z1369,Z5106,Z1369,Z1369⟩,⟨(R Z2162 u44 44),(R (R Z6338 u16 16) u80 80),(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨Z2992,Z7347,Z2992,Z2992⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3399,(R (R (R Z7487 u16 16) u64 64) u80 80),(R u1 Z91 1)⟩,⟨(R Z692 u16 16),Z4451,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u29 Z1565 29),Z5494,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2322 109),Z6662,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z265,Z3637,(R Z7777 u44 44),Z265⟩,⟨Z988,Z4759,Z988,Z988⟩,⟨(R (R Z1839 u40 40) u44 44),(R Z5733 u32 32),(R (R Z1839 u40 40) u44 44),(R (R Z1839 u40 40) u44 44)⟩,⟨(R u113 Z2512 113),(R Z6840 u40 40),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R Z401 u80 80),Z3860,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1200,Z4957,Z1200,Z1200⟩,⟨Z1972,(R Z6142 u44 44),Z1972,Z1972⟩,⟨(R u113 Z2726 113),(R (R Z7079 u16 16) u80 80),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z524,(R Z4145 u32 32),Z524,Z524⟩,⟨Z1396,(R Z5141 u32 32),Z1396,Z1396⟩,⟨Z2187,Z6414,Z2187,Z2187⟩,⟨(R u60 Z3056 60),(R (R Z7407 u16 16) u80 80),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3455,(R Z7597 u40 40),(R u65 Z129 65)⟩,⟨(R Z747 u16 16),(R (R Z4521 u32 32) u103 103),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R (R Z1657 u80 80) u88 88),(R Z5551 u103 103),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u126 (R u109 Z2361 109) 126),(R (R Z6733 u16 16) u80 80),(R u126 (R u109 Z2361 109) 126),(R u126 (R u109 Z2361 109) 126)⟩⟩,⟨⟨Z289,Z3679,(R (R Z7801 u40 40) u44 44),Z289⟩,⟨(R (R u84 Z1041 84) u88 88),Z4803,(R (R u84 Z1041 84) u88 88),(R (R u84 Z1041 84) u88 88)⟩,⟨Z1857,(R (R Z5970 u16 16) u80 80),Z1857,Z1857⟩,⟨(R u49 Z2531 49),(R Z6864 u44 44),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z460,Z3991,Z460,Z460⟩,⟨Z1304,Z4995,Z1304,Z1304⟩,⟨Z2067,Z6214,Z2067,Z2067⟩,⟨(R u56 Z2790 56),(R (R Z7188 u16 16) u80 80),(R u56 Z2790 56),(R u56 Z2790 56)⟩⟩,⟨⟨Z550,Z4172,Z550,Z550⟩,⟨(R (R Z1434 u20 20) u32 32),Z5222,(R (R Z1434 u20 20) u32 32),(R (R Z1434 u20 20) u32 32)⟩,⟨Z2220,Z6518,Z2220,Z2220⟩,⟨(R u126 (R Z3205 u125 125) 126),(R (R (R Z7436 u16 16) u40 40) u80 80),(R u126 (R Z3205 u125 125) 126),(R u126 (R Z3205 u125 125) 126)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R u127 Z3242 127),(R (R Z7441 u16 16) u80 80),(R u1 Z11 1)⟩,⟨Z557,Z4207,Z557,Z557⟩,⟨Z1445,(R Z5236 u32 32),Z1445,Z1445⟩,⟨Z2229,(R Z6538 u40 40),Z2229,Z2229⟩⟩,⟨⟨Z159,Z3464,(R (R Z7611 u40 40) u64 64),Z159⟩,⟨(R Z772 u80 80),(R Z4527 u32 32),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5587 u32 32),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2382,Z6745,Z2382,Z2382⟩⟩,⟨⟨Z294,Z3686,(R Z7809 u40 40),Z294⟩,⟨(R u93 Z1070 93),(R Z4815 u32 32),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1862,Z5986,Z1862,Z1862⟩,⟨(R u113 Z2552 113),Z6874,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z469,(R Z4006 u32 32),Z469,Z469⟩,⟨Z1323,(R Z5005 u32 32),Z1323,Z1323⟩,⟨(R (R Z2079 u103 103) u120 120),Z6254,(R (R Z2079 u103 103) u120 120),(R (R Z2079 u103 103) u120 120)⟩,⟨(R u127 Z2831 127),(R (R (R Z7195 u16 16) u44 44) u80 80),(R u127 Z2831 127),(R u127 Z2831 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3317,(R (R Z7458 u16 16) u80 80),(R u65 Z32 65)⟩,⟨(R (R Z590 u16 16) u44 44),Z4320,(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,⟨(R u93 Z1484 93),Z5280,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2277,(R Z6574 u44 44),Z2277,Z2277⟩⟩,⟨⟨(R u84 Z181 84),Z3543,(R Z7733 u40 40),(R u84 Z181 84)⟩,⟨(R Z906 u20 20),(R Z4623 u103 103),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1755,Z5633,Z1755,Z1755⟩,⟨(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R Z6784 u16 16) u80 80),(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R (R Z2458 u16 16) u44 44) u64 64)⟩⟩,⟨⟨Z320,Z3738,Z320,Z320⟩,⟨Z1120,(R Z4853 u32 32),Z1120,Z1120⟩,⟨(R Z1920 u103 103),Z6038,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u49 Z2591 49),(R (R Z6940 u16 16) u80 80),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z491,(R Z4077 u32 32),Z491,Z491⟩,⟨Z1350,Z5066,Z1350,Z1350⟩,⟨Z2133,(R (R Z6315 u16 16) u80 80),Z2133,Z2133⟩,⟨(R u60 Z2949 60),(R (R Z7296 u16 16) u80 80),(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3355,(R (R Z7474 u16 16) u80 80),(R u65 Z65 65)⟩,⟨(R Z616 u80 80),Z4384,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u93 Z1528 93),(R Z5455 u32 32),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2307 45),(R Z6622 u40 40),(R u45 Z2307 45),(R u45 Z2307 45)⟩⟩,⟨⟨(R u65 Z239 65),Z3585,(R Z7758 u64 64),(R u65 Z239 65)⟩,⟨(R Z959 u20 20),(R Z4740 u32 32),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1811,(R Z5710 u32 32),Z1811,Z1811⟩,⟨(R u49 Z2490 49),(R Z6805 u64 64),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z353,Z3823,Z353,Z353⟩,⟨Z1167,Z4915,Z1167,Z1167⟩,⟨Z1960,Z6102,Z1960,Z1960⟩,⟨(R u84 Z2664 84),Z7064,(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨Z509,Z4123,Z509,Z509⟩,⟨Z1381,(R Z5116 u32 32),Z1381,Z1381⟩,⟨Z2174,(R (R (R Z6346 u16 16) u64 64) u80 80),Z2174,Z2174⟩,⟨(R u60 Z3007 60),(R Z7378 u44 44),(R u60 Z3007 60),(R u60 Z3007 60)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3424,(R Z7530 u64 64),(R u1 Z102 1)⟩,⟨Z714,(R Z4472 u32 32),Z714,Z714⟩,⟨(R u127 (R u93 Z1583 93) 127),Z5515,(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,⟨(R u45 Z2330 45),Z6682,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z275,Z3645,Z7783,Z275⟩,⟨(R u84 Z1024 84),Z4770,(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z1846,(R Z5823 u103 103),Z1846,Z1846⟩,⟨(R u113 Z2517 113),Z6851,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u1 Z408 1),Z3868,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R (R u24 (R Z1222 u20 20) 24) u32 32),Z4967,(R (R u24 (R Z1222 u20 20) 24) u32 32),(R (R u24 (R Z1222 u20 20) 24) u32 32)⟩,⟨Z1989,Z6162,Z1989,Z1989⟩,⟨(R u56 Z2750 56),(R (R Z7145 u40 40) u44 44),(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨Z531,Z4155,Z531,Z531⟩,⟨Z1407,Z5158,Z1407,Z1407⟩,⟨Z2207,Z6434,Z2207,Z2207⟩,⟨(R (R u60 (R Z3077 u44 44) 60) u64 64),(R (R Z7413 u16 16) u80 80),(R (R u60 (R Z3077 u44 44) 60) u64 64),(R (R u60 (R Z3077 u44 44) 60) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u127 Z3246 127),(R (R (R Z7445 u16 16) u40 40) u80 80),(R u65 Z20 65)⟩,⟨Z561,(R Z4211 u32 32),Z561,Z561⟩,⟨(R u84 Z1453 84),Z5242,(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨Z2235,Z6547,Z2235,Z2235⟩⟩,⟨⟨(R Z165 u20 20),Z3491,Z7688,(R Z165 u20 20)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z4531 u32 32),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5598 u32 32),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u45 Z2393 45),Z6755,(R u45 Z2393 45),(R u45 Z2393 45)⟩⟩,⟨⟨Z298,Z3710,(R Z7818 u44 44),Z298⟩,⟨(R u93 Z1083 93),Z4819,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1867,(R Z5998 u40 40),Z1867,Z1867⟩,⟨(R u113 Z2556 113),(R Z6880 u64 64),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z473,Z4027,Z473,Z473⟩,⟨Z1330,Z5024,Z1330,Z1330⟩,⟨Z2083,Z6270,Z2083,Z2083⟩,⟨(R u56 (R u24 Z2847 24) 56),(R (R Z7200 u16 16) u80 80),(R u56 (R u24 Z2847 24) 56),(R u56 (R u24 Z2847 24) 56)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3321,(R (R (R Z7462 u16 16) u40 40) u80 80),(R u1 Z37 1)⟩,⟨Z595,(R Z4328 u32 32),Z595,Z595⟩,⟨(R u93 Z1489 93),Z5298,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2286,Z6582,Z2286,Z2286⟩⟩,⟨⟨Z185,Z3563,(R Z7742 u40 40),Z185⟩,⟨(R u84 Z921 84),(R Z4632 u103 103),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨Z1761,(R (R Z5655 u32 32) u103 103),Z1761,Z1761⟩,⟨Z2466,(R (R Z6788 u16 16) u80 80),Z2466,Z2466⟩⟩,⟨⟨Z329,Z3760,Z329,Z329⟩,⟨Z1140,Z4870,Z1140,Z1140⟩,⟨Z1943,Z6050,Z1943,Z1943⟩,⟨(R u113 Z2605 113),(R (R Z6944 u16 16) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z497,Z4084,Z497,Z497⟩,⟨Z1356,(R Z5091 u32 32),Z1356,Z1356⟩,⟨Z2154,(R (R (R Z6322 u16 16) u44 44) u80 80),Z2154,Z2154⟩,⟨(R Z2971 u62 62),(R (R Z7301 u16 16) u80 80),(R Z2971 u62 62),(R Z2971 u62 62)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3372,(R (R Z7479 u16 16) u80 80),(R u65 Z69 65)⟩,⟨(R u45 (R u29 Z634 29) 45),Z4403,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1532 93),(R Z5459 u32 32),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2313 109),(R Z6642 u44 44),(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨Z255,Z3594,(R Z7770 u40 40),Z255⟩,⟨(R u84 Z969 84),Z4745,(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z1815,(R Z5718 u32 32),Z1815,Z1815⟩,⟨(R u49 Z2505 49),Z6815,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u24 Z365 24),Z3830,(R u24 Z365 24),(R u24 Z365 24)⟩,⟨Z1190,(R Z4926 u32 32),Z1190,Z1190⟩,⟨Z1964,Z6114,Z1964,Z1964⟩,⟨(R u49 Z2682 49),(R (R Z7072 u16 16) u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z513,Z4134,Z513,Z513⟩,⟨Z1385,Z5129,Z1385,Z1385⟩,⟨Z2178,Z6366,Z2178,Z2178⟩,⟨(R u127 Z3037 127),(R (R Z7398 u16 16) u80 80),(R u127 Z3037 127),(R u127 Z3037 127)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3433,(R Z7547 u44 44),(R u65 Z116 65)⟩,⟨(R Z720 u80 80),Z4496,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u93 Z1593 93),Z5527,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u45 Z2336 45),(R Z6698 u64 64),(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨Z282,Z3654,(R Z7790 u64 64),Z282⟩,⟨(R u84 Z1031 84),Z4775,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1850,(R Z5923 u40 40),Z1850,Z1850⟩,⟨Z2522,(R Z6857 u40 40),Z2522,Z2522⟩⟩,⟨⟨(R u65 Z440 65),Z3902,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1278,Z4979,Z1278,Z1278⟩,⟨Z1996,Z6182,Z1996,Z1996⟩,⟨Z2770,(R Z7154 u44 44),Z2770,Z2770⟩⟩,⟨⟨Z542,(R Z4160 u103 103),Z542,Z542⟩,⟨Z1411,(R Z5167 u103 103),Z1411,Z1411⟩,⟨(R Z2212 u44 44),(R Z6446 u64 64),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u126 Z3195 126),(R (R Z7418 u16 16) u80 80),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u127 (R Z3259 u125 125) 127),(R (R Z7449 u16 16) u80 80),(R u65 Z24 65)⟩,⟨Z565,(R Z4223 u103 103),Z565,Z565⟩,⟨(R u29 Z1469 29),(R Z5258 u32 32),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2239,Z6559,Z2239,Z2239⟩⟩,⟨⟨(R u84 Z173 84),Z3498,(R Z7698 u44 44),(R u84 Z173 84)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z4535 u32 32),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1730,(R Z5602 u32 32),Z1730,Z1730⟩,⟨(R u127 (R u109 Z2411 109) 127),(R (R Z6764 u16 16) u80 80),(R u127 (R u109 Z2411 109) 127),(R u127 (R u109 Z2411 109) 127)⟩⟩,⟨⟨Z309,Z3718,(R (R Z7826 u44 44) u64 64),Z309⟩,⟨(R u24 Z1098 24),Z4831,(R u24 Z1098 24),(R u24 Z1098 24)⟩,⟨Z1871,Z6006,Z1871,Z1871⟩,⟨(R u49 Z2577 49),(R Z6916 u64 64),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z477,Z4052,Z477,Z477⟩,⟨Z1337,Z5037,Z1337,Z1337⟩,⟨(R u45 Z2095 45),(R (R Z6295 u16 16) u80 80),(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨(R u113 Z2921 113),(R Z7247 u64 64),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3328,(R (R (R Z7466 u16 16) u40 40) u80 80),(R u1 Z41 1)⟩,⟨Z605,(R Z4340 u103 103),Z605,Z605⟩,⟨(R u93 Z1494 93),Z5431,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R Z2293 u124 124),Z6594,(R Z2293 u124 124),(R Z2293 u124 124)⟩⟩,⟨⟨Z194,Z3569,(R Z7746 u40 40),Z194⟩,⟨(R u84 Z925 84),Z4675,(R u84 Z925 84),(R u84 Z925 84)⟩,⟨Z1770,Z5667,Z1770,Z1770⟩,⟨Z2473,(R (R (R Z6792 u16 16) u64 64) u80 80),Z2473,Z2473⟩⟩,⟨⟨Z340,Z3764,Z340,Z340⟩,⟨(R Z1145 u88 88),Z4904,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R Z1948 u40 40),(R Z6070 u40 40),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u113 Z2615 113),(R Z6991 u64 64),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z501,(R Z4092 u103 103),Z501,Z501⟩,⟨Z1360,Z5097,Z1360,Z1360⟩,⟨(R Z2159 u44 44),(R (R Z6330 u16 16) u80 80),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u126 Z2989 126),(R (R Z7305 u16 16) u80 80),(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩⟩,⟨⟨⟨Z88,Z3382,(R (R Z7484 u16 16) u80 80),Z88⟩,⟨(R u109 (R u93 Z663 93) 109),(R Z4427 u32 32),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u126 (R u93 Z1536 93) 126),Z5476,(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,⟨(R u109 Z2318 109),Z6654,(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨Z262,Z3632,(R Z7774 u40 40),Z262⟩,⟨Z979,Z4755,Z979,Z979⟩,⟨Z1822,(R (R Z5726 u32 32) u103 103),Z1822,Z1822⟩,⟨(R u113 Z2509 113),Z6830,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z386,Z3854,Z386,Z386⟩,⟨(R Z1197 u88 88),Z4953,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z1968,Z6134,Z1968,Z1968⟩,⟨(R u113 Z2714 113),(R (R Z7076 u16 16) u80 80),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z519,Z4140,Z519,Z519⟩,⟨Z1392,(R Z5138 u32 32),Z1392,Z1392⟩,⟨Z2184,Z6386,Z2184,Z2184⟩,⟨(R u127 Z3044 127),(R (R (R Z7404 u16 16) u44 44) u80 80),(R u127 Z3044 127),(R u127 Z3044 127)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3451,(R Z7589 u40 40),(R u65 Z126 65)⟩,⟨Z741,(R Z4518 u32 32),Z741,Z741⟩,⟨(R Z1654 u88 88),(R Z5535 u32 32),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u126 (R u109 Z2358 109) 126),(R (R Z6716 u16 16) u80 80),(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩⟩,⟨⟨Z286,Z3674,(R (R Z7798 u40 40) u44 44),Z286⟩,⟨(R (R u84 Z1038 84) u88 88),Z4799,(R (R u84 Z1038 84) u88 88),(R (R u84 Z1038 84) u88 88)⟩,⟨Z1854,Z5954,Z1854,Z1854⟩,⟨(R u49 Z2528 49),(R Z6861 u40 40),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u65 Z452 65),Z3978,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u93 Z1292 93),(R Z4991 u32 32),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R Z2001 u40 40),(R Z6202 u40 40),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u126 Z2780 126),(R Z7169 u64 64),(R u126 Z2780 126),(R u126 Z2780 126)⟩⟩,⟨⟨Z546,Z4167,Z546,Z546⟩,⟨(R u60 Z1417 60),Z5210,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨Z2217,Z6499,Z2217,Z2217⟩,⟨(R u126 Z3199 126),(R (R (R Z7422 u16 16) u64 64) u80 80),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u127 (R u126 Z3293 126) 127),(R (R (R Z7454 u16 16) u44 44) u80 80),(R u65 Z28 65)⟩,⟨Z579,Z4235,Z579,Z579⟩,⟨(R u29 Z1475 29),(R Z5262 u32 32),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨Z2270,(R Z6566 u64 64),Z2270,Z2270⟩⟩,⟨⟨(R u84 Z177 84),Z3505,(R Z7707 u40 40),(R u84 Z177 84)⟩,⟨Z900,Z4595,Z900,Z900⟩,⟨Z1737,Z5619,Z1737,Z1737⟩,⟨(R u127 (R u109 Z2424 109) 127),(R (R Z6779 u16 16) u80 80),(R u127 (R u109 Z2424 109) 127),(R u127 (R u109 Z2424 109) 127)⟩⟩,⟨⟨Z316,Z3724,(R Z7839 u64 64),Z316⟩,⟨(R u24 Z1108 24),(R Z4849 u32 32),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R u45 Z1885 45),Z6022,(R u45 Z1885 45),(R u45 Z1885 45)⟩,⟨(R u49 Z2587 49),(R (R Z6936 u16 16) u80 80),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z484,Z4064,Z484,Z484⟩,⟨Z1345,Z5061,Z1345,Z1345⟩,⟨(R u109 Z2116 109),(R (R Z6307 u16 16) u80 80),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u113 Z2934 113),(R Z7267 u40 40),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3341,(R (R (R Z7470 u16 16) u44 44) u80 80),(R u1 Z45 1)⟩,⟨(R Z612 u80 80),(R Z4377 u32 32),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u29 Z1505 29),Z5438,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2299 45),(R (R Z6603 u40 40) u44 44),(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨(R u65 Z226 65),Z3575,(R Z7750 u44 44),(R u65 Z226 65)⟩,⟨Z934,Z4736,Z934,Z934⟩,⟨Z1789,(R Z5682 u103 103),Z1789,Z1789⟩,⟨(R Z2484 u80 80),Z6801,(R Z2484 u80 80),(R Z2484 u80 80)⟩⟩,⟨⟨(R Z349 u103 103),Z3774,(R Z349 u103 103),(R Z349 u103 103)⟩,⟨(R u24 Z1154 24),(R Z4910 u32 32),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z1953,Z6086,Z1953,Z1953⟩,⟨Z2628,(R Z7019 u44 44),Z2628,Z2628⟩⟩,⟨⟨Z505,Z4100,Z505,Z505⟩,⟨Z1370,Z5108,Z1370,Z1370⟩,⟨Z2164,(R (R Z6339 u16 16) u80 80),Z2164,Z2164⟩,⟨(R Z2996 u124 124),Z7351,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3401,(R (R (R Z7488 u16 16) u64 64) u80 80),(R u1 Z92 1)⟩,⟨(R Z693 u16 16),Z4452,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u29 Z1567 29),Z5509,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2324 109),Z6666,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z266,Z3639,(R Z7778 u44 44),Z266⟩,⟨(R u84 Z1017 84),(R Z4760 u103 103),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R (R Z1840 u40 40) u44 44),(R Z5738 u32 32),(R (R Z1840 u40 40) u44 44),(R (R Z1840 u40 40) u44 44)⟩,⟨(R u113 Z2513 113),(R Z6841 u44 44),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R Z402 u88 88),Z3861,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R u24 Z1204 24),Z4959,(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨Z1973,Z6146,Z1973,Z1973⟩,⟨(R Z2731 u125 125),(R (R Z7080 u16 16) u80 80),(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨Z525,(R Z4146 u32 32),Z525,Z525⟩,⟨Z1400,(R Z5142 u32 32),Z1400,Z1400⟩,⟨Z2188,(R Z6418 u40 40),Z2188,Z2188⟩,⟨(R u60 Z3061 60),(R (R Z7408 u16 16) u80 80),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3458,(R Z7598 u44 44),(R u65 Z130 65)⟩,⟨(R Z748 u16 16),(R (R Z4523 u32 32) u103 103),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R (R Z1658 u80 80) u88 88),Z5552,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u109 Z2362 109),Z6734,(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨Z290,Z3680,(R (R (R Z7802 u40 40) u44 44) u64 64),Z290⟩,⟨Z1042,(R Z4805 u103 103),Z1042,Z1042⟩,⟨Z1858,(R (R Z5971 u16 16) u80 80),Z1858,Z1858⟩,⟨(R u49 Z2532 49),(R Z6865 u44 44),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z462,Z3992,Z462,Z462⟩,⟨Z1307,Z4997,Z1307,Z1307⟩,⟨Z2069,Z6218,Z2069,Z2069⟩,⟨(R u56 Z2791 56),(R (R Z7191 u16 16) u80 80),(R u56 Z2791 56),(R u56 Z2791 56)⟩⟩,⟨⟨Z551,Z4194,Z551,Z551⟩,⟨Z1440,(R Z5224 u32 32),Z1440,Z1440⟩,⟨Z2222,Z6526,Z2222,Z2222⟩,⟨(R u126 (R Z3206 u125 125) 126),(R (R (R Z7437 u16 16) u44 44) u80 80),(R u126 (R Z3206 u125 125) 126),(R u126 (R Z3206 u125 125) 126)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41436 ok41436)
