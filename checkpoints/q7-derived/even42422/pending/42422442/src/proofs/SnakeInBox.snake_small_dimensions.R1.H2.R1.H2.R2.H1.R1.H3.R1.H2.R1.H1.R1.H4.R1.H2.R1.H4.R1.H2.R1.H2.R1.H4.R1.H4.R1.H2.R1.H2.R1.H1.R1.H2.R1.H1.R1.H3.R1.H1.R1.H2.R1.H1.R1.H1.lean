import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1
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
private def s24546 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 116558836432926) (lf 57349) (lf 57349)) (node (lf 1315106070263537668) (lf 1130531064315183192) (lf 1315106070263537668) (lf 1315106070263537668)) (node (lf 12249124504285601153036) (lf 15570108464) (lf 12249124504285601153036) (lf 12249124504285601153036)) (lf 140753663525096)) (node (node (lf 9731907719) (lf 698139315229851656) (lf 9731907719) (lf 9731907719)) (node (lf 1062952877763674276) (lf 17180983304) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 794713) (lf 17181769832) (lf 794713) (lf 794713)) (lf 141304157569248)) (node (node (lf 1187857) (lf 891797948303196180) (lf 1187857) (lf 1187857)) (node (lf 11437260579666835849238) (lf 82473304375316) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 843877) (lf 3342661)) (node (node (lf 1253401) (lf 2056240) (lf 1253401) (lf 1253401)) (node (lf 12819226783) (lf 13153894432) (lf 12819226783) (lf 12819226783)) (lf 15906726091) (lf 6420151563962208682000))) (node (node (node (lf 1409392645) (lf 1638472) (lf 1409392645) (lf 1409392645)) (node (lf 10847144912193109417990) (lf 135256306049140) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 183623408467982) (lf 1153030368606601272) (lf 183623408467982) (lf 183623408467982)) (lf 68727329169461)) (node (node (lf 80396297311661228071944203) (lf 698139315498287116) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 855780147877691534) (lf 891789696731316236) (lf 855780147877691534) (lf 855780147877691534)) (lf 123159866671304) (lf 3326217)) (node (node (lf 9731948680) (lf 91269867290656) (lf 9731948680) (lf 9731948680)) (node (lf 9076653869361651826838) (lf 107762072190996) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 7315693637) (lf 3391835)) (node (node (lf 48932092846101) (lf 1130537659237564472) (lf 48932092846101) (lf 48932092846101)) (node (lf 1026932878649892996) (lf 828752495148138532) (lf 1026932878649892996) (lf 1026932878649892996)) (lf 139104127639757) (lf 8855211853688846254096))) (node (node (node (lf 7231862348606289805445) (lf 100066161770526) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 12416491657) (lf 82472499068936) (lf 12416491657) (lf 12416491657)) (node (lf 64327135043605) (lf 130855037943876) (lf 64327135043605) (lf 64327135043605)) (lf 16577773750)) (node (node (lf 112709673787531) (lf 1062934733606715404) (lf 112709673787531) (lf 112709673787531)) (node (lf 16308936883) (lf 1108004264984903692) (lf 16308936883) (lf 16308936883)) (lf 2056415) (lf 3490079)) (node (node (lf 117108257235091) (lf 17181925408) (lf 117108257235091) (lf 117108257235091)) (node (lf 11584834534455200006170) (lf 7305658333195195957270) (lf 11584834534455200006170) (lf 11584834534455200006170)) (lf 7449944167) (lf 3260777)) (node (node (lf 828746454143238280) (lf 135253084823620) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 57730333745223) (lf 17181212708) (lf 57730333745223) (lf 57730333745223)) (lf 9298226494919463764140) (lf 9298077826646756917264))) (node (node (node (lf 11208351879) (lf 131952938975276) (lf 11208351879) (lf 11208351879)) (node (lf 15772016811) (lf 7969822176946659196936) (lf 15772016811) (lf 15772016811)) (node (lf 9003002018649834406036) (lf 1108004268877217862) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 141304224653533)) (node (node (lf 2080497675) (lf 882790748645785614) (lf 2080497675) (lf 2080497675)) (node (lf 101716973625493) (lf 1107993270002679822) (lf 101716973625493) (lf 101716973625493)) (lf 16980386013) (lf 3457327)) (node (node (lf 30238650327059) (lf 891803996086911014) (lf 30238650327059) (lf 30238650327059)) (node (lf 9224227824150015983770) (lf 1108004265655992342) (lf 9224227824150015983770) (lf 9224227824150015983770)) (lf 9076870068535266164902) (lf 3187075)) (node (node (lf 105014031999119) (lf 14496784472) (lf 105014031999119) (lf 105014031999119)) (node (lf 128107668906121) (lf 16510140454) (lf 128107668906121) (lf 128107668906121)) (lf 131407344877742) (lf 7379481339386699038744)))) (node (node (node (node (lf 1106053) (lf 98967589650476) (lf 1106053) (lf 1106053)) (node (lf 15369347237) (lf 1071984265065775208) (lf 15369347237) (lf 15369347237)) (node (lf 130306960629957) (lf 2015280) (lf 130306960629957) (lf 130306960629957)) (lf 16443662515)) (node (node (lf 84122371432581) (lf 85221278351368) (lf 84122371432581) (lf 84122371432581)) (node (lf 1433647) (lf 1108016359344553992) (lf 1433647) (lf 1433647)) (node (lf 729113) (lf 16510730350) (lf 729113) (lf 729113)) (lf 3187075)) (node (node (lf 18143082831881) (lf 138005219278868) (lf 18143082831881) (lf 18143082831881)) (node (lf 105015777091735) (lf 9932374036) (lf 105015777091735) (lf 105015777091735)) (lf 1925349) (lf 3359055)) (node (node (lf 48929945346069) (lf 130852286480432) (lf 48929945346069) (lf 48929945346069)) (node (lf 11953940565911115726917) (lf 14496235552) (lf 11953940565911115726917) (lf 11953940565911115726917)) (lf 15772246187) (lf 94567664025616))) (node (node (node (lf 4630683653) (lf 1966192) (lf 4630683653) (lf 4630683653)) (node (lf 12282290311) (lf 78074452492296) (lf 12282290311) (lf 12282290311)) (node (lf 1728595) (lf 130854232637496) (lf 1728595) (lf 1728595)) (lf 139104664461525)) (node (node (lf 11476787339) (lf 738675560435449868) (lf 11476787339) (lf 11476787339)) (node (lf 1071961176664227982) (lf 107761535320076) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 761939) (lf 3244301)) (node (node (lf 10134659219) (lf 107762541953056) (lf 10134659219) (lf 10134659219)) (node (lf 3825655861) (lf 129752305074196) (lf 3825655861) (lf 3825655861)) (lf 6778560549) (lf 3318163)) (node (node (lf 48932092846089) (lf 140754334187576) (lf 48932092846089) (lf 48932092846089)) (node (lf 598087) (lf 101166076067876) (lf 598087) (lf 598087)) (lf 132507057823949) (lf 7379481334988652527632))) (node (node (node (lf 2617319431) (lf 116558836432926) (lf 2617319431) (lf 2617319431)) (node (lf 101166211170440) (lf 882780298318970888) (lf 101166211170440) (lf 101166211170440)) (node (lf 134704738771155) (lf 8560262135479863541828) (lf 134704738771155) (lf 134704738771155)) (lf 7852466233)) (node (node (lf 112711552868493) (lf 1098963530625744908) (lf 112711552868493) (lf 112711552868493)) (node (lf 1482805) (lf 747675606019473422) (lf 1482805) (lf 1482805)) (lf 1728667) (lf 3178789)) (node (node (lf 117110136316053) (lf 1130512369127571492) (lf 117110136316053) (lf 117110136316053)) (node (lf 1548443) (lf 101165136543766) (lf 1548443) (lf 1548443)) (lf 7449927719) (lf 3178861)) (node (node (lf 1269787) (lf 13288824902) (lf 1269787) (lf 1269787)) (node (lf 48933166948361) (lf 972868784883105830) (lf 48933166948361) (lf 48933166948361)) (lf 7584210991) (lf 94568200896536))) (node (node (node (lf 13356032135) (lf 131953073193006) (lf 13356032135) (lf 13356032135)) (node (lf 26941055082509) (lf 7969876220142187741192) (lf 26941055082509) (lf 26941055082509)) (node (lf 5973368903) (lf 1153051260267364422) (lf 5973368903) (lf 5973368903)) (lf 9445872513900345000124)) (node (node (lf 96216999387275) (lf 1044920335231418382) (lf 96216999387275) (lf 96216999387275)) (node (lf 134702322458773) (lf 118756785979406) (lf 134702322458773) (lf 134702322458773)) (lf 15101321375) (lf 3309873)) (node (node (lf 100615582834835) (lf 1044926383417786406) (lf 100615582834835) (lf 100615582834835)) (node (lf 8389107757) (lf 1062939679260966944) (lf 8389107757) (lf 8389107757)) (lf 132506789404873) (lf 3416479)) (node (node (lf 999903581552459918) (lf 16846225512) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1044953874296258696) (lf 1153049059096592422) (lf 1044953874296258696) (lf 1044953874296258696)) (lf 62129856913457) (lf 7379517368183718068248)))) (node (node (node (node (lf 1204359) (lf 100067235512366) (lf 1204359) (lf 1204359)) (node (lf 125906229502117) (lf 135255500742760) (lf 125906229502117) (lf 125906229502117)) (node (lf 990904631520952460) (lf 1071975465952673840) (lf 990904631520952460) (lf 990904631520952460)) (lf 9224480056519836713138)) (node (node (lf 13490004101) (lf 10402988040) (lf 13490004101) (lf 13490004101)) (node (lf 61026184060943) (lf 76969035431948) (lf 61026184060943) (lf 61026184060943)) (node (lf 5973385241) (lf 2097398) (lf 5973385241) (lf 5973385241)) (lf 3350935)) (node (node (lf 26939175837705) (lf 882790749182656534) (lf 26939175837705) (lf 26939175837705)) (node (lf 135802102669463) (lf 90169885884436) (lf 135802102669463) (lf 135802102669463)) (lf 1990891) (lf 3375445)) (node (node (lf 31337759301641) (lf 1130511270958104632) (lf 31337759301641) (lf 31337759301641)) (node (lf 11953940565911115702276) (lf 16375513120) (lf 11953940565911115702276) (lf 11953940565911115702276)) (lf 68727060930637) (lf 123154966773776))) (node (node (node (lf 11074084997) (lf 138552156323916) (lf 11074084997) (lf 11074084997)) (node (lf 127005875364007) (lf 81372987424776) (lf 127005875364007) (lf 127005875364007)) (node (lf 16309182611) (lf 8781623057767711047736) (lf 16309182611) (lf 16309182611)) (lf 1135041812513980596)) (node (node (lf 1155085) (lf 828747552983023628) (lf 1155085) (lf 1155085)) (node (lf 62125695672337) (lf 1107994369380106252) (lf 62125695672337) (lf 62125695672337)) (lf 1558296054108602394) (lf 3195157)) (node (node (lf 14161207443) (lf 2056224) (lf 14161207443) (lf 14161207443)) (node (lf 12416639157) (lf 17181081620) (lf 12416639157) (lf 12416639157)) (lf 15638241445) (lf 3490145)) (node (node (lf 119307280507029) (lf 16845930564) (lf 119307280507029) (lf 119307280507029)) (node (lf 13423403142) (lf 8707755005684329529380) (lf 13423403142) (lf 13423403142)) (lf 132507057627309) (lf 9297969740255699828752))) (node (node (node (lf 2617434119) (lf 6641611587432091074604) (lf 2617434119) (lf 2617434119)) (node (lf 127555698213000) (lf 1044909887320227848) (lf 127555698213000) (lf 127555698213000)) (node (lf 134705007239381) (lf 118760544075846) (lf 134705007239381) (lf 134705007239381)) (lf 2072827)) (node (node (lf 7527046280383705464964) (lf 698139315632504846) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 64324987297813) (lf 90169483231246) (lf 64324987297813) (lf 64324987297813)) (lf 6510321749) (lf 3309861)) (node (node (lf 954862087250813074) (lf 1044925283906158628) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 1564827) (lf 1153030366324899862) (lf 1564827) (lf 1564827)) (lf 15638257863) (lf 3375473)) (node (node (lf 1269907) (lf 1044943975603830854) (lf 1269907) (lf 1269907)) (node (lf 128106595147973) (lf 7969876236634862157862) (lf 128106595147973) (lf 128106595147973)) (lf 909359) (lf 116558433779736))) (node (node (node (lf 40133852274697) (lf 138550545711156) (lf 40133852274697) (lf 40133852274697)) (node (lf 95119232770189) (lf 8560181037701221892104) (lf 95119232770189) (lf 95119232770189)) (node (lf 188022394601494) (lf 130856380121176) (lf 188022394601494) (lf 188022394601494)) (lf 25636487230)) (node (node (lf 96217938911371) (lf 138005219229710) (lf 96217938911371) (lf 96217938911371)) (node (lf 9002839869819446395028) (lf 134149948997646) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 193520556802080) (lf 3309881)) (node (node (lf 100615985488019) (lf 135251071557670) (lf 100615985488019) (lf 100615985488019)) (node (lf 4228309039) (lf 1071947978161569824) (lf 4228309039) (lf 4228309039)) (lf 16175145189) (lf 3359103)) (node (node (lf 53328528793617) (lf 16846274670) (lf 53328528793617) (lf 53328528793617)) (node (lf 7181279307) (lf 1062950674377408560) (lf 7181279307) (lf 7181279307)) (lf 1657386792662138928) (lf 123155503644696)))) (node (node (node (node (lf 872488965) (lf 1474612) (lf 872488965) (lf 872488965)) (node (lf 1324087980348203014) (lf 1130537662861443182) (lf 1324087980348203014) (lf 1324087980348203014)) (node (lf 1062970472097415308) (lf 140753058463792) (lf 1062970472097415308) (lf 1062970472097415308)) (lf 8389566549)) (node (node (lf 13490135177) (lf 1071941932593037320) (lf 13490135177) (lf 13490135177)) (node (lf 96218744414351) (lf 7305649320498383061004) (lf 96218744414351) (lf 96218744414351)) (lf 123709622493385) (lf 3178761)) (node (node (lf 79724123619464) (lf 972862741730230294) (lf 79724123619464) (lf 79724123619464)) (node (lf 7010591510958326464662) (lf 101165002326036) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 7852597349) (lf 3424599)) (node (node (lf 31338296188949) (lf 16845832248) (lf 31338296188949) (lf 31338296188949)) (node (lf 125908377247941) (lf 140751984590880) (lf 125908377247941) (lf 125908377247941)) (lf 110016824881924623630630988) (lf 7379409277394614468624))) (node (node (node (lf 13221601413) (lf 6715398556030482104350) (lf 13221601413) (lf 13221601413)) (node (lf 15637733541) (lf 675614713043927048) (lf 15637733541) (lf 15637733541)) (node (lf 64327403610181) (lf 9002902928456405270596) (lf 64327403610181) (lf 64327403610181)) (lf 16577872102)) (node (node (lf 9887797121270329483274) (lf 10403020812) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 1369155862660481040) (lf 130851279847436) (lf 1369155862660481040) (lf 1369155862660481040)) (lf 2056413) (lf 3490073)) (node (node (lf 10182981044251920580612) (lf 134150821412896) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 101717040857240) (lf 828744798566613014) (lf 101717040857240) (lf 101717040857240)) (lf 16443547845) (lf 3309923)) (node (node (lf 101715094446217) (lf 1071964473856475204) (lf 101715094446217) (lf 101715094446217)) (node (lf 1646665) (lf 129753378816036) (lf 1646665) (lf 1646665)) (lf 9298240007368016167116) (lf 123154966773776))) (node (node (node (lf 10134560903) (lf 8855220876281263800364) (lf 10134560903) (lf 10134560903)) (node (lf 11745468587) (lf 7305658325498614562824) (lf 11745468587) (lf 11745468587)) (node (lf 134704738771093) (lf 134153707094086) (lf 134704738771093) (lf 134704738771093)) (lf 1711436585663037500)) (node (node (lf 1171471) (lf 747682759824424974) (lf 1171471) (lf 1171471)) (node (lf 101716973740181) (lf 972855590743572494) (lf 101716973740181) (lf 101716973740181)) (lf 8389369941) (lf 3227943)) (node (node (lf 1237015) (lf 135250937339940) (lf 1237015) (lf 1237015)) (node (lf 2056371) (lf 130851950936086) (lf 2056371) (lf 2056371)) (lf 16040911015) (lf 3375481)) (node (node (lf 10551681742394114621454) (lf 1098987171132375110) (lf 10551681742394114621454) (lf 10551681742394114621454)) (node (lf 128106595147913) (lf 127554489745446) (lf 128106595147913) (lf 128106595147913)) (lf 1080995317913796782) (lf 86871619387416))) (node (node (node (lf 9740205143286557491204) (lf 9298113886230101524552) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 130304812884133) (lf 129751499767816) (lf 130304812884133) (lf 130304812884133)) (node (lf 5973385289) (lf 129757942218856) (lf 5973385289) (lf 5973385289)) (lf 141304224686305)) (node (node (lf 783705509597364358) (lf 85222083526676) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 31339772698647) (lf 1153040261392826382) (lf 31339772698647) (lf 31339772698647)) (lf 123709958095064) (lf 3178821)) (node (node (lf 819742003801809042) (lf 138001863180336) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 516143) (lf 12348489760) (lf 516143) (lf 516143)) (lf 1925227) (lf 3473791)) (node (node (lf 1351717) (lf 2056438) (lf 1351717) (lf 1351717)) (node (lf 128656552321162) (lf 1062958370958917680) (lf 128656552321162) (lf 128656552321162)) (lf 141303419347177) (lf 98966650126366))))) (node (node (node (node (node (lf 90117) (lf 131951999451166) (lf 90117) (lf 90117)) (node (lf 10773348927599370608644) (lf 135254427000920) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 130305886871749) (lf 15838576688) (lf 130305886871749) (lf 130305886871749)) (lf 1990771)) (node (node (lf 110510650499207) (lf 698140414741495816) (lf 110510650499207) (lf 110510650499207)) (node (lf 1062944631225090188) (lf 8560262102494514708488) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 6510288921) (lf 130857722298476) (lf 6510288921) (lf 6510288921)) (lf 17248944352)) (node (node (lf 9346855575561) (lf 1130512368053829652) (lf 9346855575561) (lf 9346855575561)) (node (lf 101717107957927) (lf 7969669061156398088212) (lf 101717107957927) (lf 101717107957927)) (lf 876647) (lf 3391821)) (node (node (lf 18143619768341) (lf 138003205521456) (lf 18143619768341) (lf 18143619768341)) (node (lf 105015575691422) (lf 1044942872669356064) (lf 105015575691422) (lf 105015575691422)) (lf 15906726059) (lf 83572547584016))) (node (node (node (lf 2483134469) (lf 1671244) (lf 2483134469) (lf 2483134469)) (node (lf 12282355879) (lf 138005220065396) (lf 12282355879) (lf 12282355879)) (node (lf 183625824419854) (lf 118759604551736) (lf 183625824419854) (lf 183625824419854)) (lf 139104664576213)) (node (node (lf 9597722763) (lf 1130484879725854732) (lf 9597722763) (lf 9597722763)) (node (lf 1071961176664260774) (lf 9395634188) (lf 1071961176664260774) (lf 1071961176664260774)) (lf 123159866671256) (lf 3490059)) (node (node (lf 9731932296) (lf 137999849668640) (lf 9731932296) (lf 9731932296)) (node (lf 9076653868811560468630) (lf 108861583835156) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 7315693605) (lf 3440987)) (node (node (lf 31338296188937) (lf 135252279517240) (lf 31338296188937) (lf 31338296188937)) (node (lf 1026937276696404100) (lf 891802890870849572) (lf 1026937276696404100) (lf 1026937276696404100)) (lf 139104127639725) (lf 9297933711458680799248))) (node (node (node (lf 1105927) (lf 7527091324072197799966) (lf 1105927) (lf 1105927)) (node (lf 15637880997) (lf 7969669054559328321544) (lf 15637880997) (lf 15637880997)) (node (lf 102762974726248130400632900) (lf 134153572876356) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 135805928259766)) (node (node (lf 112711552835723) (lf 1130533258238197772) (lf 112711552835723) (lf 112711552835723)) (node (lf 12282388627) (lf 1153040261258608652) (lf 12282388627) (lf 12282388627)) (lf 1826971) (lf 3178785)) (node (node (lf 117110136283283) (lf 828752501791981604) (lf 117110136283283) (lf 117110136283283)) (node (lf 1564861) (lf 91269531746326) (lf 1564861) (lf 1564861)) (lf 7047274567) (lf 3309929)) (node (node (lf 972861642219094152) (lf 138005219672132) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 48933166964745) (lf 8707836070477622345764) (lf 48933166964745) (lf 48933166964745)) (lf 9298240007367613317292) (lf 9298113855443775946768))) (node (node (node (lf 13355835527) (lf 9298077842039919706156) (lf 13355835527) (lf 13355835527)) (node (lf 1053937981860438154) (lf 8707691939896383438856) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 9002984002601856041108) (lf 1153040265150922822) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 141304224653501)) (node (node (lf 3154370575) (lf 891797947900542990) (lf 3154370575) (lf 3154370575)) (node (lf 134702591025317) (lf 108861181181966) (lf 134702591025317) (lf 134702591025317)) (lf 14832804045) (lf 3178801)) (node (node (lf 3691241495) (lf 1130512369261789222) (lf 3691241495) (lf 3691241495)) (node (lf 1548349) (lf 1108016360284078102) (lf 1548349) (lf 1548349)) (lf 1908841) (lf 3219847)) (node (node (lf 855771350710796430) (lf 16846094424) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1044953874296258756) (lf 17181229094) (lf 1044953874296258756) (lf 1044953874296258756)) (lf 1974385) (lf 98966247473176)))) (node (node (node (node (lf 1138821) (lf 1409068) (lf 1138821) (lf 1138821)) (node (lf 12148056197) (lf 1130534363923857512) (lf 12148056197) (lf 12148056197)) (node (lf 121509793800333) (lf 2097200) (lf 121509793800333) (lf 121509793800333)) (lf 16577880275)) (node (node (lf 9731907717) (lf 828747552714588168) (lf 9731907717) (lf 9731907717)) (node (lf 26941189349415) (lf 78074720927756) (lf 26941189349415) (lf 26941189349415)) (node (lf 6510288981) (lf 17181818990) (lf 6510288981) (lf 6510288981)) (lf 3195139)) (node (node (lf 26939175854089) (lf 85222217744406) (lf 26939175854089) (lf 26939175854089)) (node (lf 135802505339063) (lf 972858889278324756) (lf 135802505339063) (lf 135802505339063)) (lf 1990885) (lf 3457359)) (node (node (lf 18143619768329) (lf 138005084799024) (lf 18143619768329) (lf 18143619768329)) (node (lf 11953868503918762827780) (lf 15570108448) (lf 11953868503918762827780) (lf 11953868503918762827780)) (lf 9224444023324234301610) (lf 95667175669776))) (node (node (node (lf 4630814725) (lf 2064508) (lf 4630814725) (lf 4630814725)) (node (lf 15503646887) (lf 5534689829625983565832) (lf 15503646887) (lf 15503646887)) (node (lf 696403) (lf 134152767569976) (lf 696403) (lf 696403)) (lf 139104664461493)) (node (node (lf 13624270987) (lf 1130493675819008012) (lf 13624270987) (lf 13624270987)) (node (lf 26941189365777) (lf 1107993269868462092) (lf 26941189365777) (lf 26941189365777)) (lf 761931) (lf 3162383)) (node (node (lf 12013707411) (lf 108862053597216) (lf 12013707411) (lf 12013707411)) (node (lf 3825655833) (lf 130851816718356) (lf 3825655833) (lf 3825655833)) (lf 15906709733) (lf 3375457)) (node (node (lf 84628054252200188107210772) (lf 891820488761327684) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 4899528711) (lf 8707691955289546227748) (lf 4899528711) (lf 4899528711)) (lf 132507057823917) (lf 8855220860888101011472))) (node (node (node (lf 4764803079) (lf 123155906297886) (lf 4764803079) (lf 4764803079)) (node (lf 127555698213028) (lf 891787497707929608) (lf 127555698213028) (lf 127555698213028)) (node (lf 119311307530389) (lf 1108004268743000132) (lf 119311307530389) (lf 119311307530389)) (lf 7047159865)) (node (node (lf 112711552835717) (lf 1130537656284774412) (lf 112711552835717) (lf 112711552835717)) (node (lf 31339638464533) (lf 78068547059726) (lf 31339638464533) (lf 31339638464533)) (lf 2056395) (lf 3195173)) (node (node (lf 117110136283269) (lf 11006148635) (lf 117110136283269) (lf 117110136283269)) (node (lf 2056381) (lf 8781478923887937257494) (lf 2056381) (lf 2056381)) (lf 6912794663) (lf 3195245)) (node (node (lf 253979) (lf 16845946950) (lf 253979) (lf 253979)) (node (lf 57729259970569) (lf 101166210285606) (lf 57729259970569) (lf 57729259970569)) (lf 7584210991) (lf 1245208))) (node (node (node (lf 7305658333200028598407) (lf 8855392014166615818286) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 59926672416805) (lf 8560172030501967134728) (lf 59926672416805) (lf 59926672416805)) (node (lf 5973270551) (lf 1153055658313941062) (lf 5973270551) (lf 5973270551)) (lf 9445872513899808129212)) (node (node (lf 87420906365063) (lf 1071941932995690510) (lf 87420906365063) (lf 87420906365063)) (node (lf 6936804533563976614036) (lf 127552879132686) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 1843297) (lf 3391797)) (node (node (lf 87421443301511) (lf 1130531060959739942) (lf 87421443301511) (lf 87421443301511)) (node (lf 12685058221) (lf 91262686642208) (lf 12685058221) (lf 12685058221)) (lf 16175145191) (lf 3441021)) (node (node (lf 8191210140077751713934) (lf 15838961772) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1044953874296242312) (lf 12348489776) (lf 1044953874296242312) (lf 1044953874296242312)) (lf 62129722695729) (lf 109961363914776)))) (node (node (node (node (lf 1204363) (lf 1425454) (lf 1204363) (lf 1204363)) (node (lf 125905692565637) (lf 138005219967080) (lf 125905692565637) (lf 125905692565637)) (node (lf 1062962225558880396) (lf 1098997064119550000) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 2007157)) (node (node (lf 10268844169) (lf 16845438984) (lf 10268844169) (lf 10268844169)) (node (lf 61026049777679) (lf 9395503116) (lf 61026049777679) (lf 61026049777679)) (node (lf 6510288969) (lf 1108013066178330712) (lf 6510288969) (lf 6510288969)) (lf 3416479)) (node (node (lf 26940249612301) (lf 891797948437413910) (lf 26940249612301) (lf 26940249612301)) (node (lf 135801968418983) (lf 91269397528596) (lf 135801968418983) (lf 135801968418983)) (lf 133056612319460) (lf 3391829)) (node (node (lf 48929945346057) (lf 891813891691561016) (lf 48929945346057) (lf 48929945346057)) (node (lf 117111747322053) (lf 2015264) (lf 117111747322053) (lf 117111747322053)) (lf 68727060930605) (lf 131951059927056))) (node (node (node (lf 13221568645) (lf 131955623329876) (lf 13221568645) (lf 13221568645)) (node (lf 1035927981531652230) (lf 7969660047360073564168) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 133055135768722) (lf 108864805060676) (lf 133055135768722) (lf 133055135768722)) (lf 1135041812513849524)) (node (node (lf 42334217707533) (lf 1130504670935449612) (lf 42334217707533) (lf 42334217707533)) (node (lf 1369121227842879504) (lf 118756651761676) (lf 1369121227842879504) (lf 1369121227842879504)) (lf 1827037) (lf 3277077)) (node (node (lf 7748434236364146507923) (lf 118757658394656) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 101717107974297) (lf 1153049057888632852) (lf 101717107974297) (lf 101717107974297)) (lf 16443613413) (lf 3514795)) (node (node (lf 101715094462601) (lf 972885282054144068) (lf 101715094462601) (lf 101715094462601)) (node (lf 126457260597382) (lf 1153030367264423972) (lf 126457260597382) (lf 126457260597382)) (lf 139104127590605) (lf 109960827043856))) (node (node (node (lf 4764917767) (lf 95669054717996) (lf 4764917767) (lf 4764917767)) (node (lf 127555698196616) (lf 1062924286098145288) (lf 127555698196616) (lf 127555698196616)) (node (lf 121510599237781) (lf 127556637229126) (lf 121510599237781) (lf 121510599237781)) (lf 2056435)) (node (node (lf 918828891648401546) (lf 698140415144149006) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 93089501971846011145191444) (lf 91268994875406) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (lf 6510321741) (lf 3326245)) (node (node (lf 7822230218758660702340) (lf 1062939682415673380) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 2056383) (lf 118757322850326) (lf 2056383) (lf 2056383)) (lf 15638257831) (lf 3457393)) (node (node (lf 1269899) (lf 1130531063107223622) (lf 1269899) (lf 1269899)) (node (lf 110514274869385) (lf 108862791794726) (lf 110514274869385) (lf 110514274869385)) (lf 132507192090799) (lf 131951596797976))) (node (node (node (lf 9739988966106397196292) (lf 131953610063926) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 130303739125925) (lf 1153030365385375752) (lf 130303739125925) (lf 130303739125925)) (node (lf 188022394503190) (lf 134154915053656) (lf 188022394503190) (lf 188022394503190)) (lf 3129406)) (node (node (lf 96217938911367) (lf 140747891392526) (lf 96217938911367) (lf 96217938911367)) (node (lf 9002857884217955877012) (lf 17181032462) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 193520556769312) (lf 3391803)) (node (node (lf 100615985488007) (lf 138005219426342) (lf 100615985488007) (lf 100615985488007)) (node (lf 4228309023) (lf 393248) (lf 4228309023) (lf 4228309023)) (lf 15638241481) (lf 3383707)) (node (node (lf 53328528744465) (lf 16375832692) (lf 53328528744465) (lf 53328528744465)) (node (lf 614411) (lf 13153894448) (lf 614411) (lf 614411)) (lf 132507192107241) (lf 131951596797976)))) (node (node (node (node (lf 1409359877) (lf 131953475846196) (lf 1409359877) (lf 1409359877)) (node (lf 1324114369164197927) (lf 135255903395950) (lf 1324114369164197927) (lf 1324114369164197927)) (node (lf 7449698375) (lf 17181884464) (lf 7449698375) (lf 7449698375)) (lf 8389566517)) (node (node (lf 7379382255801213173892) (lf 1098963530357309448) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 105015105872015) (lf 90169349013516) (lf 105015105872015) (lf 105015105872015)) (lf 123709622493337) (lf 3211529)) (node (node (lf 79724123619464) (lf 1130531059885998102) (lf 79724123619464) (lf 79724123619464)) (node (lf 9076653869361651925158) (lf 7969822183543728963604) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 7047258181) (lf 3473751)) (node (node (lf 48930482233365) (lf 1130531062167699512) (lf 48930482233365) (lf 48930482233365)) (node (lf 117111747289221) (lf 140753326932000) (lf 117111747289221) (lf 117111747289221)) (lf 110016382146554406048989228) (lf 6420241635954756255760))) (node (node (node (lf 11074183301) (lf 95668115193886) (lf 11074183301) (lf 11074183301)) (node (lf 12416508041) (lf 6124994647185017716744) (lf 12416508041) (lf 12416508041)) (node (lf 48933972254741) (lf 118760409858116) (lf 48933972254741) (lf 48933972254741)) (lf 135805928259766)) (node (node (lf 9887797121270128132100) (lf 16845471756) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 3691421747) (lf 134149814779916) (lf 3691421747) (lf 3691421747)) (lf 1810587) (lf 3359007)) (node (node (lf 83418980840614172431630340) (lf 138005084799008) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 516157) (lf 10066591766) (lf 516157) (lf 516157)) (lf 16443547813) (lf 3342691)) (node (node (lf 119307280490633) (lf 1130534361507938372) (lf 119307280490633) (lf 119307280490633)) (node (lf 48933166964805) (lf 130852890460196) (lf 48933166964805) (lf 48933166964805)) (lf 9298240007368016167084) (lf 131951059927056))) (node (node (node (lf 11208302727) (lf 7527082324569524437036) (lf 11208302727) (lf 11208302727)) (node (lf 11611234443) (lf 91268592222216) (lf 11611234443) (lf 11611234443)) (node (lf 134704470204565) (lf 16510402630) (lf 134704470204565) (lf 134704470204565)) (lf 1711436585662906428)) (node (node (lf 2080514063) (lf 85221681004558) (lf 2080514063) (lf 2080514063)) (node (lf 134702322573477) (lf 1071934784022118414) (lf 134702322573477) (lf 134702322573477)) (lf 8389369933) (lf 3260711)) (node (node (lf 30238247673875) (lf 140748495478820) (lf 30238247673875) (lf 30238247673875)) (node (lf 1400987) (lf 16510009366) (lf 1400987) (lf 1400987)) (lf 16577781959) (lf 3408249)) (node (node (lf 10551816850933027127318) (lf 1130537660177088582) (lf 10551816850933027127318) (lf 10551816850933027127318)) (node (lf 128107668906181) (lf 129753513033766) (lf 128107668906181) (lf 128107668906181)) (lf 1080995317913796782) (lf 7379409281792660979736))) (node (node (node (lf 9740205143287027277830) (lf 9298239993616737894484) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 130303739076749) (lf 130851011411976) (lf 130303739076749) (lf 130303739076749)) (node (lf 729173) (lf 130857453863016) (lf 729173) (lf 729173)) (lf 141304157569248)) (node (node (lf 783713206245908618) (lf 738675560972320788) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 30239992635415) (lf 1153049057485979662) (lf 30239992635415) (lf 30239992635415)) (lf 140752589668572) (lf 3195205)) (node (node (lf 819738705199775878) (lf 108862053597232) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 516127) (lf 972878680487821344) (lf 516127) (lf 516127)) (lf 7449976939) (lf 3506559)) (node (node (lf 1315079681447600132) (lf 2097307) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 1679437) (lf 135253218345008) (lf 1679437) (lf 1679437)) (lf 132507124990184) (lf 100066161770526))))) (node (node (node (node (node (lf 90119) (lf 138549069316126) (lf 90119) (lf 90119)) (node (lf 12148121765) (lf 138005219835992) (lf 12148121765) (lf 12148121765)) (node (lf 112713566560397) (lf 15972810800) (lf 112713566560397) (lf 112713566560397)) (lf 16577896691)) (node (node (lf 10268778631) (lf 85221278220296) (lf 10268778631) (lf 10268778631)) (node (lf 1062952877763674252) (lf 1108004264716468232) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 729161) (lf 134156257230956) (lf 729161) (lf 729161)) (lf 141304157569248)) (node (node (lf 18143082831885) (lf 10403086356) (lf 18143082831885) (lf 18143082831885)) (node (lf 101717107957911) (lf 1107967981637517332) (lf 101717107957911) (lf 101717107957911)) (lf 1594336947366314084) (lf 3457357)) (node (node (lf 13745439023113) (lf 127553751547952) (lf 13745439023113) (lf 13745439023113)) (node (lf 1613893) (lf 13288128544) (lf 1613893) (lf 1613893)) (lf 16040943819) (lf 7379382255796850196496))) (node (node (node (lf 4630618117) (lf 1736788) (lf 4630618117) (lf 4630618117)) (node (lf 11745419399) (lf 17181884571) (lf 11745419399) (lf 11745419399)) (node (lf 183625824387086) (lf 127555697705016) (lf 183625824387086) (lf 183625824387086)) (lf 139104664576181)) (node (node (lf 11476770955) (lf 698140415009931276) (lf 11476770955) (lf 11476770955)) (node (lf 1071952929991475342) (lf 972854491231944716) (lf 1071952929991475342) (lf 1071952929991475342)) (lf 119311240331416) (lf 3522827)) (node (node (lf 1204243) (lf 10402267168) (lf 1204243) (lf 1204243)) (node (lf 1515577) (lf 1153030366190682132) (lf 1515577) (lf 1515577)) (lf 7852564549) (lf 3473755)) (node (node (lf 48930482233353) (lf 138005219573816) (lf 48930482233353) (lf 48930482233353)) (node (lf 1026937276964839556) (lf 11006246948) (lf 1026937276964839556) (lf 1026937276964839556)) (lf 130307900154029) (lf 6715398548333900709904))) (node (node (node (lf 1006706695) (lf 9297978755151535980574) (lf 1006706695) (lf 1006706695)) (node (lf 15637717129) (lf 1107967980832210952) (lf 15637717129) (lf 15637717129)) (node (lf 102762974726248130400632852) (lf 16510386244) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 7852597337)) (node (node (lf 95117487743109) (lf 1071941932861472780) (lf 95117487743109) (lf 95117487743109)) (node (lf 16308953267) (lf 1153052355886694412) (lf 16308953267) (lf 16308953267)) (lf 1728715) (lf 3211553)) (node (node (lf 99516071190661) (lf 882795697320525860) (lf 99516071190661) (lf 99516071190661)) (node (lf 1548467) (lf 10066722838) (lf 1548467) (lf 1548467)) (lf 7047274535) (lf 3342697)) (node (node (lf 972878684850667656) (lf 140750642962500) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 57729259986953) (lf 1153049058962374692) (lf 57729259986953) (lf 57729259986953)) (lf 1957999) (lf 9298239956233342550032))) (node (node (node (lf 11208417415) (lf 100067235512366) (lf 11208417415) (lf 11208417415)) (node (lf 1417261) (lf 7305793433487435923464) (lf 1417261) (lf 1417261)) (node (lf 9003002017000365523092) (lf 9003056051943247773766) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 139104664527037)) (node (node (lf 81604190059559036492267526) (lf 10403037198) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 134702591025301) (lf 1107994369514323982) (lf 134702591025301) (lf 134702591025301)) (lf 16980353237) (lf 3211569)) (node (node (lf 84022336846697872777953286) (lf 11141341222) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 4094074925) (lf 90163174998048) (lf 4094074925) (lf 4094074925)) (lf 7584161865) (lf 3375485)) (node (node (lf 999886538786652302) (lf 15570108443) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 972888033719779464) (lf 8781623047872106397734) (lf 972888033719779464) (lf 972888033719779464)) (lf 62129856946281) (lf 7379508360984463310872)))) (node (node (node (node (lf 1204357) (lf 112161729380396) (lf 1204357) (lf 1204357)) (node (lf 15369412773) (lf 1099005862830047336) (lf 15369412773) (lf 15369412773)) (node (lf 130305886822541) (lf 1044953867785797680) (lf 130305886822541) (lf 130305886822541)) (lf 16577880243)) (node (node (lf 110510650499205) (lf 882790748243132424) (lf 110510650499205) (lf 110510650499205)) (node (lf 26941189316623) (lf 82472767504396) (lf 26941189316623) (lf 26941189316623)) (node (lf 53332287332377) (lf 16510779508) (lf 53332287332377) (lf 53332287332377)) (lf 3219847)) (node (node (lf 26940249612303) (lf 738675561106538518) (lf 26940249612303) (lf 26940249612303)) (node (lf 101717107859607) (lf 1062930883167911956) (lf 101717107859607) (lf 101717107859607)) (lf 1925351) (lf 3490127)) (node (node (lf 31338296188951) (lf 16846340144) (lf 31338296188951) (lf 31338296188951)) (node (lf 11953940561512800755716) (lf 15838576672) (lf 11953940561512800755716) (lf 11953940561512800755716)) (lf 1941613) (lf 1179664))) (node (node (node (lf 9463472261) (lf 116561923440716) (lf 9463472261) (lf 9463472261)) (node (lf 15503515783) (lf 666607513789169672) (lf 15503515783) (lf 15503515783)) (node (lf 16309199059) (lf 16510287928) (lf 16309199059) (lf 16309199059)) (lf 139104664330421)) (node (node (lf 13624500363) (lf 747682759690207244) (lf 13624500363) (lf 13624500363)) (node (lf 62125695688749) (lf 108861046964236) (lf 62125695688749) (lf 62125695688749)) (lf 680011) (lf 3211535)) (node (node (lf 14161191059) (lf 138001997414432) (lf 14161191059) (lf 14161191059)) (node (lf 3825639449) (lf 134150351650836) (lf 3825639449) (lf 3825639449)) (lf 16443580645) (lf 3408225)) (node (node (lf 84122774184073) (lf 1130512371275055172) (lf 84122774184073) (lf 84122774184073)) (node (lf 581639) (lf 107763145932836) (lf 581639) (lf 581639)) (lf 139104396091597) (lf 98965710602256))) (node (node (node (lf 2617368583) (lf 131951999451166) (lf 2617368583) (lf 2617368583)) (node (lf 127554490237064) (lf 9127067656) (lf 127554490237064) (lf 127554490237064)) (node (lf 134704470319301) (lf 1108013064836153412) (lf 134704470319301) (lf 134704470319301)) (lf 206715971371064)) (node (node (lf 774698310208405636) (lf 135250333237260) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 64325255864357) (lf 9529720846) (lf 64325255864357) (lf 64325255864357)) (lf 1663131) (lf 3227941)) (node (node (lf 810731505810817156) (lf 11007123492) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1564851) (lf 107762206408726) (lf 1564851) (lf 1564851)) (lf 16040927463) (lf 3244397)) (node (node (lf 221195) (lf 972886381565771846) (lf 221195) (lf 221195)) (node (lf 57730333745161) (lf 7305793449980110340134) (lf 57730333745161) (lf 57730333745161)) (lf 909419) (lf 109961363914776))) (node (node (node (lf 1122313) (lf 100067638165556) (lf 1122313) (lf 1122313)) (node (lf 59926672416781) (lf 108860778528776) (lf 59926672416781) (lf 59926672416781)) (node (lf 5570617367) (lf 127557845188696) (lf 5570617367) (lf 5570617367)) (lf 9335178535360133824700)) (node (node (lf 96216999387271) (lf 1130534357884059662) (lf 96216999387271) (lf 96216999387271)) (node (lf 9002857885867424759972) (lf 129751902421006) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 193520556802136) (lf 3424567)) (node (node (lf 100615985504407) (lf 1071947981182058534) (lf 100615985504407) (lf 100615985504407)) (node (lf 16980091061) (lf 891803990382395424) (lf 16980091061) (lf 16980091061)) (lf 15638257865) (lf 3473789)) (node (node (lf 18144022437905) (lf 16846258284) (lf 18144022437905) (lf 18144022437905)) (node (lf 1663051) (lf 972878680487821360) (lf 1663051) (lf 1663051)) (lf 1657386792662171752) (lf 112160387203096)))) (node (node (node (node (lf 80273610948740) (lf 131953073193006) (lf 80273610948740) (lf 80273610948740)) (node (lf 1026919682631049348) (lf 1130537662727225452) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 1062970472097464460) (lf 135254426452016) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 7852679253)) (node (node (lf 110511187435657) (lf 972862740790706184) (lf 110511187435657) (lf 110511187435657)) (node (lf 91277957943850287122169870) (lf 1062926485121400844) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 6510288921) (lf 140753998905432) (lf 6510288921) (lf 6510288921)) (lf 3449251)) (node (node (lf 26940249612297) (lf 10403102742) (lf 26940249612297) (lf 26940249612297)) (node (lf 135802505322663) (lf 7969741118750436147220) (lf 135802505322663) (lf 135802505322663)) (lf 1876069) (lf 3424597)) (node (node (lf 48932092846103) (lf 1130512370469748792) (lf 48932092846103) (lf 48932092846103)) (node (lf 112713432342661) (lf 2097184) (lf 112713432342661) (lf 112713432342661)) (lf 62129722466349) (lf 6420178585559972954128))) (node (node (node (lf 10000375941) (lf 138554572243056) (lf 10000375941) (lf 10000375941)) (node (lf 12416508069) (lf 8707529810309797806088) (lf 12416508069) (lf 12416508069)) (node (lf 1744981) (lf 7969885260326791331908) (lf 1744981) (lf 1744981)) (lf 1103514964915290292)) (node (node (lf 9887797105876965343236) (lf 882790748511567884) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 11216124826914795126800) (lf 127552744914956) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 1810643) (lf 3162391)) (node (node (lf 1220629) (lf 127553751547936) (lf 1220629) (lf 1220629)) (node (lf 12416639129) (lf 1153051256911921172) (lf 12416639129) (lf 12416639129)) (lf 15906676933) (lf 3162467)) (node (node (lf 119307280507017) (lf 1044942876092203076) (lf 119307280507017) (lf 119307280507017)) (node (lf 126457260597382) (lf 118758262374436) (lf 126457260597382) (lf 126457260597382)) (lf 139104127590573) (lf 112159850332176))) (node (node (node (lf 4765048839) (lf 7379481350381815316524) (lf 4765048839) (lf 4765048839)) (node (lf 3154485291) (lf 140746615422984) (lf 3154485291) (lf 3154485291)) (node (lf 134704738771141) (lf 129755660517446) (lf 134704738771141) (lf 134704738771141)) (lf 2056427)) (node (node (lf 918828891447050372) (lf 85221680873486) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 93091568025198314593337364) (lf 7969741115451901263886) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 8389402717) (lf 3162407)) (node (node (lf 954862087049461892) (lf 1130533259848810532) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1466539) (lf 127553416003606) (lf 1466539) (lf 1466539)) (lf 16577847527) (lf 3482023)) (node (node (lf 1302559) (lf 1071965573368102982) (lf 1302559) (lf 1302559)) (node (lf 128107668906183) (lf 1153030367398641702) (lf 128107668906183) (lf 128107668906183)) (lf 132507192058031) (lf 138548666662936))) (node (node (node (lf 79791760533807327459983364) (lf 123158993305676) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 130303739125901) (lf 118756383326216) (lf 130303739125901) (lf 130303739125901)) (node (lf 1777753) (lf 16510550104) (lf 1777753) (lf 1777753)) (lf 25636487230)) (node (node (lf 6420178585566483398790) (lf 698140415546802196) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 9002857885867424645268) (lf 8781623034677966864398) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 141302345490649) (lf 3350935)) (node (node (lf 6715326495144419672198) (lf 140748629696550) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 516151) (lf 129749620228128) (lf 516151) (lf 516151)) (lf 16175145161) (lf 3408255)) (node (node (lf 1297054836638023696) (lf 16846323828) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 15772262603) (lf 1098986069003108400) (lf 15772262603) (lf 15772262603)) (lf 141303419363565) (lf 138548666662936)))) (node (node (node (node (lf 2483101701) (lf 1490998) (lf 2483101701) (lf 2483101701)) (node (lf 1324114368627269638) (lf 138005220016238) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 7449665551) (lf 107764488110136) (lf 7449665551) (lf 7449665551)) (lf 7852564533)) (node (node (lf 1138699) (lf 140747891343368) (lf 1138699) (lf 1138699)) (node (lf 131403384938639) (lf 7969732107153134878732) (lf 131403384938639) (lf 131403384938639)) (lf 119311307448473) (lf 3227913)) (node (node (lf 79724123619464) (lf 135250333319190) (lf 79724123619464) (lf 79724123619464)) (node (lf 9076653869361651925142) (lf 8707691946493453205524) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 7047258149) (lf 3490135)) (node (node (lf 31337759285257) (lf 1071957876786708536) (lf 31337759285257) (lf 31337759285257)) (node (lf 1026937276964864197) (lf 91270471270436) (lf 1026937276964864197) (lf 1026937276964864197)) (lf 132507057873101) (lf 94567664025616))) (node (node (node (lf 13221666949) (lf 8855220868584682405918) (lf 13221666949) (lf 13221666949)) (node (lf 15637880999) (lf 6789077433839769534472) (lf 15637880999) (lf 15637880999)) (node (lf 64327403610133) (lf 127556503011396) (lf 64327403610133) (lf 64327403610133)) (lf 16577872054)) (node (node (lf 9887797121270329483268) (lf 972862741059141644) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 12282405043) (lf 16509927436) (lf 12282405043) (lf 12282405043)) (lf 1827027) (lf 3440927)) (node (node (lf 10182981059645083369476) (lf 16846340128) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 516147) (lf 972859988789952534) (lf 516147) (lf 516147)) (lf 15369543845) (lf 3178857)) (node (node (lf 119309428007061) (lf 1098986071620747332) (lf 119309428007061) (lf 119309428007061)) (node (lf 57729259987013) (lf 134151425392676) (lf 57729259987013) (lf 57729259987013)) (lf 8855504637150434525356) (lf 138548129792016))) (node (node (node (lf 13355786375) (lf 7822230229749414133804) (lf 13355786375) (lf 13355786375)) (node (lf 15772000427) (lf 9127198728) (lf 15772000427) (lf 15772000427)) (node (lf 9003002018649834406084) (lf 17181491270) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 1711436585126035516)) (node (node (lf 3154255887) (lf 828747553117241358) (lf 3154255887) (lf 3154255887)) (node (lf 103916265447589) (lf 101164599672846) (lf 103916265447589) (lf 103916265447589)) (lf 15101305045) (lf 3309863)) (node (node (lf 2080579607) (lf 137999849750566) (lf 2080579607) (lf 2080579607)) (node (lf 2056363) (lf 17181098006) (lf 2056363) (lf 2056363)) (lf 16577781927) (lf 3424633)) (node (node (lf 10551816850933027127310) (lf 138005219688518) (lf 10551816850933027127310) (lf 10551816850933027127310)) (node (lf 119310502109321) (lf 130853024677926) (lf 119310502109321) (lf 119310502109321)) (lf 131957436268718) (lf 94568200896536))) (node (node (node (lf 9740205143287027277828) (lf 698134917183275016) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 130304812884109) (lf 134149546344456) (lf 130304812884109) (lf 130304812884109)) (node (lf 5973385241) (lf 134155988795496) (lf 5973385241) (lf 5973385241)) (lf 17249042672)) (node (node (lf 783713206245908614) (lf 137998641790996) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 11437260579666835947542) (lf 675621310113693716) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 140752589668568) (lf 3227973)) (node (node (lf 819742003801809030) (lf 138001997414448) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 12819292335) (lf 1062950674377408544) (lf 12819292335) (lf 12819292335)) (lf 13355938164705535279146) (lf 83572547584016)) (node (node (lf 1315106070263595045) (lf 2097403) (lf 1315106070263595045) (lf 1315106070263595045)) (node (lf 59928551661581) (lf 140750776483888) (lf 59928551661581) (lf 59928551661581)) (lf 140753663541484) (lf 1294366))))) (node (node (node (node (node (lf 1161938600137375748) (lf 95669054717996) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 11611185285) (lf 1130533264412213352) (lf 11611185285) (lf 11611185285)) (node (lf 130305886871693) (lf 16375513136) (lf 130305886871693) (lf 130305886871693)) (lf 16443662547)) (node (node (lf 13490004103) (lf 738675560167014408) (lf 13490004103) (lf 13490004103)) (node (lf 1062952877763625100) (lf 1153051256106614792) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 5973286937) (lf 16510713964) (lf 5973286937) (lf 5973286937)) (lf 3162371)) (node (node (lf 26939175854093) (lf 1071941933398343700) (lf 26939175854093) (lf 26939175854093)) (node (lf 135802102669491) (lf 828743699054985236) (lf 135802102669491) (lf 135802102669491)) (lf 1892581) (lf 3490125)) (node (node (lf 31337759301653) (lf 138004279394352) (lf 31337759301653) (lf 31337759301653)) (node (lf 46734412161093) (lf 1044943972181000224) (lf 46734412161093) (lf 46734412161093)) (lf 16040943787) (lf 86871082516496))) (node (node (node (lf 2483200005) (lf 1835104) (lf 2483200005) (lf 2483200005)) (node (lf 15503581351) (lf 76974940848136) (lf 15503581351) (lf 15503581351)) (node (lf 1504262753647902734) (lf 129754720993336) (lf 1504262753647902734) (lf 1504262753647902734)) (lf 134706483601589)) (node (node (lf 13624254603) (lf 85221546655756) (lf 13624254603) (lf 13624254603)) (node (lf 1071961176664260750) (lf 8707691942095406694412) (lf 1071961176664260750) (lf 1071961176664260750)) (lf 123159866572952) (lf 3195149)) (node (node (lf 1543675923) (lf 101165472088096) (lf 1543675923) (lf 1543675923)) (node (lf 31339772813337) (lf 127553281785876) (lf 31339772813337) (lf 31339772813337)) (lf 7852564517) (lf 3490139)) (node (node (lf 48932092911641) (lf 140749837656120) (lf 48932092911641) (lf 48932092911641)) (node (lf 1630279) (lf 972867685371478052) (lf 1630279) (lf 1630279)) (lf 139104396091621) (lf 95667175669776))) (node (node (node (lf 1543577607) (lf 112160789856286) (lf 1543577607) (lf 1543577607)) (node (lf 15637880969) (lf 828737101985218568) (lf 15637880969) (lf 15637880969)) (node (lf 119311307530437) (lf 17181474884) (lf 119311307530437) (lf 119311307530437)) (lf 7852597305)) (node (node (lf 112709673787525) (lf 1130534357749841932) (lf 112709673787525) (lf 112709673787525)) (node (lf 16308920467) (lf 82472901722126) (lf 16308920467) (lf 16308920467)) (lf 2056403) (lf 3244321)) (node (node (lf 117108257235077) (lf 891802896575283236) (lf 117108257235077) (lf 117108257235077)) (node (lf 1548459) (lf 135249996939286) (lf 1548459) (lf 1548459)) (lf 7449927751) (lf 3391851)) (node (node (lf 972878684850651272) (lf 13288128539) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 57730333745221) (lf 11140464678) (lf 57730333745221) (lf 57730333745221)) (lf 925807) (lf 86871619387416))) (node (node (node (lf 13355901063) (lf 109962840309806) (lf 13355901063) (lf 13355901063)) (node (lf 26941055131685) (lf 107761266884616) (lf 26941055131685) (lf 26941055131685)) (node (lf 9003002018649834291348) (lf 1153049061244076102) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 9445872513900345131228)) (node (node (lf 87420906365067) (lf 16845488142) (lf 87420906365067) (lf 87420906365067)) (node (lf 134702859460773) (lf 1153030365788028942) (lf 134702859460773) (lf 134702859460773)) (lf 16980353229) (lf 3244337)) (node (node (lf 87421443301523) (lf 16845684774) (lf 87421443301523) (lf 87421443301523)) (node (lf 8389107765) (lf 11006148640) (lf 8389107765) (lf 8389107765)) (lf 13282160193960349040712) (lf 3391869)) (node (node (lf 999903581552459926) (lf 15570526312) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1044945627757707400) (lf 9002983976757023670310) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 62129856946225) (lf 100065759117336)))) (node (node (node (node (lf 1138823) (lf 131952938975276) (lf 1138823) (lf 1138823)) (node (lf 99517413499013) (lf 1130537662458789992) (lf 99517413499013) (lf 99517413499013)) (node (lf 1062970472097464516) (lf 1062968266563715120) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 16309182643)) (node (node (lf 10268778629) (lf 9127026696) (lf 10268778629) (lf 10268778629)) (node (lf 61026184060967) (lf 738667307118886924) (lf 61026184060967) (lf 61026184060967)) (node (lf 48933972287513) (lf 17181868148) (lf 48933972287513) (lf 48933972287513)) (lf 3293443)) (node (node (lf 18143082815497) (lf 747682760361295894) (lf 18143082815497) (lf 18143082815497)) (node (lf 135802102669479) (lf 1098959680723746836) (lf 135802102669479) (lf 135802102669479)) (lf 1990887) (lf 3539279)) (node (node (lf 48930482233367) (lf 882806692436803640) (lf 48930482233367) (lf 48930482233367)) (node (lf 11953940565910847266820) (lf 15972810784) (lf 11953940565910847266820) (lf 11953940565910847266820)) (lf 62129722712141) (lf 109960827043856))) (node (node (node (lf 10000343173) (lf 131955086458956) (lf 10000343173) (lf 10000343173)) (node (lf 100617059360903) (lf 6789068426640514777096) (lf 100617059360903) (lf 100617059360903)) (node (lf 14295916691) (lf 17181376568) (lf 14295916691) (lf 14295916691)) (lf 1135041812513980628)) (node (node (lf 7453250302387237781643) (lf 85221546786828) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 62125695688721) (lf 8707754992490189996044) (lf 62125695688721) (lf 62125695688721)) (lf 614427) (lf 3244303)) (node (node (lf 12013723795) (lf 1269792) (lf 12013723795) (lf 12013723795)) (node (lf 1405154423445291032) (lf 16509992980) (lf 1405154423445291032) (lf 1405154423445291032)) (lf 15638241477) (lf 3440993)) (node (node (lf 101715094462613) (lf 13154607172) (lf 101715094462613) (lf 101715094462613)) (node (lf 15436677319) (lf 108862657576996) (lf 15436677319) (lf 15436677319)) (lf 139104396091565) (lf 7822230214356251344912))) (node (node (node (lf 4764852231) (lf 138549069316126) (lf 4764852231) (lf 4764852231)) (node (lf 1044936279761125512) (lf 972852292208558088) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 121510599237829) (lf 1153051260133146692) (lf 121510599237829) (lf 121510599237829)) (lf 206715166064696)) (node (node (lf 918813498284261508) (lf 140747891376140) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 64325255864341) (lf 1071934784021987342) (lf 64325255864341) (lf 64325255864341)) (lf 9224371956932425629850) (lf 3260709)) (node (node (lf 954846693886673028) (lf 16845668388) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 1564843) (lf 108861718052886) (lf 1564843) (lf 1564843)) (lf 16577798375) (lf 3285391)) (node (node (lf 1302683) (lf 1130522267014070342) (lf 1302683) (lf 1302683)) (node (lf 119310502125765) (lf 107763280150566) (lf 119310502125765) (lf 119310502125765)) (lf 7449927727) (lf 112160387203096))) (node (node (node (lf 40133852209159) (lf 116560312827956) (lf 40133852209159) (lf 40133852209159)) (node (lf 59926403915789) (lf 7969885227341442498568) (lf 59926403915789) (lf 59926403915789)) (node (lf 188022394601542) (lf 129756868477016) (lf 188022394601542) (lf 188022394601542)) (lf 3129454)) (node (node (lf 96217938927759) (lf 135250333253646) (lf 96217938927759) (lf 96217938927759)) (node (lf 9002857885867424759956) (lf 130851414065166) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 1585320401323098144) (lf 3178809)) (node (node (lf 100615582834823) (lf 1130537658029604902) (lf 100615582834823) (lf 100615582834823)) (node (lf 16980091053) (lf 11140382752) (lf 16980091053) (lf 16980091053)) (lf 132506789388489) (lf 3506557)) (node (node (lf 53328528793625) (lf 15973179502) (lf 53328528793625) (lf 53328528793625)) (node (lf 630859) (lf 1044936275599491120) (lf 630859) (lf 630859)) (lf 1657386792662171696) (lf 116558433779736)))) (node (node (node (node (lf 1089541) (lf 100067638165556) (lf 1089541) (lf 1089541)) (node (lf 1368103) (lf 1099009161364930670) (lf 1368103) (lf 1368103)) (node (lf 8707854107422429315212) (lf 1099005860212703280) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 7852679221)) (node (node (lf 13490069641) (lf 1071931485487063048) (lf 13490069641) (lf 13490069641)) (node (lf 91277957943849737030778894) (lf 6789140486433576091660) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 5973286937) (lf 1153055660595642472) (lf 5973286937) (lf 5973286937)) (lf 3482023)) (node (node (lf 79724190736521) (lf 16845553686) (lf 79724190736521) (lf 79724190736521)) (node (lf 135801968320663) (lf 9932505108) (lf 135801968320663) (lf 135801968320663)) (lf 7315726437) (lf 3359063)) (node (node (lf 18143619751945) (lf 12349300792) (lf 18143619751945) (lf 18143619751945)) (node (lf 117111478853765) (lf 1062968266563715104) (lf 117111478853765) (lf 117111478853765)) (lf 68726792233005) (lf 86871082516496))) (node (node (node (lf 11074117765) (lf 6420241643651337650206) (lf 11074117765) (lf 11074117765)) (node (lf 11208532105) (lf 1107966881320566792) (lf 11208532105) (lf 11208532105)) (node (lf 46734814781461) (lf 8560181070686570725444) (lf 46734814781461) (lf 46734814781461)) (lf 1135041811574325428)) (node (node (lf 81000834017446539126980612) (lf 891797947766325260) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1369155862660497424) (lf 129751768203276) (lf 1369155862660497424) (lf 1369155862660497424)) (lf 1810635) (lf 3277079)) (node (node (lf 46732801155093) (lf 130852286480416) (lf 46732801155093) (lf 46732801155093)) (node (lf 12416622745) (lf 1108016360149860372) (lf 12416622745) (lf 12416622745)) (lf 15906676901) (lf 3195235)) (node (node (lf 119309428007063) (lf 1130531062973005892) (lf 119309428007063) (lf 119309428007063)) (node (lf 15436669062) (lf 127554355527716) (lf 15436669062) (lf 15436669062)) (lf 139104127393965) (lf 116557896908816))) (node (node (node (lf 9597689991) (lf 7527055302971760164908) (lf 9597689991) (lf 9597689991)) (node (lf 3154468875) (lf 90169080578056) (lf 3154468875) (lf 3154468875)) (node (lf 119311307415701) (lf 130855172161606) (lf 119311307415701) (lf 119311307415701)) (lf 2072701)) (node (node (lf 918828891648401540) (lf 738675560569667598) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 101716973740197) (lf 9529851918) (lf 101716973740197) (lf 101716973740197)) (lf 6241820749) (lf 3211559)) (node (node (lf 954862087250813060) (lf 1071946881670430756) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 1466523) (lf 129752439291926) (lf 1466523) (lf 1466523)) (lf 16040911047) (lf 3252619)) (node (node (lf 18144022421519) (lf 1130534361642156102) (lf 18144022421519) (lf 18144022421519)) (node (lf 119310502125705) (lf 118758396592166) (lf 119310502125705) (lf 119310502125705)) (lf 131957436268774) (lf 6420178589958019465240))) (node (node (node (lf 9740205138888510980100) (lf 138552693194836) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 103915460010125) (lf 127552476479496) (lf 103915460010125) (lf 103915460010125)) (node (lf 6510288981) (lf 17181638744) (lf 6510288981) (lf 6510288981)) (lf 25636487230)) (node (node (lf 711647915559436422) (lf 1130485979774369812) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 1499191) (lf 1108004265119121422) (lf 1499191) (lf 1499191)) (lf 141302345474265) (lf 3547567)) (node (node (lf 711652314142883974) (lf 138001057775664) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 4228243487) (lf 130849266073632) (lf 4228243487) (lf 4228243487)) (lf 1080992019110461640) (lf 3441023)) (node (node (lf 10625756950164884619280) (lf 2015387) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 13758980235) (lf 13288128560) (lf 13758980235) (lf 13758980235)) (lf 141303419363561) (lf 9298113859841822457880)))) (node (node (node (node (lf 4630585349) (lf 138550679928886) (lf 4630585349) (lf 4630585349)) (node (lf 1324114369164140550) (lf 140753461534830) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 183625824419910) (lf 108863999754296) (lf 183625824419910) (lf 183625824419910)) (lf 7852433461)) (node (node (lf 1006739467) (lf 698136016963354636) (lf 1006739467) (lf 1006739467)) (node (lf 131404458745999) (lf 828739301008605196) (lf 131404458745999) (lf 131404458745999)) (lf 123709622395033) (lf 3293449)) (node (node (lf 9731948684) (lf 90170355646496) (lf 9731948684) (lf 9731948684)) (node (lf 9076626847213796245654) (lf 1107986673335468052) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 7852630117) (lf 3359067)) (node (node (lf 48929945329673) (lf 1130534360702631992) (lf 48929945329673) (lf 48929945329673)) (node (lf 954875284611965060) (lf 1107976778804412452) (lf 954875284611965060) (lf 954875284611965060)) (lf 132507057873069) (lf 7527046280379342618640))) (node (node (node (lf 13221798021) (lf 98966650126366) (lf 13221798021) (lf 13221798021)) (node (lf 15637733513) (lf 7305586267904576503816) (lf 15637733513) (lf 15637733513)) (node (lf 51132995510293) (lf 129755526299716) (lf 51132995510293) (lf 51132995510293)) (lf 135805928259766)) (node (node (lf 95117487743115) (lf 1044920335097200652) (lf 95117487743115) (lf 95117487743115)) (node (lf 12148170899) (lf 8707836057283482812428) (lf 12148170899) (lf 12148170899)) (lf 1827019) (lf 3473695)) (node (node (lf 99516071190675) (lf 17181138976) (lf 99516071190675) (lf 99516071190675)) (node (lf 516123) (lf 90170020102166) (lf 516123) (lf 516123)) (lf 1892455) (lf 3211625)) (node (node (lf 119309428007049) (lf 1130537660042870852) (lf 119309428007049) (lf 119309428007049)) (node (lf 40136939708425) (lf 16510124068) (lf 40136939708425) (lf 40136939708425)) (lf 9298240007368015970476) (lf 8855355968876922372112))) (node (node (node (lf 10134610055) (lf 7527091331768779194412) (lf 10134610055) (lf 10134610055)) (node (lf 11745452171) (lf 101164197019656) (lf 11745452171) (lf 11745452171)) (node (lf 8117540287063797563540) (lf 8560262136579375169606) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 141304224719085)) (node (node (lf 25840603750411) (lf 1130504671069667342) (lf 25840603750411) (lf 25840603750411)) (node (lf 134702859493557) (lf 107761669537806) (lf 134702859493557) (lf 134702859493557)) (lf 15101305037) (lf 3326247)) (node (node (lf 3691192343) (lf 1130504672680280102) (lf 3691192343) (lf 3691192343)) (node (lf 2056347) (lf 8781623039076013375510) (lf 2056347) (lf 2056347)) (lf 15503777959) (lf 3449251)) (node (node (lf 10551816850382935736334) (lf 140750777180230) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 128106595131529) (lf 134151559610406) (lf 128106595131529) (lf 128106595131529)) (lf 131957436235950) (lf 95667712540696))) (node (node (node (lf 84122371432583) (lf 698136016694919176) (lf 84122371432583) (lf 84122371432583)) (node (lf 846771849111306380) (lf 16509894664) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 6510288969) (lf 16510681192) (lf 6510288969) (lf 6510288969)) (lf 17249042656)) (node (node (lf 783713206178758790) (lf 882790749048438804) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 11437233557518980268054) (lf 6789077440436839301140) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 140752589652184) (lf 3293509)) (node (node (lf 819742003734659206) (lf 1269808) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12819292319) (lf 891820483057057824) (lf 12819292319) (lf 12819292319)) (lf 16040960235) (lf 5829855753602429288464)) (node (node (lf 1315106069726666756) (lf 1044953871208480856) (lf 1315106069726666756) (lf 1315106069726666756)) (node (lf 12249124504285601153092) (lf 14496235568) (lf 12249124504285601153092) (lf 12249124504285601153092)) (lf 140753663541480) (lf 112160789856286))))))
set_option maxRecDepth 524288 in
private def p24546 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xa3c5dd8e018bee2f026ffc28d043937f602581a90c9201ec5df8bbd0d3e153c3028dfb8e521b746fa8b9d0c7e37e618b8df09bef17dc11180fc9beb152c10f8df385ee18fa6f8c46b167d37be2a5869b0d3e1d8c39487370dba0874144863f0a22180c2ed85050af62eea6f6c289083a190c5dd4deb806a035a6f4c63d177d379e004853908aa0e8a6f2c457029d054e004801108b20b940a94de3897e103a2c7c3bd0ace178c2f28bbb1bc21b5c3b187370df60e342c78bbf0a0a155430186389bc3087c10e82f7177e0a242aa8cd30a2217626efc54b07862b445b381a5021201ec34f87290dba087420e828917762efc321c5550c86377628885e08d5f01945ce8067175e152c02f8ad10006000435781d502f20c445df4ddb803e2eb41ed8bb50772375c03d8dd9834a2d9a6ebcb67022a2e926eac28f0439374e2dd8dd18a2218ba6e7c52508720e3a6e6c22704460f941f483db176a2efc31d86050c922ef26e5c0691a0d372630285390a25371e0c68b669b8b14e422a8d589b87062c5b34dc18c9619145d482e5177936fe00e8019153536f603c8dbb8e521a7a6dcc55b064301741da431f863e0d341904db7805a045c6c34db58c5e0b042e146af851a087407286d90eae1aba6d9c00d001205d26d8c00902ed36be10e87c300f136b62a28051043d0bd603183b285e30bd41a282f096f705f4583819f16f505f60ce81a9161505e60be801102f118de094814c8c67137424c84f88b8718dc28586328b7f170c28485be9b57138433c84fa90ef186c30f88769b5319f427e4da78a7a08526d2c3170622092a6d1c57f0bb1368605180cc9b3f181431841e989d207a26cec4e10cf9366e185830706c136661bf83810465365e1be83189b2b04a40bb4d938a0e14242ec4d91984a30a42f28c268fa3122c3e84d8f8dea1d12615cc2b18fa31b43248c249b1b008c13781fe985730ac6398647184530ae3258645185535e66bc8a8b02262b5a6c5c0a301f1362605180f49b0f028c0684d858ca219fa320c6050c6918f631e850f0c81360e6018c050bca3002660c1cf1982133a6c0c55d046513fe26e84df074913f627f84b309f934fe17e87770ddb1d7c376484b8a0e17623f8c84b1a7e1fc4425c1ed03e6212a6bfc82703e61f2a6bec4e909f135ee3e581ed0ff935e60868105154535de05180ce9aeb074c0674d73885a18426b8c0a301ed0b6616c814c9adf096c00a4d6d8aae175a6b5c2bd06c135a61a4835b04fd359e2ac85129acb087c3e1c5dd0d311ec609884328f5f1f0c3d886190f5d1f0e30d861f0f85358e03b86cb8d9635863b1869a8dcf1d5c3734d5f8ace08742ee873c9abb1d843714abb82262aea3b8c7710ee61c426adc011002603da38ac75f0e2935661ee8d5780660e8a6aac5130ca6182c267476787b615da349c7670d261cb4277475d8ed6193434ac6950eb9354e25d84cd0821354602c809a9a9f043c08a8aa295ff065c0c581a315fd220e15085da910335344418183110135360cb818b11e9352e2a685768c0f194c30384ce9a932a4c0838acc9a8f18b433440d78252053a069c0d30016035a65bc37f196d35160e5837701c607726a1c6290c46144a6a0c3690b2e19720f3c1cf03cd200e3e981ed100534fe0f887c68cd7139c3354d3d8b8e322a0abc6510cd219ac30285330a2505460a8800d02ad34ee01e839e8d1b001c346868a9a7316141fc4d3780ce33f269ac4f11a6719d4698cca10e5534be297839c9a5b14740ff4d2b8222043c5b94d29862e3442693c55b0c0a0c4431f4d25858a0d82691c4e30829348615e831a9a3f004c0bb4d1d825205ea68dc03f002934661e886d291db096413f48eb91da23ac2674d178a7a00fc1d04d158e521bfa689c7630d953446302863e8da715441d946918d221b4a057c1d3015d343e05580f69a1b155c2af82a29a17081c00a4d05802605fa35dcd050d7532c62e282a68d7f1a5c35f44258b8e109433a870b99621c2a684c57f0bad341e2af83b29a0b1dcc3954d038282051c00a4d0184b20a9a67fc4e308bd33f62ad83b699f7157c1db4cf98abe08ca354c7570d511c263b987088d671d3c359474d8eae1d3267bc6050c5d33d626f841099e719443354cf18ec61bea37ec0010a42166c1c6874d0eae1bf238bc7730e2d1a5e34b870a99df32a43964ced8e2e1dcc3b2471d8e661c72675c6950e3133a637f87290da1339e37d87630e7d33960e781d301ed338e30d83670cb533862bf85ba99bf1d442f74cdd84b20a8a66dc54f0aed3366283863a99af143c28885d699ab141c28485d699a7155431d4cd18be21d463b887730ea11d4e34b8752999f32843b24ccd84b20a12665c3f7099d33261a382a2998f19441b785b70cd9331602f80f6998708141b5827e998304c40f346eb8ed21baa65fc067076532f615e8cbb84b20dac1b0479981c61e6265cc335038932de0e7816d03cd32d629c83a28bbf1b242eec7610da903f62ee850d0bbd03ee07d800f01f932ce2e486708e6b171c33746898d121cd42824cb18eaa1de214ac675052a1de4370c7550dc132be2e38674995b04a400a4cab839e07a2127c20b049d32a63b48766994f015c07b4ca58ee61aea651c77b0d831ccc3604ca18ee61dc264fc4ab084532761b5828099372adc55185e7157132662c5835b099d) (q (ReplayFast.packedGroup 6 0x2e745df8055174a04043248bbd16ce1814089810d0c7e2a6c56882f71c1e1b5c3b186fb07160fec6bb47e5805a2a6c0898b668273014c080823f173a0be470786d70ec61ac42358bb507c2129404d8435002e00bc5888187024e04e2233cbaf08ce2cfc5b381b5176a2ea40808ba5022604345df8a9b15a2153c0518bbf0c9203dc5de816d1a21119e5d480530302040411f8b9d174a152c17c821f0db61d3c35b846b176a06ec5b38b11021a044c0938ad11536382c0b241e980f6295c5db81e907b315441ec83b288c7118c25a84668dff2c445d48bbd05e20b3c3f241e980f6295c5db824703d11b0e588818316cd07a65d786c3175208fc5ce81e907c22ed40d38b6683d306045d487b30116371c0f48b3f16ce06640d38b11176a1bc406b41e980aa06046e38b3f03d22a6c5b38199034e2c445da81290dfe383c713c2f702f51bfe36b87630df612947068457004a2eb20f4c181129a045c5b38199034e2c445da8129094e36540bd837f03d11b0e3618e270aea0f7c5d685210a4a2ee45de831517811b0e5d786c315362ea411f8b9d00aa389c2b683e107be15cc5da8bad0c922ef45e08bbf0c0a38a437f87290dba37d2714c025071a0e3c1fe84351c362ee2713c78f01261f3270acd9706fa0d5415046c3975e08fc3618e15167d388e10e82b7856e35766ae86d49c2b2ea4711856d07c22ed43248e15177d38966698bba9c472ea43f581b5176a19245df8bbd1baf153c70946c3973a01545d482f91c1e1b543b086c308d62ed45b383e10f66024c08b84a715a213ac0eb81f680f7375c03d4e1985f2087a6dfc0391b7d1bc622b84590de22eb2708c57b0b35382e0ea8d709bf710bc2674df1851203e26edcad11bb304245b34dcd8a5600e41e88dbf881a0e82205c40b080a133a68ec52f1c4901f61888df080f72edc03d807c8de314945de407b80f62efa18bc60906c10c5632f867c80f714043788317062a2e74024807a862b384437883170af22ed40d480011c321a6c3b186fb0a2a1bc418b8551129e25342bb83d1175a007c2928bbd0c0a144c2c18d1d0c760c4e189831506c1347628a86650c6218bc1b584350b7e0fec1c543179bb20c5c5df47379a122eea18bcbaf0de2145418b8bb51a3a2e7439b8bad009614545d28dcd00ee005c6df840d1bb60e826e6c5010d3e1ca436e821d05120a3c5dd8da38be6368a39bc04b003e149403b8737177934767088bb5175e01b46e6431780961bc428a85011c0e01dc34d869f0d321d8c39487610d161b7435a8317173a08746fa8605177a14945d68d1d0ecd0c5e7088e070a2a0c5c5de8525175a38643b343178a2a181431f82f704460c5c59f819101c2049c58884591c362f02378cbb90a422eb468c8baf0de237662a78bbe8de3012c5dc8521175a147c5de85150de22ed46ec8bbf0e6f181439b4dd99bb2000239bcdfb0d3d1bc603683db08aa0e8c01c81230f1d151e22d82e50c6901f65db854700fa1bc21dac57f177501f61da8bbe80f71cdc34f87290dba087468e82890aa22e941478da31775000603d800100f90ed62bc8bb50aa20ed45ce80490e6e1a6c3b186fb1c462ea43208e0a9c4b0f442bb43b59c2215e45da81a91c4a0004023807d167e1a6c18b87630df60ed2712c579176a1cdc34d87630df6388e2a8852b0c922f045de85f91c3615dc21a83d1175a385e00f838e9a3b17cc70b41af835e347270ec5f30a9a176a6fcc5f31a111bc65db86f10a8d37366fc82331b9a38642bb4df99bf22efa378cbaf00961bc45d4823d173a387402586d50ec21a6403d8077091238867038bb48de3012c6fe8bb51c0e01dc34f87290dba1bc45ce8e1d9c1e0bdc6f446f1809637f45da8e0700ee1a7c39486e90de21a6c3b186fb0a56154c70e82f704660a245d282b3056e09942f18767175a0e341fd85bd0a2218fc5df4e1d9c3a2efa70fcdd10b7138762a98e191c0e387c70e81810322067459f8d1d162138762958767175a0e3c21a8e1c9c3f381c29585530ece2eb41c78435062e2cfc0c88e1d9782386c5de861f065d386e302865f0c5d38662fc8bc08a8f2edc6f785469c2f2eec1478ba48e6f154439b80768c83007c1c78dcf087619045de82e51621384611e8ba89bef09841b043b58aa20ed431f83d10c0a2eb46fb8bbc9c172eb41e883b29ac3358437d4df7803e373a320c01f071e373c21a8bbd0a5a190239bc3b5003e1cda6f7c551076d1cde1e88bac8af315441ea83b28a8f2ee45db8baf009637bc70380770d3e1ca436e8de905ee383c5ce854717520c3c5df4547976e012c70380770d3e1ca436e8de905ee383c5ce85790a8e2eec6fb8bc08af3012c5db8e0700ee382c59f81910d3e1ca436e8de905ee383c5ce86f10d361d8c39b8bbf176e154c17b8223178215e47088e15977a384e30286389c230cbc30b85049c0b00f47024e0b8096381c03b869f0e521b746f482f71c1e2e747058bbe8af315e42bd8bbb0bee176a707c54b043d383621a8457071e2eb2070c165000e075404e80e101fe2b42705c3170c79381e00b801f0036381a704c54d0bc1381e5888bad08ae14bc702c3db074535960c882f91aca01ea701c1a316cd37be5d78bb9176a37f45d48def047a2e726f7cbb5175e2efc6f88ba51bfa2ea4188854f0a96012c6ec807b0d3e37bc39486dd043a) (ReplayFast.packedGroup 6 0xb3c59f8e0d0dbe1bd43a285670bca1a2c5dd42cf82ca2edc0dd806b0a86016409482cf0d161d845dd873d1c550c1e5db8daf04762ea2167c6d51c4e087a0b2cbb700d6145428d82ce81bf2ebc35880df00fb2efc03e863c81bf1c8c5ce86b1175e01ac5da80df07720ef45d6806b176e2f045df8033037e2c444a7894d1b862cfc093863d05ee0c1c6d686db0e9e1adc0b284a5094e113c22384f5099e04cc5b381d715a2015c055801481bf1ac45da8723173a2c445d78dc701be2cfa345c5550c71037e0358543174a2efc06f8bbd0a3203845dd85550b1e1bd436f8e0a8b1f01ac2a182218e8a1cda06fcbbf024e01ac2a18bb71b8a18145d6851b0052037c17b80e11c49037e035851b177e150c6d680df0dae163c3b18bb90df614cc5e0838f086a386a070c28f0bd2357a06fc06b0a862edc39f873d0ec61d8434586b50daa001c0b2822101be0a24070805715a11c8e52b86b08e3302ac07c46b18d6237d237fc64b17691ac65d4806b175e2edc35883bd175a371439146b188ea2c440358baf0a862edc4a586b1167e06d437f8bad0a361ecc5ce8bbf086e18de31b821e886f00a436b87630df60e341c7843f086e0fbc258871908e11ece3588b3f17521d065df806b0ac636942ae8e048dff2edc6e283dd0dfd1ac65d48b11175e2edc3a08b9d00b62c440ac8ba9175e2edc4a687b30e822e745d28b670d622b4408681d7177e15743e687db012e1dfa3e6cd9903c51ac65db8b1117521d045ce8ba5024e01ac2a187cd07ba025c358474180d6150c5db8e0d0c8e2efc36b86df177a1d8c37a8dc50df61d145d6851b0052163c1c78bb9086a380c5e046b1975a146c01486b1177e15746c0829d177617a42b3873f0ec61bec1c784411a211ac6035851b05ee08ac11187410e9e1adc35881648e8301ac2a187410e6f1cdc2b347b3976e0264049806b0ac62e941258a9b1bd22d9c568810d0f6537a65db80931bd2088c6c54a9b96ce2a6c089878e9c5b1cb4389c7690e2538ae2f285669beb37d45da4e298c0e1ec42674e21825a133a70ac293043938362a28e189c1718dc6d64e07820601da702c06b0c8e3442701c5331c35380603586451a2334445de4df59bea01aa6fec01b033e01e26fac64b17511d7e22b81bd09491c8e3238bbc8e331c643af87229bdb15146ff4ddf80c60eda6edc51b0a8217a42b34dd9822201da6e3cbbf1b870c4431e45478c0a14e42a3473780d6178c2f585e90e6e2ee26d7c06b0c8e2ef45df86051b1f157431c4cfb80d233ea68ec57f0cbe16e25dbc06b0ac6094c1268a5787162efa350c6a11b1e159a3f4cd8f0d411f862f585668f0b1f0c039473b8dbe141437a873a8e9715441dc83b28ddf019c2bc45018896133a035cbb70a021544377806a8de3138c23046ef87720eba357c7630e951aae3b086aa8d3f09b429083fd1c2119066ae82b48a0314045d740758a5e01d2280c3a900d501ee13683fd016d01d622b8e0480d72edc03d806b00ea018c568805d14ae019c59f8069173a010c5d286af176a064c08580010d361a7c5df87630e521bec36e8dff0a0215243208bbb175a38041da46af87aa18fe2a883ae80eb019c02e806914ae010c0318ad1173a2ea459f819105f201d45d243b58aa2347203ac10b051a00043e1821880d701ec5db8075048e01aa167c6f11ab22eb2035cbb700f601d452b83b5173a2ebc2a5863f00d62e9402f8ad10086042c6ff86d50ec21a64357807680d7295c59f8dc3167e2ebc03582ce8d63075407d406b96ce295c703804300f22e9434f81150e521b740218b3f175e2efc2a783b5173a152c035863f1c1e08746fa8ba502c60a24288828f1776176c2ba878501d61f6a31fc075177e0cd431e43b5847a01d21c5c30f0c7901d65d7807500b22cfc167808500b6015c02c8b3f17520f846e38b9d17522cfc17c8ad10fd22e941468e150fc10b3e2358bb480eb2ea45d78a57071601d45da81a9059e2e742358b3f00be2b446ec805f175e2ed452b804300021a7c39486dd1c1e0bdc6ef42cf94ae01845688dd9175e295c1c58075176a37f45d440759752010c03a806500be2e745688e071c06152c6d740759c0e2ea40218b3f059e01d45ce42cf83221bba03acba9167e06447038043001200440308ad116ce042403a869b059e1d8c37d83b5029d119e295857f0be616f21dac6f11c190b3e588812700c22b442a98ba90d361d8c37d86b1177e18fc1ed8bad08ce10d41c7813b059e14542908bbd1772181420e83b50a2518fe2a986ff0c0a08a431f438b975e010c1c5806500be05bc5ce8a5715a22efc2a5818116ce0424000869f0e521b746f6821c9b5f36bc1468ba487170e2c5d744679622119c5de87e58a4a11041c744678a5a181431a862f0c7e0af41b682ea87172cfc0c08a571752010c233838b173a04e436a87610d3201e42358e2088cf2cfc52b8ba90086119c5ce806114ae0604000869d0eae1b1c5688b6703ae07d2377c0790f8604e2233c54b1ac90e2e0308dda82730be4707407b976e01ec52b83d902710cbe0dd81e9805e026a09cc1e900f6295c5db8247175e119c5d48139167e040411f8ba50fca026c1f083df0ada2ed4197838a8c6f0bdc31e432f82522e7402a817b05ee383c36a87610dde2d9c0d3832f059218da1c5cbb5175a2c4421d80291752))) (q (ReplayFast.packedGroup 6 0x13ca732c37b0ce6328c0ee4e638ab60eba730c3ef1cb5397e2c684008d7f1afc2114e5d8a1a15da72dc6750e16108a056c285015a16241fc4e5989b2186432d48158ba2205272bcccf0cb539563268e538d2a1dda224c449099d39461d484729c9f0dd43394e4d897a1172725c0ef0e511afe35f81de9c931a543b548358b2e20d2723c09302311c7638e877a8e0b1c143b74e4587f2133a721c46108ba390601e86ac968314cc31885110b71296611182a0947f019c1d84a3b968228fc02a8053147528fe5a08a5900a228fa5a0c0470092012c5a04e3f8a5236326cac1ad1b291dfe3c080e30efd38f6022810b00e538ee0ce8d810d960002656c05f195938e62a5821c9ac736340888d629c6f028c06a4e358146048a719c01d0222358c7074d2b9a560002718c063059d38be17081509c5700dc09144b188461a5c25841fb859607ea6f4c53d1bd1389e36e83b91b7601da712c52705a201cc36582009c37099409080d29c3300e41cf4e0f8a3a3632706c53d007e0e9269cc0a71a71382e2a183c5003a381e28e86a09c0b007c03c4e018a22142431a4df58a3a15042f48d271b1937c600c80451c0d37b61e78d069bd300fc1d146a18d4201da09dc13b0401378628d8dd49a77115c69d443b8a5210ea3abc03d0ead37561c7838d09ae10ac6e9c4010e0612c26e3c5491ba936fe1668dbe9b87019c3694dc18a520e326dfc5270401162e1fa858a88330af418e413b883204ea6dcc0770f8608726d7c1b51aa136b602685df1bfd339e1c68ce70acd3636011826903fd360601482cb040135ce0288e189a8f0dac6664d298192104a693cd130e7e159a688c4dd08be33e625e84f8998f00ac294843b05961c043488200997b01542a58dd4887710ec1c74c9987722efa5e0c04d051a151471147b38a9a1eca5dfc52903fe33a41c74bbd869e0a121ecc05d07b1106635986ce8827104c25b8418977717745dd86df0026389a5ddc54b00aa17746f8821c977316c42fd4bb5853a1564119450188621834099445388a614025d7c55d1a512eb613a858316212ea615e82ea974b09842894b9d826600525b3c45b07492cfe28685b8962302941314ad189c2199a54dc53507490c16182817a94af155c1db494f89be103a4a6c57f1b91252e0a181329293181434547e186860c8a3edc0330f9b14bc1d047b38bee15da3b9c2c302651da626f84110ecf12fc27c476389d207923b0c1270042027c346475788b632d23aac3f7015d1d3e4a38949099d1a3e34786dc8e8f1ce428d80290e7e33c41c74745809a37b23a0c54504391ce628d85668d5b14d41d040b5816a1a9c356473799aa352a399ccd70d151cc61bf872989d232aa393c4dd08c903862a280e08e4b145c3f047238caa3262390c0451bd91a7e2f3869e8273015409c42d982560b620bec1a302f91c7e3288d468def14bc3b341dd839607720efc1cb03bd076e0e581da83b3072c0ec40a18dee0282352c7330d491a1e39986868e1b1ccc39847078e661c32382c7330e0d1ae639986b88d1f1ca434747038eaa1c122bec7690af91a8e3b486a286831da41a046ff8ed21c0a379c7730de51b1e3ab86c68d4f1d8c35340078ec2001a2bec7470af9141639c850489631c9425846f38e3e12c2352c72709611a8e39084b086831bcc1a040a18d4a0282343c6a30141001e34380068d1f1a3c00346fb8cbe14cc6e946f58aae0eba0a9c1bd02a51b7e02a8e0e8db7194c6b946c38a463632335c6510cd504ce0e881328c23194c308458b8caa162a334c6510cd1199e328866683cb073c0f241eb839e07aa0f1c1cf03c519b6328866c8bcb156c65f443780d233e2183c4e7198d01f61aa834f063501ae0358baf00fa01541838b9c8443059c00a406b976e088402c806b176a0f5c1d842878bc6175a035c22100d6192c3228ba9177e349c5de4221976e088402d8b3f050e014c5d7855f076601ac21b8ba9176e2cfc1438053175e0f5c37f4287886e1792141c283068e0a1a21bcbb70476088659f8b9d00a201f40358545176e1b0c1dc83d3175a146c21b8ba501c236b45dd86df0aae1bd41104437967e2e74028807d086e2ed417b8bbf0ab6380236ac05d076d1b0e028807d176e01741d9855b177d10de02884368d6f0f5c35ac05d0761179621b8df484fb09f41b0458f8026033221bcbb700fa05945df42cf8aae0eca0b2c3d71b7101f65db806b175e059403e83c1077a2ed45d68dc5177a191c6e38ba880fb01f45df40df8afe16e203ec07d1752370c0b2407d82ca056403e806b175e2edc4a5864b0c8e0cac5da8bbd01be37145d68741173a0b3c70784371621059603e8b3f0d862e9403e8181175e01ac0b283b907820ef42f28bb482cb2cfc0358307173a2efc2c785150a32146c0b28bbd175a2ed422d86051b8218d22c7cbaf00d62efc03e854301c22eec2aa858f0dea1b7c0af8e0e8d6314d46df41af86fa32f206fcbb700d6146428d8bbd1b8a2eb203ecbaf00d6037c5da864b00fa2ea206fc0df175e2edc03581bb035e0ee41de85e5975a113e22b84a4835f037c0b28baf060e2e745df81af0ec21cf45d2806b0a8603842b38bbb0bc615546f0858f0dea1b7a0d7c2cf175206bc59f8bbf0daa382c03541af976e01645df8311035d0b3e0b2806b0a86191c5de8bbf178211643028e031772) (q (ReplayFast.packedGroup 6 0x12ec1ab84c9139a0f244d5803d05e6240423082d1087a2172374c5231b1a1b34354811104da005c37480b7000a358c1dc852d0f6627ea42bc9c907862782374c523002e3c0c01e86e907720f446b1804b13911ba61fd85231b1a1b446dd8d2f08aa24144f0819f1a5638f41e188e51c6227222e7c26d06920d6c14281d103a601ac68d85ce8d87127422f45cf8976133420b85ce8d43074c0e7829d01fd173e781880c80f70d6c1a885cf054e0a247838349050a074c0e7807b0dd2005c35085e70d8621f40198031116a23044548521056a07fc37ecd130dc91b0e2f3826d056a1b943578d130d3e1b0c37e803f0066221a37ec88d00622512350c4cd0976231444c826d0066105c4dc83fd01161e7a03dc35b06a2173c15182a705123c1c00b807b11821a8429181ff0d9a1b9c37e82b50bce27ba37ec35b06a23bfc153407b86b60d442e782a3054e3c1c1a48285099a074425d81d3039e346c20b807b0dd3040407b407b8076074c0e88d1b0512005c0e7807b0dfa179c42b885b04da0ad437286e90d5e36ec34f807311fe06040c2819d1222263c42fc30d1b65216e45a83bf126d215e2f381d303a2346c03b869b0d3a33c4373890c8dfb23144dc826d07fa082c111823510b6217c194899c80f7074c0e88d1b000a215c37e80010d361a7467886a70dce250c462807b1371250e2f3890d856a09b445a85211e060e3237ec04703a6074468d81cf030224340bb85e70af62294488826d07fa1bf2486c907033a08d44ce485780960ee449b890d10ae275249bc3b910ae22da486c5e704da0ad437286af0d3e26ac42bc55f05e91a8600b84cd098612ec26488c11152255c08885e70d420ad437286e90d5e36ec34f8945007a23ec43f8d2b00e60ee4025885690ff07440e78181033a06144a1890d061a05d22e7cf0f0b9e01aa42bc2f50e9d1a8629f855f0aa6251c4a8804b0a2e0f1435047e98fd201da2e7c5cf10ae0d241ad82851e0e3c3c49b85e71182074c0e786c30d9a1b9c4a98d0701fe21fa683c5cf1e1e215c08888c103a6073c07f834906b60a14391c1190f11173e42b834906b60a147838f0f126e230425d84c3099a13243918017115221f429181ff0d9217742e788ad10a301246e345cf8af6179c4548523002e07fc366874d0b36344c39f86c91a0e22fc2a9823d1e0622c4454834906ae00f429788a105d6144c165860310a2173c3444d078a82159c1dc83c51a0e22da42bc34906b60a147838f0f126e230442b88a90a4600cc2f3857b002e3c440ff4857897613347838033082e0d241ad82851e1e24dc2f3857b1182215c29186c31e231b343a68f030b35254e14881070569215e01981d3039e25141fe88570522022c07a88d6926f23044ab88c5002e1b0c3688dbb12a600cc01e8899120e133426184bb0992074c0e789371c7a03fc4754937832e24da4a9c8c5099a12ec20b895313713c3e25d84cd03a6074468d841706920d6c14288b91e023c3a6aec28f0a92012415a8d5d04393c3e0e981d11a3626ba780c26d12a70ff440648c192a63c04460495384d209b44a94f0d9e1a0a44146896c9e1b133426184bb0992236414788ea9e17074c0e780fe9e13074c0e780ff19ca0a240808db88f871f0c03b4f039e0622e2783c1d103a60052782c0970499349e6938d2c9e070ff44d74f0184d622a277fc10119c93bf60e981cf000238f408080f7113d1c7e272836d0e3d3bee1118ef9866a09422d4c59d0b52144a77bc2270ac108ae115824c9deb097c1534ef38c4a18ac2894ef19c9e34c4277429584aa037414a4eef8a1e141c31a4def87d637bc1f24eed86fe05b40f1471b8d2e1c6a14ac2ab06f2174414a4eeb86fe05cc0f14ee983e2036c0ee86bb09e53b9e0ee8ee58d7613ba771c78d1dc307c43fe4edf987a29dc1df8c529dbb088c1524edb8a0e14342e085fa9db316041fc4ed78102048276ac42b08fa1112769cd39099d3b061bd8ec085530cd41148248854b0aa41a782a49da310ac3794ecf84460c7a766c37d044601f41514ecb8a62085243cc61b0c3e21e217ec2bb05f93b0e1bd8ec29d671794683831a8ed73acc3b54ec986f619d235fc3770b960fbc07186be9d8f136c32e42d38c1610ca133c26705a53b161568cde9ca7193472986729d87058c33b8ec19946077a658c0d919613afe11182a29d7b15542ec4ebb89a2122c2764d4189b6350216ac33d05a93ae61f784009d6f024c19b81c69d6b10ac23d84709d671c542224eb1845e365a2cfc5ab0b3e144a044c08902453abe38e84709d5b081415f82ea8ee310ac23d84450ee219ca755cca11d530dec3394e7586de39d2753c06703893a9626f84f89d3b031474e4ea399423a861bd8cae9d3f154c2bb4e9d817e005274dc20504913a6615e82ee9d2f03242db8e7c9d2b12fc20a4e938126071a748c53507453a3e11483189c9313643268e490cb53a3626284149d17138433446bd8192048a17ec37302c6077c17e86ed0d7939d62708e749d1310bc0994e758cf239d2743c76b0cb53a1610282ec9d0708141754e81840a0a0273fc3ef084539f63b384149cf7024c0914e7982920bba73bc0610029337e2e48cde9ceb16bc6794e738ede1c342764e719caa393a737c5b11cdb03241424e6b89b2338a66fccdf0ce939a62748cb69c970e047254e678902) (ReplayFast.packedGroup 6 0xb40a547f1839e1fc43be413b8a4e0b4409d49c582c21a624d9c5df03fd269e1ad834903a6033c06980370501256e0e881d300d20052355c4cd0976074c06980cd0072103a0b0c6ab0bba08640728161000d250e24f83ae923b040407d4919801203fa28bc5170acd243603080fe8597073c16548d592fe27bc6e38964915f058c48e489f839e048c07d4487890e057448c487d83a23792404c6fd05691ee62f38641851e19046e341058f72052c40488af021e0414444805711b5202608a8113021a21f402b889e8f73052c49288a7020e044446a805711090b2e77187b883f70b2c0fd83bd078e2732165c9ab136a0f044d941fb93a20eec4ff414b829607ec4bf835b03a20d240e9823b046e09fc467801500d6265c1a48357005e241417582cb1011233e45c88b784d201aa45ac4cd098612ec26488b704d21d3a445c57f1c391eee1ad83510f751e2604b882083f722e44bf81fb022624ba0fdc1fb029607440e9808b00290f461de882083f733944b288b9029625fc1ad81d106920d440e982a111ca0a3400a803104fe01ac134879a82970d6c1a881d3039e052c4e483d113de07ec15180ff0def107447241fb9122052c4e4804b116a25fc4a188b90f12279c0e881d30dee01ac134823d132e07ec00a804b111600f41df89ae83f7265c4828d070dd207ea445c26900ee358c34d85291a2626bc0fd8d1c8def1e2411c89e687a3233c37b857f0f12052c4f385f30a9a176c44889c9009622d41ad835111160a841e8896491171bdc3c489e706b60d24445823904fd222e2f9852b08ce222c6a948cf8f12279c37b83b9112922d60e881d31152346c3ce489d8a9a37e244dc3370491225629585f31a95222e2a681d103a600541ca857682971e244f38a25047a1d2c0a546fb93c20f244d7414b8dee052c2fc89fa829725fc44589430da60f5468c8a250296233c4d386fb000206a40d189328df71a6c68989c51c7e08e44ad414b91161b4c1ea84cd0976346420881d303a2005400b897f0dee132444a88b1116a22f4486869b19e2373c464865f0df62d040a5845e912b222c36983d51a3228944bf89af132e2784486869b1a2638fc11c806a91171b4c1ea84cd0976346420886f7144a0d6c1a4888b112a2ed444e8649113608e432f8d2b84fe16fa5dac5f91139289644888b9144a1d2c5da4d1d807a2412683c905033a265a3c2c0490f0a371a5dac97f1286289437b852b099a0d6c0e883490976074c5da84111a0e15fc2f985bd1a1609fa683c01912ca012403b86990bba371c4f74bb59a3228963c489e6943f074401d82e1037a053250bc41d11b11eee1518f0a8f3b006400f88b4855b1e9c3ce82ad0f7527662788ea30e55254e2958e5d0b7922a600e801911511e26448878912a60ee41e282cf1391254e3c481d103a6254c68d897591220f2c4d749538f1225fc44883cd07960f144a189af13c222e44f7806b139217a41348e0f0d9a1b9c15a828f1bda2592487c5cf12091e2645c856303a2074c4878d1b0f121fa61f388208f13133425d81d303a2243c68d84110dee14dc3f4801512a615fc3c44953921e25fc448894303a6074468d89ef135e17a44ba490f92fe22444a1806b1c1e37d43688dbb121e27ba3f4c97f1122178c4a188b912a61fa44ec893700d527662b184cd098612ec264874f1c6637d40248045008e27544b088e312262ed41868252931f26ac49b89448fd3250c0e881d31a3626bc00c89c90a86012c3f4495392fe224445c89430bc6254c03585630dee25fc44888b9131e17fc2f18943099a074425d81d31a360054208803b12ea26e447f854113b2159c28c89bd0cbe14dc10582070c6214442e049d980321d0c6dd8a1692eb00644ec87431b7625d450bcd2b0b9e0604443891493b31ce429f83b6931f178c4a18953003207440e9857f0bea155c487869b19e2256c29b8d1b12ea144c4e287e513e618144fb497583a2074c00a803b1209243e00c8d2b1be201dc0c08049008e221c48786a111a5254e1348e0f1c661b343688045008e1b9c6dd82b51a560a240c088871e16234a3f4c7e90e71250e08888b8926f012c70549298aae3422488c9110ab215544b84911943615744b6490d803e06a46958efc918323046848a16918314cc4608a1b1a3a2892460c5330c0a380c50f8975113315fc6b3488d861e18ea443c1d1039e05da37dc65f06b60d2437d85c310c7083c13f485d85ee1b7a42dc50d0b811e2610385bc8e4714ac2f985768def01ec4bf46e98d9601ca03dc07b13d5173e023818500e501ee1a4835b050a3c1c03d8891117209b401985cf1252044c04587888b9f12ec2668033082e3c0203dc07b11710f462a58f0880f701ec088826d00da3c1c1a4835b050a0f4478189e7007e17ac0358e0f0d9a1b9c15a82891e161c8a1e8c4cd09761054088826d00da0d241ad828502461e7a03dc26d00f63c1c00b834906b60a141ab85cf03f2148c37483d10096358c1df89af13e600f4179890505a220221e8c6e90a9a0444136806d002e0d241ad828507a20ee43c4811d1c621bdc2fb89de87a3148c6c686d11b761b34354811104da358c6f88005016e3c0c47289c907a238c237bc4bb069219b42918d8d0da23454136801706b60a144ec885b099a12ec37b841713560ff41c8861910c5216e4ec81f90692)))) (q (q (ReplayFast.packedGroup 6 0x5842bc8035007226bc48280390df6012401b8017099a1a6c678806b08762782266cdfd13c107262948d8082c301e4004814b02c2259401a8037039200e411e89af120a01ac4cb8cc713c10726004857882c300243a5807980da27ac0b0807907721ac44ba89e680f301e44f340f5806e005203cc16100da27ac0e98079002e007c00e81c880f303d40b08079099a173c4ad8039135d13360218069099901e607a80790d42010c266c06312fe13344b246a180f2173e4b2804912fe151478484cd91ca042c3e1872080f303d40b0806912b600d42e78101099a042c03c8ce511a11336080806919ca236c084892480f31a84080895b006e01a428d89ef0fe215042f4873f0e861d1c6898dbb099a01e4672878e8d4301a4350897f0e9f042c47245cf82c203d44ad8035120a03d44ad8161006a00dc28d85cf00d201b44f587e90d3633c4689874f0fe21a840358e1b1a591fc64f78ddb12fd1fa64ad8035006e146c2e7806900ee00040cb878f0d4227bc6ed89248f1f011447245cf80121cfc3a18cf11a2636ec1c780770002011c0c084cd110e23d2266c87f045b04dc10040f582c201b44f584cd12fe03d400b801f003a006c116840d0fd108b60e980d504f6251447d85350d620e9422b83e8839308b406a827b176d03d603689eb03a603d40e48101019e03343a7826504f61c042e78bb6839303d405889eb03a6272402580770d3633c4689874f01aa099469681c90f1d1d3e1fd885e81eb27ac2bf8009006a1fc43a783fb018e03d4678885f8bb208b23f8c037006a00e400480b104ca031407a8cf11a2634b40e4894481eb03d40e881cf0d3601dc03c810b030233940bb88d1030a234a07ac1d3039e012c024804512c2238c14e80f48e9f00dc01a80390162073c06981010e9e1a6c03b8001009601240238181135624044a389611226146c71d885f13251d3e4f58d130e9e23fc4c789450bc6147410085bd05a214cc4de474f99e207260e488a48b9f1a4469644cd82c213344bf8101139227bc2a189eb0bd2173c1168d7501a6005c01c803704ca251428e8d268b9f02c40e4801f1bb61cfc678841b1bc113360b081d1039e173c4bf874f0fe227542a085e9099a376c28d873f0e8633c46dd838f00ee000421a8043008e06044898175061a264c0ce8deb120113364f581d103a626ac01c8015099a010c70347f1816227ac0e481d3009601dc34d8dbb19e2344c3a187f1115a22944dc889f081a34b413280d4914b146c452838c915b02c40e48039006e26e44ab851b1b8222961f78dd48fe327ac2f48ddb126e1e3c01c8037131d1e3e11681d301aa09ec035474f93d607440e98017003e007444f84cd083a39dc3f844cd899a130c25d84c903a61d3c3c789aa913f074c4dc878f12ad1fc60e988e10f1e235a2e7c5cf12fd1e3e20685db84f603522e7c96502c227bc02489eb03a617a46e380e10c821b7428d82651b7601dc00b838b81aa08b620689ae82c308b40b0814b06b60d4403082a3071505860b0822d0b9e2d042ed89eb0afe3af44fb45db8296017c03080430512176c4e889610f1e1d022edc14b008604142ed88bf12d200642a58db88bb7052c02181050bb51e3e0a58043020a1b746dd80770002006445245db9172259400c87c30e81173e4f5857f029608b402f806102c2010c08285f50bb6227c4ef85cf051203b4512814b0086058411680610bc6277c285878f117e22b446685430e8218142ee88c90e7a14642b3478f829608b4030816100860414036801900ee1a642ee824d0fe20f9c3c747f19042052c116805f00c20584021800900da27ac26184bb07d2094450f88b51c1a16c410a833709f61fc449f48b580da126424e87f1126a1d04490489f829608b4030806d13d6144c29b824c8bb7178c2aa89c9119a00644f3853f078a24dc03b8dbb0e86159c39c8519122a14fc235895912e2280c4e08a211aca11544d182e31ddd173e116838b80da227a116c161139208b40a58043020a279c1e285cf1172006403b869b1b7633c43a188e5083a176c10b891113d626bc4f789f70afe37244f986470716265a2edc2171222150c4f5851b0e720e341c785e307f610d445a82350bb522d648889eb0c8e23022edc5e31a1226722e7c5cf003222e22e7c35106b60a840a583c5008604144f584cd098612ec26480770d3217742ed88db11b2371c47588ef0aaa173c47945db878a052c021810500ee1a642ee897f0e8a25922ecc51b0719173e2bf85f50bb108b60b0814b008604141ad835111522d0403b869b1a26173c11682250541173e4e8897b116a34b44a3422d829601b4126822d020a010c0b08b4111d2176c4ff89370b9e38cc2f488c48bb701b44f5857f0bb6178c49b8bb691d3052c036824d045a041402188a913d605845a080770d36344c4c28951117e23a471f8d63083a26d42938a09142225345064b41939228961e289e693ff235c20e89568b9f25ec46d841d131105860a5806900c6019c0218009020a25fc4ff88e5077201b44f589e712ea0f3448a88b912ca3a444f08019013e0a3422b8161120a1a642e749ff808601a44e2c06700c6239448a88b912ca27fc00c809f051a27124ffc0011be22292453c965051a23923f8c8810fe121f601e887c914b229c0c588a48597073c77082ca93f7045c0a549cd8012) (q (ReplayFast.packedGroup 6 0x3e245ec1e71956017c07c48b980720e9245ac01302f522c630585128dab0fac36a83e2915f0e4c20748ad8152098a454c0db03b9229e49f81ae85af0b5c1b048a58446026412848a181663ae244fc25d0b1522762ba85fa912b0dfc1b0489182c6076a444c4c5081d221e2c88ec691070834129487f84be1bda108c36b0422217e12c828090af174c2ea85128fe30de476247e9804e389228bc5450a2d1f962708e968fb70de465941618a4e0582154c08505511f0e0768ed68f770dac74247a980562efa182c12f06091a1e0268dfe839b073434340a1839a0282165c4eb05951e960158dc08f3b015471c479980521f923c7c0591b290cf629b833c887714e421d478187be1f6a3b0c03f1b4d1d3e26984f08e970db40a4862d05dd1d1e1118d968e83089c2ea8cdc8e4705740ed472189de1bee69886728def0df452c46a182da0dfc18c466b86aa0d1474045cf85460a9c0518e768af316dc3354409840a094a19ec03704f60852180c4030812133a17fc301067a0bfa266cd9903cd121e0248740887700f45b3438b80b204a40d6817a86a307440e980f483f714cc70f416185a2080203cc05f01fd010e03c80431121041602b89fa8087010c04085ce808704140a589cd13d61c8402183b91aea10340e980cd04ca0fec4d7817500d50416043804382c2010c0a5810506a2016c1ad8057054210ec02c81cf0f521e5404284870f01010e4e6816113d6074c06687210d6209941c58f070086017402d806b099a07ec2a68578899b074c06682651aea0fec0ba89ae871727ac4e681d30d6207441c5801482eb14a40ba438b939a35d44f581d3019a1694132838b0086016c02b84cd0af10586350816100ba173a22dc09b037e092a0b0c0791122058422d89eb0dee052c358882113920ef44d746f79392015c472845b02c225fc1a8805b06b6015c1508059008627344f581d3039e1c8c37d8081020a1ac406680cf0e4226bc13283fb0ded1c8e4f583bd135e259448a85351ab21ac43a2845711721b5c3b089048df702043cc87a882c305844f3445b82c21a841ee89cd13ce1bec04b845a8e43074c390445b93d6074c22d872184f6033237dc45b0772025c0e980cf07f6033413289af0def146c0358175805605d222dc087029510ee453897e82c301e40b083e1112105864f5852b02c23a7c0b089eb0a56352c0b0807906b60d44151845b08761a8402b8f0d0dee1bec040810506b60d243cd824504fd1bee082826501020ab237bc43b00121a840e986f704ca020406646f793d610ec00480430d421ac4040857993d6074c066827b00d626bc31d85790d911a8603c88908c7700ac29481fe887701e421d445b9112116c2e7c14b005a3c1a22dc97b1312015c20e88da82c301e40b0843b829607440e98891005a00520b0c9eb00f200240b0838b010222421c5c1d3019a16c4067416180f2041444880810f1901e64f5835b03a20d440e9806d00f205841c583b908b618ec2a986a113de10ec358801500c20a9c08e85ce8d430ee4391463b93d601e41c583b9112a0e2c22d885713d60e2c22d89ef06b60d4415183b900f201b421d86b100ea052c08280430b9e047402f88d50dba36ec31d80190036228231dc90f1229173e0e780fb11ca10744e4445b92fe058403c89eb06b60d444ad845b0296019c03182a10b9e3c344b2806d023a0d441ad82a1020a0d5c31d83190f4a245417c89968c7701b408e8105048635a4467879a88b725fc22d8101021623940318ce488b705840e881d308b6018c00a445b93d605844ad807906b60d4415085cf07160ee44f586b100f218ec6e1845a8c77007c4d7445b82c2256c4bf896513de1e1448a818b125d0e2e1c5845b139113361ad83511105116e0b08f0708b601e44f58dcd02c2256c4bf835b06a2010c03182a1099a173e2a88da2899b1d3c4d788d5003e1f0a22dc38b12fe05840a58105008627244ad89c48717058403c81d1099a006400d838b0f3a22a44508075048622f4458845b02aa0ba42e7445b80f20e2c2668019003622843ce8075117a22a412188b108b6173e32488c88717133400e806b13d60584266801f03a609ec1c544cd8c7625fc0b085cf099a07440e98e768b9f012c1ad8351039e0a8c35080fb0202173a350c8e50d42259231dc0790a9a1c82266c6f713dd05d61c68ce903fd05864bf8009029600dc01a8039002e01e40b086fb0e8e13340ba823d0c76012c3c787bb0fd21d2c4ff47e99372107447047bb8012052c01a8907083a23423c7c99d083a23723a5c1c9033a36f4368463b935624044a388e3132614a40858e3a82eb00240a5806d00720584266817507ca20820bac07902c21bec2668009029600dc01a801703a6073c67280ff018a031c0ba8575104105d62a989eb0a5616f42df85110aee088c11e810113d60d241ab82eb0e96197c0ba892b11f2249c48f893900960674712417583a2073c31d818102ea353231dc1d1039e18ec341849f02ea073c3f388af0fb11d2e03681d1069212ec0e786690c6a12740bf892f11021f2a3a3c0790df6154c390cdf913d51bee37d816113d601e444e800912c225b43dd8a168df705844f58079099a227410b801700121eec47286a18092085c08585cf80ee1a642bcc5dd11a91336004814b007210ee4d783bf13910586004814b00f2) (ReplayFast.packedGroup 6 0x26fa54ec54b0d0e177c31d41ff84d607fa3e2c10d17811f061358a9c8f7f09ac31d86fd8dfa0ae2266c30d0999165e3e087c50b2e1efa3e0c5950b261f02705c54d0ab209326afc5451abd17262e48d349c0f16c42fe41dd89aa0772101c0270a4e080a701ca8118ee0f0c62e4dd980ae026a00cc0191bb137fe024807699d300ac6744dfd859a310a6fcc06b191e0b3461749df8022277a674cce90721285e15d8a169af30af41998e788b4334c4279458b8b42162a2d9c5b30c5219b22bcc4eb0d0615e23b5c48109dd188673586210ed534ce1bd81de919335e446448a5866a22924ffc33513fd241e19b890691d305044744161804e0582308c2c70c2130461ad80430b1a0d241424be5803a01aa5ddc05f17752f260338eb290cb0dd44324a5983a2296257acd3309dd2b666fc80d485db0bb43ab82ea95ab2f2456a8af5051e2b625e4cbe518222f2232dc3690cb537e6009814e9bef0d0c18e4df5801e002406a4c498a5e3122083c99d0216041c5134a83801e0024066455f8abe144a537c03907410b7620682dc8db71b6c5664a69986a29a45378a829be30db433646fb8df613c26f6c3fd152537ae096814e91c30dac14088e10509379611886389bc310dc128494b885e252a228c2c108a137761e58c3a912b073c44a4dc1851e3702624c039074530d661a8c49077e317a537c3bd14dd30d61e283cb186937566f48412935726ac6c34dd18a7236d26e7c80b0556204a6e6c26b04d22ada6e4c5331ba217026e0c5491c4536f629783a2905b134c268882c85b70dac16d4d7586da3bcc3364d3f9a7e35d45b94db9857e0d6416089449b67243c06a4da7818e00524a5c2bf1295216e283885a9b4700cc1d046db96e6042c526462797162e443238b7888a3189c36d444988a211226ccc097024136566288c6d078a29d25cec7fd03de1f2a45cc53507390b7629a88b8808305140204103959a040c54941b9837206cc5ce4103820629320edcee503b50b5e16e82d69b1713ac6c0cd7f0f1935d65498111149935a61aa834705e5359e33583370f75018602f806112c1359646983609ac701740904b7185220a345b84be585220a345f24c11852630425d3c50f0a0e18ba44dc20511352a96552826f174d077627886bb03b91f4624a87d09aab125432748b5801e22d248fc205123d354e049812088e311c46714d4389ca350c3344ccf999e1972663c2bb198d353e29d86309a9b017c0bb4d4b8ec2085429b840e9a93191c6404d3f9a9e289c0898a5c9347002c4d14d1d8016002407b48b19162133a68dc3370416023c1244cbb81ba32ea68ccca10cdd27fe0b489fe9a0f171c7304cff82c627da39dc73b0435339629381fe99c3156c6aa48db897e236a66cc1371da9331e12a8365068132ee2e88e7e9967143c6ee497b86f625ec339456181fa158247dc37b11f61d1a658cce10afe212a653ccd501bd15e61b78578977f0dbc1b04bb784120a0a4abc57112ad2ed613f857f0a6e16e25d0c4e3099e10142324b77806a05325b5c2c506352d9e1118b4186fa3372308c4310c212a7e6408647191d296632982c706c12896009800d019d288600980ce91e7329465088f2910f0d9c4434a1f805a033a50bc15f13ed2846161831c941b16b4333468f80aa1a3c3ce4a0394061bda504c2a3066a280e1aa874693ff0b0c3a349fb81b21bda4fbc3751a7e393a4f9c22f054127be161836091e70dec4794891805e05321b9c373112127ae4bf868293cf15d412949e18a3a0802350c3370d41277e004814e80770bbc01d82ec93ab00bc12440d1801e00240684905841624124e8c36d0c5a139433649cd87721e92238c4a908e12726298852d05e1271615182a504be329a4e0c39319fd26f65f88ba104de2a7a4dcc227054926d632a8df685330a646cb417382e605c400a46a1857a1a82462c653118926ae01a803705e1243e01a890e9347002407c499d94ba2b5c0818aa2932f142431749939c9e11f4215898f82be3aba4c4c06702f524ae1bf892a912b0af444a498586d23962454c37b115125fe27385ad0cd925ee3bd86c10e45241e0a2890692d31dd44b449759b1200246d049718d0633ca4b6c16f1d610b6e1aa82db050125a61b88cb291f7056447d4965877a29b24b0c2bd0631256e0f3805f195522fe45f827e92b32dac565829316ed255e2b5851292a30d5413f4925840a0dac017802d12492536016809a928f015c6c549458866133a47ac37b1c9e058c47a494186f219ca49cc05902f524de016827e926b00bc178492b82e63a3a493c381197508462d58210924b330c1aa82ea85ff057c17f492184ba0a0248fc2bf02520baa48acd851281244e12c836d0b5e19b41718280922316c4141490f84160baa483c20b05e11a8611186a0920b051417549018072117a47fc05700be070a47dcea911eb328c0ed48f39d9232c40ee48ef89663a52475c5b11aed08860b5822091d3059c74448e58752108232cc6130b1a1962471c1d1057e32ea46cc0f311b1228630c84911c911c166a08705114123861078d76915f138c45748a58aea229246ec3930825228626d85971141236e1fb88bc91b303c400a48d783ce33040bd48d585821842469c2bf0029234601c83ea919f00dc6d048cd840a0932464cd4916e5231616083609183142c66c48bf84b6))) (q (q (ReplayFast.packedGroup 6 0x35ca468c269157d22ce61a83c3079a0f2461b488d87760f04535484b878e29c23f5c38119551e661e589648e870eec536473d857a1ce61b58e828bdb1d4c2f646fd8702079a379c44107211ae601688d08c8317a4320459b8a0e14342de45038d0e140c2cd4671877214ac66d45678a3a159a325c62d1af118561b4859309aa19722ecc52704d220246c645d78a4e0b3437e81fc8b7316e45c441ff8a4607fa2dccb8b07822e122bec4dd09f1157e2bf884b0b711566015838e8a7b0f4c35a4517898212e44bc441b80921ee21f8c65506ba0d4c2eb80fd0ab20a821b8c5590bc10b8e20d86f28517194c2ae888c839b224c1e289ca82170be44f440518522216200cc05113960064085853b046a08e44f489171331042e32a86530abd01460288893003208e44f48019021628542ae81cd0c8e192c50289031445073600c810b142a157411a89a482170f142a1804b003208d414581cd12ee26444d083f10416081408582e30e71042e00f873f0e8633c46dd85d900ee0fec0808111021622cc6c388de839b0a2c00c8371039a0d7c51141cd8096006432986510a760fc417485170fd61a6c678862f086a073228bc19d032223dc5d7890887e3194c3288d4e86e300643298d8f13850a2e00c823505150d7e3298d8e85c7178c47e428b8ca6191c6c789a4803300644b3415b867a048a070c6550bc100660288893130224b40ad86dd1b76177439e80e1078a012400c85170516248c198863d13f10a2e4f6833d1175073628d83cb1c2d0386070853d0caa132c1af84c10972272c67089f881c3248c4af815b0bba1cf449689bf01c20f2c4d840e18a8a159c2f180491302272c070851713e224a44f6415b809224b40ad83b9078a26043a28dc7035727c44e58e3111cd056e49186530ca20b8c496893d130215f43a18dbb0356007c0ad8dff022a24ea0d5c049125a24f44c08dc7090e0a244dd86551ada270a0adc923125a24f44c080490afa1d0c6dd80190e7e33c439e89bf090e0a2c6e387450a8a087c17b8371064a19144b4801f0bb2385c3cc87eb1bfe185408a868907e2056c3bd867082b71ae40e681ab02b61a322bec9bf0092371c2a2821f05ee121c14485170ace178c4b18969003e121c157828b0092371c2a2821f1bfe1a6c6dd8cf10bb215f470b49698ca6270c66989ba92c703f450c457d8c2a14141f8857d12d1257e329865105c524f64c080491b8e27c450a855513f10b8e1718d4e8a2f17ac28b492d9246090c4f44923924601441284923924615ac39d89fc924714c4478491b825206c40bd49178c8e27d2481c53d0ca6194443548fd8e7626a2478c6550ca6144a435c4550c5d1fae1e58e048e77194433e4051846e0904028873b13f11c9639289e28e770d641a983190c791c961e389b08c873b8c41342b7973a209a028c051077228fc15b46379782281215bc9db00a2090411b82b713f10be64e583bd13610ade15b82f90782278a17cc9950c96273a15bce1d077200c46d7810105f225f44b18e1f0aaa275c2f4828f0c7a0bdc15b821a85f30ee432983bd0c7200c46d78101036a0d2c1ac85070aaa12944c0898b12ce27c44d885e91b8a115c32082ef04ca0852028c2450c6e01444e982f902ca284a028c637048a1c942ee8241133608dc4b5898700a2246c02a854b0f3a1b7c6e3868705120bdc3f5864314150be612282370c6e261c4d6896b0caa0d74265835f09820d4c25c89830546282c147896f141626dc50089870972131c29b853b140e283c22e84390bce17ec43540518caa01446b982f91b8e14fc10c873b141518de39285dd048208dc32a88fd0c6e240c2a2891700a235cc10e8dc7133e26941448d6c90cf079c07d46378c6e15144814637846e090439288fd0bba219c4818745043e1fac2ee86368fd70bdc12089a50e4a17746e388f1143a260c49e89dd071624240cc895d1776025c3f54903846e259a433c92d1a6e24b411b82410e4a23f42ee865512e601544c68867051e35b44eb486780aa257c10d82f71246219c0cc838b120526361ae865306a60a24151821b0aaa37ca4b9c237075a258a4aec0991041219e43380990fbd24b611b895d12e601544ee4923925a0154491495f932a01544af498b92ce01544e5495d848225724c1c6b7048a195432984c10972155c2eb85130a6e18044bcc4f91b0925764d286b70c96281247ec5dd12ba25dc4c6864b130605944be885d0c791c9612082450ca21be4392898712ee191c4c5853b131a192c4c18dc512f233dc28d8435071e116401488fc8e4b091411b82410e7a1c944f44e1f8ca618e270dc5070c7135b62aa85e0942b1954329853d0a25276e12289e88e770a242f0457b851e15ec39d49ad8caa132c1af84c1097214f44b7cce114251c9632a84cb06be130425c89ad0e4a14f467089da8e4b1954392895f132215146ed8739133e178c6b647258caa132c329835f098212e43928ce10a26155c4e18ddb14391c9629b853b0e4a1514323896e8e4b1c943238a14935b26b470d8e1d0ca6387c34589c29c3f1ce42f1873313f138762a1854512c5386e32a86530a7a144c2aa89db93b62f0632589a493b726943238a051b8a288a4d6cbc1132a275c6ed86470c9626b44ed8dc5139d2f064f885430bd2376c2b385191362266432589e31b8a27d24dfc51b0a32) (ReplayFast.packedGroup 6 0x24423cfc651177d1cfe4ac873e8f370dbc494473f95922b3c1478aca8e770b9419c472586da225237cc37d0645044619881108d2713a40f345bb893613746be459799de1daa2c5c57d09ba3932245c597152a162c2dd8a8e839b122c0e6468785260a445e3448d891a073232dc4d50cb51956223840a83372eac5f88269154d05f60be819b034a069c517417d82fa29840cc8a3282fb05f40cb8b1a8c6f18dc32a818b032e2c0a32ac6371466060c5214637833606940c78a2a8baf137c73e45c194622c8c1df8b208b7709ac54845978b162da41348b748b1709bc1368b648acf0d0c18c455f811e081c12445598aa2377a088c2231a41041e4ce81071452044454545438b2e1e7c3d085910f4514764468a648a2f236415344c7801e002406741b989d206e2260c3810e51121e130858a83b7057424181da88ef0e0407781e288b702c472f441191521aec27842e388ee0b8a1f8c939001a36ba1aec4d10d2639aa17cc25905f10d6612c8d0105f30a84666889904fd09ce1b68668843f007402489b3043d0426139827906c101160228109034601ca05bc26d016d0a2e05180351959055e2aa8cf30afe055a143c0630761073626884ee8373137c27d417580720b741d2810b8a7219b2070c581014e0fe2028c50d07f10016070882100a227f4002868702ea06e42b18dcb021637144c0873b0bc636140e682870202045c45d8019133201ac4fa82690bad0a1e01984c106a636bc43341cd8066016c0e685fb1d221ac424d811f0135073632a837083731a1c6e581cc80a306e43438563000a01420dcc9fd000a05d434388210ac6372c085873b0caa194c0dc829d0bf614d411385128373372c1a98563021637144c0873b0bc600641ae82a711ce17d40dc899900d627d417c85d68373043449841ab80660e7a0bac0e10d0e00143298d8f0c6d03863438563000a006412540bb8a5617e42dd40518032094a011c6530ca214e443540059302255c4fe86550ca205d40d5828b0066014429a86b10d5a16ec1fd85f5047622ec00c89f100d627a44b38e0f0d9a1aa436485dd04d2008c6e38005017501460ba828b03560d74260835300a2016c02c805712ce07ac150808111ce0a3417c879b01b620da028c95713d227f44ab817503560a2c4ed823b0a2e00cc00c845b12ce01441ae83530a3a038415088e7051a0be440340e1820237140198655099612e408b841503720e841cf850708ae0d6436686e701c20a2414382b486b336340fe88cb05a2228a028c35d06a617ec15189e900a20fc408b835880a317ec1f882f913e2014447343f18bd627b21acc1b910b20a3c4f8428b82ea255c4fe801905160d641f8806b13d20734208873f1a2634b400e8892882327b44e585eb0a86159a1f8c3590356195432885350d6216ec2e085f513d2276c2f180190ca607342d4824d0a7e089c2b388550e7e17446898e0f118d0d6600c82f90d6201ac13488ba8517255c14542f992fa27b2145cdcb13b906e600c81b9115625520dcc26b04d2230a0d5c01906ba0d2c13f86b112c905d64ab89e9035627f400c86550ca201ac4d8802b0a5205d44f885410bd206e41458ddb12de1cfc1fd8cf11a2617042ac82010a6610d443c89f4851726c417c83cb0d6a224a0dcc5e9003201ac4d8802b06ba0d2c132827f1a5a1b3468986e70e7e376c17c87250796224c016805d037e08ec04d896702020a3c15a41759362006403586510bea06e444983cb02ea09942df8cb107f60a243d286f90bba0a2a0bac3cb0bea0064035802b0ca205d469683fb0d92157c2ee82890517121c14541b9837200641ae84cb069612e432884111a5506e64f183f1005a0d642638117014606e404d49e380ae0fc24eec019049906ae4d889ed0d0e06ac2a2828b93f20a2c4b3468792ae27a20d5c5210972132c207801906ba0d2c14085eb13ba0ef41e5806b12fa224c0158d2d0d921b342ee874d03560ff445d8db711ce1a1c11d8966835725f4708823b03561a1c4b349dd803201ac2f58521005609ac69348ab84da22aa4edc01900d5275e13587b892af27f4328867d0caa194c4ab49d38a9e18e20d6c02f00b206b404d490f850a0a040518d0a80c30df412c82bd035e238c0e98c11121e005403089f285d70d541a382ea939f03046d349c393862ce45238185160d270e57f8a2f030628f244cc53711310d461a8814a937f00346d849bb8c0a2daa4dbcc6f15660ff461d49ad9282328c6a2441986fe05b41998418867f34c473342e388561344276872b19421c5c339866f08de0cfc17147718c3213643b8498b971e262c5c249a981de0e0468049a592121f6a4d0c6831729256606c8958933f0abc1bc8cde8b930de42e4495996e225624cdc9091c9d265630c865a932313544c6cce3090239ca4c5c41d1599261e13782691805260e1bc85d101ba396a4bec01900d609ac4c0496586ba2592310c4d9085604dc310497986fe079a4bbc01904fd25ce6238c5d077e2a024b7c51b0056339a3f5c0ef0fd525ae6678ec892d32e046f68b8c92cb00641404963988e31741de8c8092bf00641ae834b050124f65c28b8908d62cea49dc3c514cd24b604a8120925316bc42f4923877e2942335c66b0f75245e3968ca91cd5242669884ec92070aec67f48fd97f22e8c1378aa091ef09ac31d48df8a92)) (q (ReplayFast.packedGroup 6 0xbd46b14a05885e12923efc5b50411155e14385568f9309641be8a188a3b29a4459851c8aaf155c6e582a48f071f7c15787828ebb1df405987c88953120c1ba875d09521c822d0c5a10e69263e2e38a1c8ebb263c72742ad89061d720edc1db104500d601a8ad885570aac15649f3866225824f7c4eb13e525de12f8b1a90d70dac12c897710d5244e1aa834705dd12ee4f78894862719440d780610976244a0edc1db140a13ac6c080d30f1a2d9440541db940a134c24184eb1b0213bc3958ca103b62e5433f836f039e13ac48a8e4f103a2504337837f17261714409825906260a8a0edc4d303b52dee2cd8d0896e31cd44144b0386222e4a502ca0509062e742698b7b10260e0407784ed143a1cac2e28b7116052dee24184d30ce920e6727883896eb171450e48119c9e250440845af8bfe17ec2d7867e96e3328407783811a0217143374a0596e2134c24a81db09de3bc4077872b103a3284502866e83b71ff41bd81da9073250441c4b7189a61254277872b194225044094b6986ee076a5b2c0b315252cfe10582529673025c0914b1b86fa35aa2b4c5d50ad12c1e07480ed002903d600c80f496073bd456bc11f024200b406a4a1d921219ba41ac595106928361bc8cc68d0f022c091441188221a1c56b828f15a527e61b387f8850b2dcc5c7828f16dd084e74e8a0d050a0a0c12e8d6f0426144a46acef311a910466028bdd051a2bba0f8c1f1082106861bc89f882fb05f40d0493b8b5624ea4acc36b1d5918861bf895888fb11f4310499986de2872379c3d3133104461be81108af7149437941ef8a9215ea0edc1ef03b5145e1c085168277009c09d406186d601823dfc5eb0f7d2bfe062812295eb125457a4acb84b609741fc485389a6208a33ac3790ba2242433a42ab855621a4158885285570abc15588609593315c63d83bd188103d612c80f4934f010c4d38c108fd300cc1d245c989a61722117c047030a1fa207ac22f01ea0d441b046618cc2168c72249a78b1a269a07ac2c5046203d255fc19116a52ace2598de2954f0d540998d6e954317a45c74a9581f61b6a49bc207126d0f5e0a8850087ab0f541eb8de09523179c6384a4787ca0fa401c85730749288e1288a2304911ea61e487a883432dec5168a470342293a547c507167d2a2e6c18a7194e231e42f48c8294e3179c2f58c7a94d7131c4a6457f8bfe15fc2f04a65879a0f1c533483b81b6037441d45698ad217fa444c4b51111268627589a094c3139c6ba4a438ba220ea51ec4d5105528ce2688824945f0d3c45e4a2b87023372511c5310aed217e12c885e927715c42fd492380661ab243bc87712760ef4491493b970e0f2c525487796fe2e0c1e28a4890e324ec061801490db0fa41f2852f074916162c287e781560fe23f1c7e30fce0cb4436486f90ee21c430c886e9277288c00a44458c3211123cccedf0f3224ec619486586f22192511cd6f0ea928862da8634943b16bc6664a1985861e7a4adc34f12b635ba50bc32b1ce128561bb80e313f1284e24984ec9177142c45d4a0f8fa22e224bec8570bf9173e2e285ce8df308c437c492791ba22bc4938a8312f927ce3e889f28b4b0c1c3cd853b04b2073c1c0879f0e82182442b85a50a2528362da85a30a25282e1be8ebe940f127c7524395872a104a502c5c51db928063298d2493eb081464e4007800e1b22471c9f50745163e2c7817681970e040e785b106d609641088d47118a257c065885711c6145a1f1c3e30ab61b52385c70b19751d76196875c93fb0e0426081e702ce236207ac59f01e927e62e88e6093eb003421949f389462e624f8c37703bb038c0ee48fb857a0cc447d456f8ade18024f7c25f02e527b64f48caa8e171a5c3bc8940884f1c2c21349e981d6039c00a49e3870223640f149dd81d63baa2cbc4d50b2e338a4edc32d0c991c6e38d84269397340c00a839b08bd27063168306936700e465a49b189be35f24cec3af0762141c00483a08ccf0e7445c85390ccd2666019805d0135261e31e8b928e231c4422149818b8e396a4bec3f71a0503d612c834505860a0407a8ccc900320043fc46bb8d76399a4b7c9550956260a3a8c4a908dd17c62f887511d911f8e19583290fc5259e270866c90f3373443c4965806a28840a7495989d205cc0f3495782da3bb40e080e701d6340a4aac3790ba234d22f6c5ed0ed924c66688cae92530a340268218862f0c5c33448e587de2392493c8af098a2702488c4e7141922a601388a8920b15d478248e788a6129246bc4dd0949232e72b8ea890bf0e043cf42098412217a463c4e70cd915fe2ff857f0c01230e10788d28bb700dc2ed48bb8a2216f21f8c1b507e122ae28383a0901307fc13588089153049c09d475d89aa186c3ae8ce29147115c16e489f801a00240bd4303861a0c0c0994801900a39ac400489983a23a7460848938376140431c488d84b21bda1acc37d04b20a84117865106de0d6474e81d113dd0d661b7865106fa09646088d2506b121e64c38aa282130064084486b839e249a379c0290de5219e1e1888c8e870f243a14327864e285a325c36d0c9516ce27385b284070b4410140e1880e03822d2c5a5113d21664ad88d686af0d5c6dc42d780320b5a42acee1104d20de19b8904900f3aac39547a5858605a46cb47a386de16dc73647a18192) (ReplayFast.packedGroup 6 0x6bc269874b09460b240ec81f309d619343ff41af89020b240ec81f3094606bc3a5864b0e4613ba251c4810d76128c51e46bb83b21aea251c1af0e96192c251474b859207640f9874b1092204a3a5ca3303b2120435dc81306ee1fb212ec1d912aa204a0ecc1d904b908961b98093066e19441b6871f13a21d2c2fa85f90b4e18f41a68c7b0449128e35d881c86e70cdc15e822313fe25b468d801501d221fa0ecc4a303b2135447d88f5103d076627881af0e5632941b9881d066e0af41be822313fe25b418c8d1b002a056412f89fb03b11c862c680430601128e73381af09461cac19b862d0292244c3a5834d11e51bee395872d194232a437d8d411c9e210a37dce4f10891a1615e87468947128c12ec25d0ff9128e41284d10ed5125630c882487ef111c180431383a625da12ec1af0d42261a0eec63d192106be12e82c903ba06bc2758987196219fc48a88a6835f0b240ee825d09d60c4c4c38915134e06ba189c25d059207742758915130e06bc49f83f7062619fa1fbc25d09d61a141fb89c10fa224ca1fbc6851382128a175c49503b50976240825d05d60fda12ec4810e4213ac12e864d092a1f5437d472185d612543e3425d892a1c843ae84ef0e5a32a412e475d89aa13443fb472193420b243f881dc892b125441c875d09d61c84326882a8e4320e41bd8a330e4120e617587fc8ebb135437dc80709dd0fde0ed86fb09de076c3958ca11d521f1a057c25f01d20fdc06080ae844f035c74c422584a2094c11283510eba094400a88d31aca089c4da8ba50862235228fcd5b1a9907be28f81ee8a3b29a428e88b310ce212a08ec23702391fd663b8b5d08d631723e7c4b51d191d760458b3e8b530a94150854d1749082e105893485d70bac5ca456f89d6128c3e88c948ad315a42d4856f12f90bae17581cf0592077427589871b0a06bc3e780ef03b61d723e7c2c903ba073c4c384eb1b0a06bc17581db0cfe0db458d825f15ae1d7606987cf0eba2a4a175c2eb09d6193433f448781de121c33f47f186da29823f7cb5d185e061c598462b8ada15cc28942eb89d6128c50740e58416275417540b5816a0392243c36d0b5a25fc315862510ae121c15285fb0aa63bca17cc0ef0702073c12c836b1352032446282f88fb309641b588628eff07cc5ce81dc81bb03743bf47d589aa1f5235dc6bb06e51c8e3958ca110711bee26987ce83bb204c39181f30fb20ddc37d81dd0fe91fb60718ee68df713ac37d87ef0c9a1fc43f646fb89a21bea391c9eb102607cc4f781db06da25fc316884906ee1c8c360877b1281212642484d112a927ae40981f313d627bc3ec89f10fe927be51e8b690ff927ae27586830e3e27ba4d2c57507d101fe090811f00fe273a4cac28b03890bee0e589410eea1de43bd86e10d820bea4b8c4950f95201626a880492df17842a68600919f024c74d476b900e1daa429c9091d511fc626986fa8fbb20ec3d341f3902607cc40c4707919e34fa273c9a31bb1132e1d48c5080830bc402084551ba109763fa87ef132a1f720f9c1f304ba2ebc31e84cb09d6139c429865b890219d2273c64d0cfe3242265c481146619d21bcc70d0e0e327c276425d8f1a097427589410ef61c341bc864d1d7620921bcc9410ef61c34240882b09aa13b212ec70b104507ce0f987cb03b613ac12e836d09ce1934412837912e227ac414858d0fe2202a1bcc4d106f225fc30985d112822bd43bb8ceb02d6063475a425d83b613ac41584d50cfe125412e89a51051097626a81cf04ba202c1b489410eea1dec654870d1cb2196c32e88250c261634509882111ba0e4c45780c1156613142658ba102860e54041812083e71f2c3c681f312dd337e0648e7a99a303242d88dd50f4109761b585b11c0e39bc300825d1c110e5607589e9139e0e52667c17112951d5612d875496fb3bbc7098b9293d7139c2db89708e2f00b46d0464d86da18b44f5871e88e3186c32687590eb61c5c65484709397138c4e54a1182d2284258eca6514e91f861a287e096170034004817e94c7298c5be8197163929965328a1c95fb017c68f8078945b2c2c57e81931459331e53b8d95078229b248cc00b1231020e0468083002932ee091811f010203fa658c65106b206bc0768898815b133c33080ac995f2b2c26741eb82e607aa655c16f02d23a721a0c09502450bee1bd82550ba2038c1a082fb052d29864bf86250c5616b442b84870bf615ac5304ca381de354a5d7ceed02da27741998bae980b139460249019bea0354681890098f703a477a4567868a159a61ac2c302823a22602c5ad1805099e1b286eb04ce0d02601c9cf08292fe61bf89dd03c605c44e7811e8d0f031c3434bf1812632e25e0c4851ca1059e077816708ed05ae2448bc082cf05ac0b389cf1c8d25c61b68970882b104c20a839b07ee0052154c2a904b61f5a5e0ce5512812efe0748d529777340c0e14baf81ce024c5d5c7d70381255e049833512ad2e8e23b80ef02ce05ac74e8e468abf088c4ff888d066a03b4074855f00291f5e09f81450029037606e80db0fad232e75a8ced1cb10d9e30d8367119525ae26d896a888b10ac2224b9981b2396a5c6c6970ef219ba5b2c34f13e90bee17d8d3295b3137423045578aae0eba2dac36f0b6a14b43364a1d987a31b41e48a768fbf0dbc3ef4a198766))))) (q (q (q (ReplayFast.packedGroup 6 0x16b441541eb83ea07640778381015e0004254881d052e07ac194c8251466123430f8e2d19b10a5e27584a71042155c23f4225816a078a110c97b0ff9078e409833f128102d605a81f503b200045ce80ef064e2fe440e40b5905607d424181d9000216b45ce8813065a05ac4a083270c3e02d43bd881d104a0d0c4ee8c050ba205c40f180d906f107ae46e8393018e2acc0f5411d81de0e0412c80c90f42047415041f580021f2a0ecc001009d07562e885c7107902e600981d8812b088403c40018002022405c809502460324411400183aa022400080b9125a036427583ef0ffa0dec72d85c50aea16ba0edc49d1775076619b87d712b102e6410808901261af441181d90172134c044855f0926266c25187fa83b3022466f882303ab134c0448ba30449018619980608173204c269865a816b184c30f866d09ca2092000c0b50ffa20a400080b90652022412c87a303b6208a05cca3d13b102d60448ba3102620a400085c90fb6208c3bd82670e1a28f4278400180021ff40e580b9104620a426980b503b21dd43bc83ef0b8e1a5c20f84690d4500060ea80b90302040441181f50d8e1a740448ba3102620a42e583ef09a6060408080fd128219d43bc877b0d2e107c23483a90d4a208404a8001112d02e61fd82970172135424081d881730fec05c447f88fe132a20ac4e3082912be2718c02890f18dc516444589b21112231c337119d109623a8a64882f03143ec439783a21f221bbc1cf10bd0bae0c082ea86cb0b243bf431781861d5217dc6510cc10aee2e38930817b194c18b40b981122e8c0ea80c9052e195c0808265030213ac34080fd105207d440986c50b961a9c5628003817a000c05c4297904620ac133c5790111097604a849d07260f942ac83ea84ab21e40354217842e2a9413687c0842f2f0c4688c0e83bf024c73d8d53039b26540e341c982420a2c09140298a6618c2003c029000e07220b1c917039901fe4ff807e811302240b1878d0ffa0dec2408ee8838b31e461e83fd1569058e0b1882301121ff41cb84d3038a285440980e903be22942ba8b39103a03544cd84750d71077e3fe8821100e284a0b1c80b02c6204c12a80890ffa0ddc0e2801710320d941cb80d91282174417d8779103a1b8419a8297012639ec10b80c704a209242b8821482c702243fe807f002e27fc40e8163090d071641480890ffa0e5c06c81c509560dec4c041c5811207143ba80b4838b02243fe837b10160e5c00b881901b2022412e80930ffa072c05a81d90ef611d436081df02b22fc40e281c3103a0c9409a82bb04cd09761cb80d90112024c41487fd03b2109412e8475074e158c1e0839b87d220820b4c16918690e5e0448d531dc61e343fe80db15990ca64d6881283b7134c4ec41d9921202d20a3c15503a2388205ac8291d421ff2059cd9f1b46118a044c80b016a02cc3c681d90652208c240882b09a6022427684e502da32dc776872b186a12f406c870903b623944f18821028e0e5c36143298e0a208a059c017103226440ec80b50166138c41585ad03422084194816d196e30d425f81db13c6051c1cd8417005a0cd40e0432989020224171877719d60ea43a841a1893a249a059c329034202d406980b2865302d43c640b39046202c41485950166171c55b8b7b15710776240898e834306840ec80b509d61a0c40e816d196e3bb461a84bd03b603cc07889e313960e6c0ee849d10420a1c648867112c507761cd8ab28343068417b84eb0cf607720d0c0170342184c40c8e4f0652120472a41a1816a076400b81a103b512865ad8c7508d6316a0d0c4e309d60e040d081e703c612f407980f11a0611941cd88d911d20d143418668834305642434167984e09ac5f540b582ce02d4651881d1dda03640d0881282cf02d465182f702ce208a243c81906520aec4fb416789a612040b340b583b2255c05a44518ba2171c3d54373866a3b3a171ce4f10390a56727881683b71e344058295102506860d0882283b30b8c41241679212204209fcd190ec902d60b381f31016207440989410ba20dd43ba8a0d095e2e646a94017802e134c411801709d628cc3268a3c802f005c09f8d8b035d005e00b813f009f076c3e54017859204fc3bf81af09d60adc077801717f218f4243837308a215a425384811929005e164813f0efe13ac0d782b701de11dc05783fb02020a2425181d902e6005c063811b094e120451f868315f22b0c631809f009e02d208dc0c7011a046a0ecc13f09d61a0c1b9864d03b225c427643738c7a15ba0ecc72b0e5a328465481d90e6a218209fc2c90be204fc112c4810cea204a09fc373044a185403f813f1d6d0dce19b8615044a02bc1b982bd06fa25b43eb807f142205a43d285011bc90dce251847513362102112c337044a1a8432542258c2a0dcc23a84eb1016185425187230d76128427682250df51aee04a8121024603b407486bb17551c8e251861509d6202c341874b0e3e1c8c25081bb028a0d0406a80e902411d2e23a86fb09d91c8e275871f094202540e083410d772c2c6fa8d0501a91a8630a87c3177e1f5a325ce930c2b06bc1648ee30be307cc35085f08113266c40e407f815e01fc07689cf011200522f8c81d0902266a251c48110a509762e385f083b320ac30a8828835f0b240ec81f3035e128c402825c835f) (q (ReplayFast.packedGroup 6 0x5c1dc8e311a2e1e64120813f8e660c6a07acb21164e0ef45914017852e03d46c0801701e303c431040178b8a005a07ac95d1df503be06f8b670166329c14140b381be304412c8b67111a088c1be813f10ae280405985f504f217cc126824b066a03d407780f1172a360427e862109d2024410440f586fa037c608825916ce04fc42b8a01016616341b185c501ea20aa059c37d01be09645b3813f10ae1d04661888d0506058c007801301e203a40b980b3048206bc1188ddf07d108c66ef860107ce19fc10dc4991c1906be446816301e22d9c1be80df027e215c0748c1104b2280405983351986004c1418207029a09040078173044638c468b88210a3a21dc32181af0c0a182c39384a4835f05dc3f040b382c6004c007888d01e20df45b380df027e215c11182c51b2e05dc452825919860a0c074817304a21e3c5b581b5016605642e280d90cde1dd43bd8ca90d8234cc4004173858a088c1be82430bee15d412289bb1b2e38c468b817702e6380c4104173800234fc41081730f5e126c321896910e905ce1d48c5882c7037c141820716ce04fc42b82c5111a088c0b18243048a365c091817282c7037c141820706fa2d9c09f8857058a178c446822304ca0a2417b823116d626ec6cb82511a6e32b40b980930202025c3e586011a2e19fc0d784f702c506be1be80df18222d9c09f88570e82174c300867f0506345c1118b6b058a365c69b89bb11e2178c446858504ca0a2417b88b109ea058e4108497136e086c15a8163035d086e37286e319e2177410d8be7162a15ec5e8421b8f3a086c2a28c5e8463037c141820706fa304412c8b67027e215c500874111e2174c661888d0b0a088c19a82410f96180433f86211a7e048c0b98d5b0fc20534118863709ee13d4458417382e6331209fc5ab176d005e09f87ad0f2e1ef400b87b4827f1f2c0f68803109e20fc423813f110d082646b84fa81bf22345b380df06d609dc11182e3049a08242b185c5105620a4411881909b616442f68ce285c7028c08b8a1e84132d9c06f8277111a028c11182091aee287c01c824d0bee15d471882d592e62082104cb67111a171406c80ef10461ff41bd8e6081eb208c4b587fc81bf22340518b6704b20df406f80f50502082401b8857019e296458340f58b1a16ac02180f481bf2d9c446822304b20df416a80ed11323a74161836119aa037c4af42d58146131c5128d77143e243c10380df0a560932165c259176a333215bc00b0012105c07f42ad8752315a0fac37b0b8e19dc3bb877919d61a5c0fa846e855314ac06f42a7840a0dac66182a9175108461a18bbc83e7362436d41f193ea23ac661419b833609ac1368a9683c7018c52b41dd9d3a048a0ecc5ad12222acc4d988ee835f305c60983c717e905b658e84251bba28720b1c16317de192460641638c8e19145f6411d89d227f2079c60d0baa18e2065c37b01b6341a057c2231411022645d8432809f0004413401789b60d9a000c001015e013c2758d8b056e1f2c00b82ad1031000600080af0112135402784eb035e1e3442a811d01e6032c4c6881881e7000405781af0f1a013c08e808904b213ac42a83810596135441183ef03b220641b58211118a058c42b82e3054e1dd407880f311c21bfc22d816c83b32644057411d815e000426a878d009e13ac08e8854835f02bc26a81dd105104764c681f2815f20ac057804f09d635fc05781010112047402784eb10aa12040d78813133216943cd8259144a208c01b851709a62dd20d7c481015e260c2558674823b20ac0578101009e20a46c5808903ba134c2bc8822816b174419f40af815e02d43c6411b93b61d643ad8ca10dd60b5433940af809e13ac3c680010f960adc00b8819015e0c9c40e40af809e13ac00082b703b225c44ee811d015e11dc0778173023620841d883a909d61a0c2538c62802f000400b836482db09641b5886b118609fa027c1af009d058e1b5889502da0ccc20c835f12c1013e40c8481009e165c415404f930e0bfc0f8804f03c613cc39786950e56328417c8163065a16b42f183fb09d6195c4ed866f1aaa185c30e85410b9a14143448d150e920de42cc84a7172d0bfe2d0882883c707c40b181e3009e0dbc17f41f181120dbc0b181e303e20bfe18385790b66188c42b8b6683e30224411874f0e5632841d68b7082c7058c412835d1055058e0b181f084cf328439a41f186521f2a0b1c1e302c60bfc044882504ce16940f887fc82c70e24412816310550e2641684ef0e563284727881d105a13bc1c4872b19420eb4044804e875b078c1be8259072e26643cd80370b9e19ba1c4c82d09de1cac6508b7086f310d41dc839307122e02118c97b0f2d03d612c837d1402215c12c837d1402337411880f50b3e0a0219fc5c710d10bfe000878c83e313440f842f981121f2a175c46d0d450a5e3c4812281c7038c3c5429580b205da112c3451bed088609b882483eb12b420f411d816a03f408e80b509d61a0c69e41eb8b6e34a208ec0b51051005e0ec82f9002d02d60fa80b5023a07ac175897b0ff107ae0008b9c823b076405a81f3023a005c077828903ea120c2f180010fd611dc5fc8295096612fc0ac889f102e1ddc6a586ed19d61a540358bc108e60cac50b82ff0a4e0eb46af8d54816b07d4156822503ea02d40ec822103d6) (ReplayFast.packedGroup 6 0x3b4074804f09e201a40f58e7509460dbc24d84990aae13bc2da85770a1a15341fc8b6702f204b427a86690e3e11640b5412d913201a425186510892114c23281dc812b01a40f5804f1cea128c32880950936126414384ef0b6a15dc286812d00be2bf427480e703c2048c1fc8cc11d3904b6251806909de16d40278095093239d42bb850d03d619440a78899025a13a407381e702460fe41a68e9d08a63a22096c49b025a1f2a0a7c04f012a39d424d87cb01d604b609680fd171e2cec05fc15d03a9025603481eb009e128c1b78651012a04ac0a780bf02a619b4334858d0b4613d402183f90246133c13a879f0c1e10ca0a9c4a300d202540a780bf01fe018c27785b5121a01e40278e75025624640a981550c6a3bbc30286090aee0c8c24f816b8672076a0a9c4ef02a6127c0968dd71725054e4108e9b08c6054c3e5812d0b822cec0c28a4c829f053c05fc0bf0245053e04a812b123201e407f890d00c60e0c0ba816b1136053c23b416b809e184c251806909de16d473a86351dde18142bb831f093e0c940b587ca825b1f2c07e812c82eb128c03484ef009e39d41b7866d1116048c13d824907060c2c19a87cb172604b605a82968257004c00880fe812b01a40f5804f1cea128c1b78651039e13a407380eb024613ec74e80c50c420254095834d03c205d4336827b05f604b417981db06720d7c41441db83821f2c3f189c282eb128c1b7865f050214ec0a08607040a18d20a0c4c507f204cc1748e008257073c027879f025e1a4a04ac34f15963302034c069012a11540954069824201a4095c12309460dbc064817480d3013c2518d7d00d204ac4e8862d1382168c15b86ad0f761024160862a8257013c03481cd094635f41b7812b018a05020e6c1cd024504ae02784a31afa01a41b78123017e03243e584f902fa130c21d814d0cda0044095827b04ea03fc3cf829b049101a603481228283081c476891880d3128c034830706de05d40628095009e048422d846103b62c1c1cb814102860ce20edc12100d20dbc04a8307018a128c027845b08c20a2c3368275017e35f42c680431cea03f407f801103b602d45f8835c83b70b640a6879f06620e0a04ac4a306de19b42c680430cd20c1c02784f5024602fc0ba844705f501a6251836f00d2115435e8175024501a629c8325009e39d4251836f1afa048c05f80c9018a05d421d83a1089a18b43118069038613f40908cab0736025432f80d911fe18f40ed8c8704e20a7c256881b109a0bf4439406986720fac1e68069046a084c74e806709a5084e3b982c3061209c2034c36f049a08ac0348303042509c61f583cd049a019c13883510f3d0fae1b782430c56168c490416d82da0fac410454594f62e3c0cb8b2a8a832dcc52e851d832e2c5a232c42f08c9135641084d50da617020caca75032a2902212c6ad084a0e82150ccfb1bbe0a821d4c3a91041145e2fb8a57079914162ea856b1ded09b647e826d153209ac557426d84d209b45d8450198b2310c1df8a7c89a313445c9419b8336202a1f4c89f1aa10f361f483cd104113ce18086ac84ef09dc1d144f19c96013a277c3e70f3220821c3c387104113b62448e5289d7125c41044b1885612c2272c4471111046e19684890235138e5128b7689ab28c459083cb164d134e0c487ca85db37a4176439b99f6134c11e823b0735134e11e823b079902be1be80ae89a329fc08a8c0883b702fc74e812f03b5129e253881a84632264118429986aa0a62265c37f112a079c0b8895a896f022c71544b5990e12b664485e7181112ae23f85b9031a069c5a9448b8916202a1b2c08b06c912a62858e1a894f186c30f887a8947138402744939d823a820cdc19b137912362a88eda890f152470a422184422062085c39d1172042a1decc5b18fe0ef46224483848e08fc5e54481983a307c1df8a5e817b19a467980bd144111fe60e8c23078e309223bc3310e7911c65a48a5f0326308a1e6ccc71b2a0f341e18c5288df20a4409815d0d7d11a605a8469034e06345af44699862063c5a5446188c22a6c4b3445b896a33e210dcdc5060d05ae0b58812833f086c68b41898c6e121c0c48185033e2cf20c4ca4f031228e221ec507076d109629c8966883f27a43b142ad81fa0ab220cc35b195d0ab60ea82ac882f3a441cf8cb5118d0f7e25b8766875b3b443884137903604dc4194345865a0d12139c4e104e50e26135880a86bf0d7c027437989fa367427c43679bde0d9601c812286c313a4319435f9c96178c07e8e690b8e0d7631e8c88868b1224238433f82ba3aa438e8eb486670cc43424329915e12fc319432796aa30940c38b2685ff20342c9883085f3203c41a882e8597220447c8885030a242a154c14b06a20d6c1a480430b1a0a04355429794f6062c5ac427994c609e45298199146909e60ce81a3161909de29785350c0108c61b583611aca230c0628209868a25420fbc0c90b62104a0d7c3df1aad05ce21e813a82c719446f889d11c5104fe328836d112a0dfc27481cf09c20af4288850d0b06162431c8df113a238a4198831c81df33ac3bb8e4e800300040fb40df80021e42059c3e904360f9a00bc0b3002e19f45ca401781be2d9c05982cb002e0aa4141824306fa088c1a2813e802f037c5b380b305960d1412c8cc3111a088c1be80ef040e))) (q (q (ReplayFast.packedGroup 6 0xaac464808f010a005450f80b9050237a413d88890ee6261a140c37306de16dc20b828111122a9a1b9c5c301ed097e0df81b503e3280c4c340f785e221bc5c840af836a047448e80f7015e021408e811302020ec46b883a9155902be4c380af0e660dca07bc11d036a06fc042808f0936247408080f71ae2097c0f880f3815e0dcc079874683e304041cf8e7503e2170c437838e873f18f410e898702262af21c7cabb17210476080811d009e39a41dd838f093e0fc431e8763130e044c4a38abc871f0eec04c86b5077a044c08683bb0132013c2748ea51cd20e7c2dd81af0c7a0efc1c782e315c2096c57b439f877a044c08683bb0132013c2748ea51cd20e7c31e83bf078209cc12d8c4c8783324c1e88c4a877f2ac41718ae4873f0eec04c808f009e13a4752857d073d0ef60278e69130d0eee0278e69077318f426843ab823a0abe41482af102504760278e69023a261a1cbc397170609c45c34397852e0a9c5bf411d809e044c08a8e69023a18f455e802d14fd0e3e560825b15550e3652e827517ed0e0e00483a286d31ad41afc28702410d761ae8b6103162a121aecb93034a063c5224359937e2a0c2c7435198aa096c61f434f86d2202a0fac29f03e90c261d48c5083eb0ea40fa430387a6344217ec16b0f250bee24a882a85d30f4462142d9903621344818872859f05ac41442c1853e0ea46304077877201da15fc3b9071d0ade1dc838c855b0f2441042a787962082150c3c7104101be0378820853f1214410429b88f2208214bc3c5104109d61e1882084e70f044104271877e208212dc3bb104109661d5882082fb11ec0be42359a1a0a8209fc13f009d08ae19b82a6844308843e5419587b60652078c0f10981054e0c08152843b045c38b404d809a121a05cc0110171086e6d5804e835f14bc0d7421384e6013a0a2c4a31be101060a28040840706d444941eb830606645a441db8d6a18fc0b6406980d211c20eac48f104106de60a846b168d06a61358523051a0ad437286e30d5e177428141958f96126c697407180e220820bec771088a186426c833b0e2a3a1a0bac27b0b790556145817c82a7073c0a7cd7b0f1905060458081002904662f488148217016449c873102ed03d658382a481d3071c0be87ca815b070c269409581c20fe4055811880a30144049804f012a053c3e580e900a239d4251836f0116025c21280ad1afa13f422d845f0b161e3c314865f01ea03f408582471515042e07e86b5104212ac234824519b608fc4c3807d050103d60278051015a116c251809506de053c0458097084a117c2c5862d112218a427e86b5104206a41cb87b306721f8c23f40ad86de013c0a780510116025c21280950d6a020444c810b01ea13c40ba81a9072e05e44a587e3185e10bc251804f0ca213d476980ac81eb02540a9810b06de013c0a780510116025c21280811cea128c07e80f5032a13a427d865f0282119474e89e9023d03d602780950f9603a4028836f12ce0a041228d9102aa066407a4195809e39d40a78051012e1ad441087cb104611bc156415380a20204045814f0946013c1b7865104b2096c6b7842f083213d42748cf301fe2eb408f410b86de013c0a780510116025c21286b5104239d4123810b04b203f40a9410b80a208ec04b80810482013c73a8247012a1ad444c814f09460dbc328828104fe168c07082e31d3a10bc26784f50e3e350c19c83591b36158204ac195009e128c0a780511cea0dbc04b882102161ad40d4809502a702d4564409586de013c73a8051029e03a43e584a302a6065404b810b0d6a06a46be82650b6a336c123823f036e0c7c57e80970d6a025441041b782f211a44c341a990422d9c0d48245047e23b417182a4835318f41de4195809e39d4028814f02a613f466a87330fd2020404b82cf10421ecc1de41759d3a2c1c08f416b8aca20820aacb8b15422dca0a9c051012e12920a7c051009e1f9410d81ea8283013c27a858d00861944225845305f60384096c0ab023d03d624c8dc508b2208435a80f481d3013c73a8828812b125c2b28bff18da08fc1228094815b3044251836f0ca2004c21780ac817b064c3d48b4c80d306540d48abe80a301a4028816d017a156409040bd894601a4028816d0b6a013c73a83e519b60f944108c750e86311204ac06b15d231445eb8a9d18750146090806903d6013c73a84a302020dbc1328651012a0a2407480ed113204b405e805115fe00540a08397093e048c31e8821050e135427785b50aee14fc287850d0aa602e431a83f90cda1404267827b0262302451d82b30dca1b8c68985dd040608745cf414180a2025407680e909e200541cb8141067205e40ed4147890220820a0c09501da03a400a80bd025a22641b7825900d207ac25186511aca0a6c0a083f9094a133c218862b1199050604a825906de168c7404051817a04b404a80ed113203a412c84f100d207ac02784a306de19440288151056e234c00a8cad1bd6133c1fc858112ce05041404051817a04b404a80ed01d201a40f5804f1cea128c328849f0fae048c14380c509de051c2da80510aed02f6096809501da2264027836f04b213c425184bd09ea33cc33481231d3a09ec1cb80bd0f3e0a6c0a7813302a606f412441538e7609220a7c179036e092205ec36f069a0afc05e412d812a) (ReplayFast.packedGroup 6 0x1454296852b0a5e011c298806b04d607f436686e70d921774283857304920c842b880250f26179c66a82ad1882315c5ee8c290512104412d813909ce31c40da8b58804b1454296852b0a5e011c298806b04d607f436686e70d521b242ee85070ae6092419085710126022c66a82ad0822045c14287cb004a085c2414025857206340cc85e719362d645958c41004a0ff405b809d19590ab615a85e718ae1e745ee41fd82ce07f46fe8c1c845f0a246c98c82842f0a3c61441d58a5e15cc0ea823f1b960b52083c10717e5075602385710ae607520b3c02b0c76059c6df8c0704d632120eac53100d614bc2968515188e2f8c6fc802b04021b242ee85070e6e322c0268af305ea324462e885d118104ee67488f681bf085c40540d1836a26fc6d740bd8e6e19f44b38343199101ce135841a80df007437481fe808f111411e82470a6214bc29585710ae601ac1c78047043207fc36485dd089a15cc2b8852f048e08f4222853100d602f403780470a5a0e7c1c7852b043207fc36485dd00e609c459184410862013a039ca67179e30cc428879d08963102023c0bd00de14c40358445048e14bc29685730dde011c5338c4316422d34093822f030a04ec00380de808f02f437783a700de14c4035852b0a5a15cc28381d5008e3214169843b1651011e11e80bd0dde07540238531048e14bc1c7806b088a15cc28a81ff0da236ec68a82ad00e60604068839101bf10d425240d1872a034406f40478092011c5a142ad800e01c43e541d5817a01bc29882470a5e0e3c03584450a5614b453c8a7d146229040ff82d10882049c09ec6cf0d6604f205ec531048e14bc1c7806b088a08f4295852d0ae6142c28a80bd084a075453c8a7503fe10e43688d150722034402741d5817a06f41568bd718de07fc36485dd10a231c47188ae912520bdc6698c74817b06f461d8c3f14ce2f3c0ff826b0d921b442ee8dbb10a231047188adf1c7a075462285e5017906f60de8c3b14ce09d461941bd837a0ab41388c50837b29b412d8a7480df06f41fc806e886314c40358445048e14bc1c785730a5608640ff86d11a2a1454068839080df14c40358445048e14bc1c785730a5608640ff86c90bba01bc3e54219886230fa037c445047a091c29785710ae611342b98571048e14bc222823d00de118442883c31b260a2410c82f708be02ba230cbcf04e22f4a22fc50b10a2334c1e1c3c3188111365338a6d14b60ecc3ce844b8512364a1f5c3eb17291116123852f0ae62fcc0838e63181110ee22081851151109653e82ad18e503461ca823d048e14c42b8857300d60344132863b0d921774212863f0e6e0eca212ca5d04e218fc5fb43b3876629b452d8cbd14f50ece13883c310a22f4a068c3fb0a5614b4283843b07fa03444b380d306860d1c66a8aa305460aaa068c3fd07f6150c06880d30849041e52e827117ed034617a83b301a2041a21dc63f086110262a285e70a810e56123852b0ae6141c1ca8409048e286421844098a0e142c31c805107f614bc1fe80af157a37d43694395881214bc29585710ae619f41ca859110550e56123863f072910c662a827114f110965138271155910665268271170910262b8882887f315cc28383ae87d72d740c58a80879717fc0f184ee8793025c4f343c7893e15641f243c5983a297c1538c24878709c462b43c19a6e33ec18d43bf84e22d3a1dec4a919b50eee75b83371d4e1f5a1cfcc5914fa09c462143978cbe390a1caca8718d209c4627438f80d62f940158a6685e30cc41784345868a13a4752837f13ba39a40f384a502e212ba1b9c8b5113e03521b7c29714990d16274837f0e52079c0b8839485ff2a240c5819716c62cdc4ef891a85f30be4405859505fd0c5e1e783b2814b029452642d398aa32fc5ab40e586fa039415142818aa2286213dce190356048a0aac11702a9097e0b5829f0c9d09666128c1d07a2307a127c491142d08ae5c28b8107a22e2a0f9c3d1190106c61d48c5282df2bf4090411d8f061fca048c2bd0222088c25d803b0122375c12741158a222c44462410d868a2062081cae915c611ac56340cf95d22bac1398ae2800f001c030c49f009d001e0038061021a0454514828701730ea453640af988a316c1388a7e80c301844c340a597160a9c5c04061809e126c003833500c209441298dcb1bd20e5c0574061809e001c05c8061023a02940808a94814b15c419a849b01e6088c4ff816f049237a40528215002a39d444680ab002e028c67a40a5820200dc05240618ad60cd4080811d00c2033c0798111044606c4709824912261c1c37b40cf820234fc4ba86da80c315c42b588f10202226c030822b045207ca05cc007055e261c19a82231df6288c2a7854d1d9902be5248a5107a2292a052cd1d0205001e02780af010a0ec4003810d07522b8a003c1b5015e2cec46481010936023c04281bf03760ec405c80a50356033c04e8b8504b22de45848b81024e0f440038b8b03e3091403540f787522e12052c8c9014a21c40f885b1130e1dcc4448d590a0e14242f0893a814b040406680a5130e1bdc6e740b98202021415480af1192126c0df81b50376001412f82ab0172004c05280a7062e03dc1b7898708ee2df42708e8b09ea133c1698b9281ef09ec1b980f703f6327213dc245040a170c31340b98202)) (q (ReplayFast.packedGroup 6 0x45c0808823105602ac200c3f903060ffe2808b268157015c021800508a600bc22c83ed015600544a5840107f2136c0c6815d13f219743b6876f0e0607ac1ff846d183e314c62b8bf7048208ec29d806b051e1762236c3d108da2794352440189b62a340ae89f90cba1db43818400885316340218005023e02c4273885b064203842678429104620ac26d83ef0752271c6e944e78302129400280810a490e061b4822a850f075c07a85f50bf20e0411582871b961cfc15286b50db61e9a143c0f50bf2075c1c0828704550e0607a85f903ae0e5c2418181029e12440f383810a06139c27741d78d62248c27f8d3f0f19000661e806b045613bc0808aeb0a6e075c11d8c250c76063436686c700010ba65fb83d117e507ae63e82e918b103d628c83970906118c00280f50a92155c0f5852b19b6254c0ea8a8f0cc615840574565871e33940354561833e1ab435888ed134507ae0f584ef0f96120445c45578a920b8c491851901ea155c11581b183620bf62b083d117ee0bf4556456195522fcc17ec11305f9157e62d8c7f07a231122abc05712a607541228a8f05c6198c47688be8a9b13bc2958cdb015d152628c8549059f0b3c0d84549849e07542a989b90a871044409453b97a60f445e74537987a314c6008bd9153a2baa0f5c4ef1a7622e435682cb025b111c00584fa81eb0e5c08c84e10a3213fc277858d0086120c00280f50376239a08cc0e1025a3b6207ac4e10a320e5c27f822b09de111423185370b7e197c68480930f96129423281eb0752022c11d8bf718a6315c07a81188a6f014433e4531812613ba292c58d008603846fd8e9c8a33398c4ce86b50c7e0a9a281c2870921129e253813716590e5e1cb85190a4a14ac66d81d5151e116c251865f1c86140a292c39703b6096a28cc3970bf206bc12d44d386d2096a1cbc92309a622e423c849708b60e5a269c5f909a514564df8d508a07208c14f8825070e312a269c1af0799113622684d283d70c9c0f5850196460f4459044ff86ca1ab227bc36b124a247c00a44e18bf211140ea445f87520a7c62843458bf2336a150c5f908d5096e12d8344838f13dc5ff41af933a076a01ecdbd035e00f40e3427388be2e2206fc5c71051034e0698c370a4a3192069c51b0a3230e2066c28301bd029e06680d3014e138212dc273187a096c6294273868a09cc1508c3287cb0f940de41d388c2074c66544fd99f6094227dced9099d13e66118c1d04b6307a27bcbf704b62fca27ac46f14850d1661d8c5107a231b2027c345009d13a6568804e817b02f402743c7878e013a15ac2b5009d0c0e181804e832b0654027410b8216013a270c94f009d137e56c804e89bb3a2c027419f833e013a194c329009d107e20f804e89a31da4027445b88b6013a1efc3df009d0d861b0804e86f30de402744c58d26013a078c0f1009d02ce059804e898726c402744c1940e013a25dc967009d12be752804e8957175c02741b98372013a24fc4c1009d12762be804e8937250c02744998e52013a24bcda9009d1256734804e89231d8c027448f89fe013a246cd7d009d121e319804e890b33d4027448389ea013a240c49b009d11fe24c804e88f3137402744718cf2013a237c4e9009d11ae27e804e88d313ec027446389ee013a230c4df009d117e5c2825b1701113604981c288972e245c28273171511162cd8051151d02562c0809488771adc21cc1e3024110c64e68d61027110962e38c8887ef0fdc748441d824604841e6816d00c6103452b8a8a854f311453f82a718fd106e14b8a7e882f0d9427743f9969a2d3c1e88b548787017452b43ad805632620adc15b04990eae4b785fc874f34e42c2811e872b18042ff81210246078c1e583cd05ba1274358435d9c6a24b21a8c3651b790bd6526818d14bd0b4e0198416835b068c0cc818d14e62c940d68b50859b1ed41c387b684df09bc15cc28310150a6e215829b07590ad624f87ca855b078c2468dde849f00943d9422f86ba2e4a10cc619049d06de0db8bfa842f13bc45183cc82eb14dc0ba420b822e104c2c241fd86a231ba0eac0250aed059e0248e2710a104e600e8076813b30fc63c83d118a901365488bfe808f0a344044025808e14c4297852b0a5a15c42b9806b03aa009411f8dcb020e0e7c10c8147059a1cdc02285e71036051433e4045878629ea012c53100d6011c297852b0a5a15c42b98507004a309c61f8c8517b600ac6df86c90bba011417a8aed19aa0132022c0470a560094613852d190a14c4035852f187e00ac6df86c90bba2f6c2b88c5500aa1e7404e8dc7045d00962b88cd5004a14c403580470a5e14b42b985070a2a04e419082f51b860e3c0228167009a2b7457788df158d059e7318be0809b01347318c88808b1b5c68982010dba36ec0228e63185901161668a7d15e201145c841398a6201ac023852f0a5614b404e86d71a26059c5f940b788c2296a04ecbc717ee1b7c17b88c118110096298806b008e14bc295852d0ae215cc283851504920c84012810119aa0274144841101f60eac273409d84d607f436485dd013a2f2c3ce8c1e813b040413581fd0d9a1d3436485dd013a1e746198c5918ae0b3402685e70d3e3844571881b155a0fec33589aa813b04045e78bdf17a62f7412d82cd083a179c5eb8ad31036001c1058dd8804b) (ReplayFast.packedGroup 6 0x7fe237846880fb11fc03e835e833b0d941d14153824213bc1ca8e31001617ea001c6a9000504e604b8048826f0074035404988fe01840a8806108fe0ba409c804902a6048406c813714ba223c0358a31033a179c291802704d60f6c0ff8a670da20eb468a843f056e0fbc258413780c21f2c23f813682a71f2c0a8815314ba067409bc137146106762f58a7682a7090c059ca5f04fe2932024c0610f9611fc02481510166090c18240b380c211fc02484b702a2048409c8153016613ba0a9c0610f9611fc03181e315160674028843d0429012603087cb00920b442a0404985a2018409c87cb05d211fc0248153105106762e184a6809304dc0cb8121020217ac0ce806b08122e2c00e823d03c601240258b6c82a70484080806b081200740f1804b164504e603081230242028c18483cf07b617ec05983c9120a382c19c8229053a054c07f401d803a07fc3658138861315d42fd843b09dd0c160ce8b1903462c220cec197033a2de2059c0b30d7a1d8217eca87166a065c5cd42e985a2018423f822116510b46030847f02a1094e1d4825318a90b1e0848350856700e43e68dbd09ca102a143c48306a2048c1b2844708161f3213ac5df02c1094e7318c86840f0ec410383ae843f120424d83b1040f141c1c141ab87ba06aa03ec05d006601f209ec55f09d631d409e8181094907f62f581a8827b2e4c22b8b2f086a075c0c08183033237140198c2d191a2d6c1208daf00d60a54168802702c2049409e41d798fe106c62d41cd890604220e3c2e91801067e252804c82eb141c0ea815482bb0a5c518415598ba2a0414b8c80809b0a7c02686b5061104ce5018d6d14060dc418f40b980a227443b0404d809a0482039c2c702f218f409987570c2101a60e8842f08150136235812306d20f3402685e30bee01a453a8c5102ba05d424686b1014604040258bff18de31c40398dc117ad01ce0808239121a01ac5f28289101101a6091815d06ca0da41e687cd01921ac41c6806900d601cc13a838914f101ce1c48c5480d30da41c6846b079a01342fb85e3020208e405c827518ae2f4c0248dc0809b05740918369079a1ac439b81d50aa601a4121804d02aa0e34035807304ea015452d404d82ba048c1b483cd03aa154c39b86b1020231c45ff8a7518de2f5c035804d04d635720aac101071a01ac039827514f6296c4eb8a7880e7040462a8a6d18ae01cc5e94069824607343e5815500d105d623c84611c3105760ba84d303ae11ac0cf84d302ea057408b84d1001626dc41781c703fa1cdc02641c78502134a0aec19f02ba2ba20cfc4d3038e1f2c0cf8551037a09cc0d3824709f1071e0e384d283af04c40de415d82ba134c0cf854f18e9067e0cf84d282bb0364090809302b9067e0ea817589a611ac2fc81c70f9613ac0ba819e838f024c0cfc281037905d623585e30bee0f640ba8245019905d61228117038e07f4080823f15aa01ac404802b1875057627587ca82a711bc1268253099a08ca098c55103a904b60af815d0ff50426235847f01eb0da4055c3a918b901f64558316801700142c6839708c6120c055812d00161ab403e844509c2010c65f84ef023202960da84cf02620a5203ec0ab147e002c05583971b5e04b435684ef049e254c0ea8553008a09942868a8f016e197c1cf8107051e01f436b86d91a261b9c2b281751a7e0aca03ec0b7008a0ecc4288a66801702ac51f8397015603d409680a50012002c0848923045614ac66d895303aa154c1238a8f16f213dc33187e300fa24da084cb85014a293420c829717022e2c0cf88b908aa254c0ea855300d62e44132853f16de149c44f82f7043d029624081b5117202945c086ef083103d609680ab072e042424081b51172153424088b9036a1bbc07a4109825a02ac0eb8109088a138465f84168213075c09680ab0212390451f854c8213075c3e58009025a02ac1cb82070212054c1e2819909a9054e002839708c6120c3e58153001622e422384fa82131f2c0a9814f050e0024006819f09de32fc4c4859b060a0dfc0844287913e0c341264207825a075c3e580ab072e093c4a981d50aa61bbc2a28207151e053c33182870d6202dc083828f1456204a143cd3f11da114213fc1991461075e005812d072e120c016803103ae13844a981d5029e2a3c104866306ee28bc13f41d7815628fc0eb4205964e066461241d7805a00c4491812d0156227c04582fd1b4a31fa096c20503ae163402185f901560e5c2418463000a04b4277828701160a540988119099d0a5608589e905290d363c7838b005e05c61bf817113d90a1e05585f9040a0e5c09684ef03ae0fa46d780311b4a157a096c39703ae12942c680430906118c002812d0d59081651f80aa83af17e40558397090206d445c84ef01eb179415340ab872e03d42fc847103ae02ac3e58481050e0d340df81bb085208140f5832189020bea102c481037e06ec2148dcb06420594125885b040a32343d7846d800e3022214c5331b6a170c39c8dc8869b03d405587cb03ae0d321c0c4c707610d362fc84ef1b963be431e82a6850f0da405587cb01ea075c2fc853081570a1c0eb80f50bf202ac1b484ee81570a1c1b48005072e120c2c680f50086060425284630bc617e423885f503ae0a1c1c084290156079c0738119069a114c74481408157)))) (q (q (ReplayFast.packedGroup 6 0x8aa049c14f1725021619f87fc80df07440a589cf0551019615683cc808b01940224061807e001c24b803f009a0d0403086b901260d74003805101aa10744144061807e024c026835d08b604841a0800700c211e412e849700a22402030c03f009a0d040498121010a00fc030809303be090c09081010302156404c863d047a321c51d81b700d601bc53f4099807e2fc2042c2dd078d018601f81df048600940268337066a024c090805f06820a2c192800706f218f423783c702fe0b7409282d9096a335c31a803f030201ac5978c7502e6323201fc061000e02641de8737007e037c50d403f81860184003809903aa143c0988025077a1cdc00280850902060405781951892238c01f8793096a32442418300818702640308007026200941de808509020674057409980c20262042c1b50109026600382cf0d6e0702047c0990d6a023c00383bd059d023e25080858126030c03f8007090201842418463000a1ad407181d5011e02142878f0701e6343c6ad894481e7018435a807f01c608fc12782a50a85030e049849100ae11bc0f383430dfa01fc00380f30982030c10e80f9090219f41698719090903e623786fd000e030c15580f30982125435a863d036d030e00380f308de124402b81e70dfa01fc07c80c3042216dc33e40f388de1bf424881e7092a01fc079800700160b8c31e821105563022079c46f000e01841bc40e3800e0b3a03fc07f08d5033e35a844a819b0d944f4403f807e2e4a063c46f1bb2026c0f280110215029e04b80e880cb062c0c18a36808b29140cb8b04807b0b7423f86b08073129409c803d00720e94247840501ae008c0bc833104a2088c0b7402388de013c1ab812103c221641a5801900460bca01ec507041a220c126833100ca05e42788232800f01143fe80a7000e00f4030882308d611c4754882b0eea1de43bd84db0d2e1b0441181cb01b60fbc21082eb1a65029e02287fd000e0184235847107be1184754882b0eea1c4c65480a70b620ca4207882505f60e1421584d908f6110a053c00700c2116c230803d0202202c1a78985104a0e4c0d0865908b901160038495007a02641dc403f808a2af201ec78d000e0184049835d125a15d401e83bb03c617ec67d815a807b001c03080991349001e01e8007014e11ac01f80c7037a0f342fc84ab1a2e0332063c335036618f4250403f8c7e1ad46e58007014e05b40d784ab076228fc29a85b10012070c7488149042a093201ec03d0c7e1ad427e403d800e0b040638007007a0f34019803f09520e8c042863d02d2005405384150b62167420180cf049615747098c2a819f001c1e6803307461184246804d014e006411b8d4b029208a4289855501e60b9c18980fb1192033c20880e30f2903ce0a4845b0de100fe0638007007a0f3401983a10a7230aa01ec0c701e600fc01e40f3814e033400382a0819b095415c40c7800e076c12d81bd048a001c053825b053e03342fc8c76807b001c1ef846b014e00f43e685f91a45029e00380a708bd02ee11489d2814f029c0268a830761029e05386f50c7e2ee2053c04d070101160878a7e800f001c022830d043d01160038061090201140e0827709dd0116030863f030206542408823104a0ea41c38c32808318f42aa863906fa32ca003c00700fe01140df81bb036a01040308481018e059431e84a9092a356467b80bb0bf2153c07980fb0826023c042820310e2029a063c0610d6e0ea462d40078082031c24081ab00c212046228c09000e0b32063c481008a01840b284a919ee0ea41908c5881770ffc12c81eb104a191c2208c3c80ff018435b80aa808b018424084a308e211a435b81d9008a084c3098823104a0fbc1d484d7070e271c14d404588e2128c030848108d2076433386b7037e06d4020807f0176031c30085ff008a19940ab40c79bae08fc2b384dc817711c4251831f044a33cc33485a71dde18d4162831d06fa08fc2bf407f8c7a11b43c6404181260102022c2591a9207aa020c0610902054c174806106d2048c0a980c700c21204020835103ae0e8a020c04100c212040a98cd10242048c051839f020e13bc057854f0c7a18e417b849500fe144430185e1121a0b5405d8045016e07bc12940418082054e030848104f6054c140831704fe0e7a18bc31700c2120413d815305020b54238886e862f0184240827b02a60a0416a861300c2120413d81530242048c05185f9120e359c06a427f80c2120413d81530242048c1b4827f08e20b5213fc52d0146018424085c30c5e36d419b851105aa1f9c23184830bf2181c1a4835b13ea36ca10fc04100c212040e083a905f631620e0c061043e09fa020c481061a170c19b8061061a12045d38e13075e170c0578de90eae26cc65a81c1008220dc0ac8363104a232c415430d80c21204174c46108e207642344229885a181426f415d82ba060c1148a40854f2e141b78b8a835b06b46104129854e04a414a42d18d6e09640c6822a856f11bc4bc42a787fe0664115422984522d3a0b8c37f02e2079a14ecb4d077e2902138cb21146209c4591415d82ba2c9a13bc39d03af12a40eb40b3860a02ca0aec15d164505d601c83a30a161ec470c829d0242001402f8f070816120c01c827702e90a7665f850703390a5e15e8dcb1792258213fc63f1cc60a9a114c29716a9) (q (ReplayFast.packedGroup 6 0x178c0078101170a30cc5fb8c5518ae010c015806b03e2090c11c812114da051c05b801f00621e12015c00f18662fdc030810100562024148828f0f962b8c5e981170065010e01785f9075231540918aad048a09bc0f84033847a051c018c18d03320a741458270805f003c01682d4801f013400780610f9600bc1b2827b074212a403e813c801f00cc0268061001e010c002836509920fdc3e78a0501820502007c04d00c2129402180050e420da401780310bf601843e5804d001e013c31e813c8063010c00281d3006601340a08069023e0364230808100de133c1fa83ed08ae0e643908369005e11d42e2804709e2003c1d480730ee605640184047823e0364095804f0b8a0ea443284270ce500ce03087cb0246010c0028369005e0a9c1b2804d00c200cc32a840b02ea37ac0ae40338242018443e803300dd010e0268061039a067a017c0610f9600bc1a880430bf20422021c02f0a5e010c0238123019229ba023c781048a1e82021c52f005e01341a8856b11e2111c0e683650f9a074c02382c70502202c1d48043048a087413640478242047c0348140808701341b287cd0a5e00bc1a8856b11e2073403a8123050e01a44e7803380be0b2a018c71b08e500be1a8802f06ca1f32017c04d03aa07342238005005e11542a9806103a600c402884e90976051405c80bd06920acc1438cbb048e013c3f1819a806319f407a402f8e421112016c09701e9009e12183cc8043008404787cb01ea0084235802716ba2e540c1818d185e091c001805d065e2cc2013c0f5004201fc013802100661bcc04d8dd900b600b41238031005e1d7c01086f30fe900c6010803301361bcc6f387f4805f00bc5d98b2517aa2b9c6358c6700622ff2017c02f15e62cc45f18c8f00d6302c018c2750e8900be64b8afb17d22f145998c1902c2152c6d6402d805a00840138b5d00d611ac6e284a5086a1fbc59888a9191d00b601086f3089e1fd2013c0210482009c01082450de61fd46e28a9f185d009e03f80218042158c0aa8e6319210086640863f0155003e01f84a5001e07340028003088e0d94010804309e620a40b58c78804320a41d48c530bd62fda007c03f029e24bc5ca8483007e12940018005054e0344019809b001e009c59d845708aa111c5d08b931bb2026c02d8733170a2dbc5848acd15262e3c0938021013e0a4c3474027807e129423c844707422e54497850909063912005c3a90359000e000825b045600fc2778003005a00c2001c25b007e00bc000800309de23240058009018e009a018c0c7029d009e000825b045600fc0a7400b8002096c01f84ef03d2026c006810b01321df2001c22b04b600fc2778057129a06c2000c0e1000a096c241803f094a11e42778101038e022c001800b013a00c412c823b0482011c1a6829507fe11940e8844900d609ac0008027186630f45e785eb00aa1ee44048c41051a161456f404784b600fc3e580e101320fe4277803104b2090411d8003001602740e38101000a120c252806b04d600044d78c33187a2f3c22980530c820e9c620403184b600fc3e584ef011603cc115400184b603841158101038e000c005809d09de00fc2528483000a00bc0188117008e0f443e581f904d614dc000823b07f20d34102404795c6314c2f580470f7e01aa023c4ef046e1f1429d4031813a071c12d84ef00622ab41fe882f0bd6314a018c08100f6047c290803f0f96022c23c843507a20714417813b14e201ac2c2824108a60294193400384b613bc04081c701c20014241803f094a10d41fd806f01c6090403580030a5204ec0158391013a1c0402386911c7e034a001c4ef04b6038c120806b0476020403783fb038e04040708005090600fc2528c3d0a76000c36b8d131c1e2aa408b804715be07f404e4003800630f427780e3047614ec02a802f038e1e746e3828901fa3102001c4ef01c6090403584ef04b600fc25280e109060014040806f0062011c55683fb038e040413480f900061b32018c25b007e08ac25284350062027207cce3f1c1e30da071c25b007e1f2c277808b04b20b44071404788f2273c2038dfa806330cc629851b07f6071c277858d0bd604ec209806b022e08dc57187c517a500be2778047006200ba023c0e10752096c01f84ef001602740238a6b10462ab41fe8c32808f0384005809d04b600fc3e583a90bc608ac2778101038e03e4082825915c608ec120806b18662f4c015804681c331740f98c4681a7041c55640318752043c571800709de020403783fb04b612940e681c7020211e421a85e3000a047c4e7842f099e0fd4070809d0bf6044c22c8143069a034c01881330476090403581a902762f32089c00704b61294277810f023e11e4040806f039a00144e7842f099e03842fd83a908ca252462d410f800e1f2c082c4ef000e043c12d84a5000a0ea462e808b020a045c0fb8aad038e08ac07c8259048222dc405410589de041412d848308f2001c3e5800b0bf6082c22980a50131043e277802f800e00bc01680c7021d00c600387e306720962017c10f07522ab4003822b018e00bc01881290efa044c5fb412984b602641f88da50279043e003814f0455041e55a83d1155103e6003808b01e70634071c12907f101ce003863d00e6141428940c3919605f40c388a0815f11bc0b840998802) (ReplayFast.packedGroup 6 0xc44049400f80021f4c23780fb01fa171c06e811d15b5003606c849e80030004016801a800300ac09081230146003400080ff00c6006a000c02b02460484006800100c203b4019837d001e004c14589bf02ee0b0c1e0801f004a15b41118b67141609241a38ba51d9626ec1774013801e00cc01581210532282a007c0330056048407681230002004c018822316ce282c130800f067a056c482852b0b7a10346f7400f801e00cc030822306fa282c1aa8323068e004c015812101da000444e87cb031237bc2a384bb092d00c619880328027003c019802b024203b4091801d003e00c40008575047a004a018c03300020cc409c401f8056007c01a401d86fa0edc67e823506aa1be2007c001001e0ad423f8030801f00ac00780350056007201ac5fb151620a2019c00d00c205e43e5863d025a2d6a018c00d010a209200fc123003e13ba016c3c30871008e1f18b92803b04842ac801a8027000423f837d0a5601845a082a306aa098419185bd0a9e18e44e789f307ad003e22d846b0242048c051800d00f2017c145800100c237bc0bc840d05ba0df407484df0736197c33e851719ba17e4032400d801a130c0008687015e18f40dc84f1001e03f42fb85f50876025c5c9800d0d0e130c021800108c211bc0e7812102460f9c4f484050026131402283531c41004e2618001027211841b0806101ae008a007c00f001a130c0008687015e18f402184f1039e02d45c9802b0242048c2ba85fb081a2eb41f3843707aa24140ad82e105ae0784022400f801a130c0008687015e18f4021836100c22e4c04b82fe801b00342518001001e118c0168121024600740578365018a004c2df85750795004e006800f08c600b4091801d015e00dc09080130516000409c82f1001e000409c801d001a12e40e7836109e2128c231802d02460484073801303c20a2c0578037018a00c444a836500c21f2c5d382df1bbe09e427789c90c5e14441d582f880630d1c1318d69022a265a00ec00d001e118c01681210246004c14581e101d6039c00084b900c21f2c27881cf06e605ec097801d027208c401880fd0c7a0bf42568828806317f42c383aa803b2eb413e401380c2003c0068463005a0fac3e5400f80c200041b0846f0062003c1bc802b003a048c2268cfb02a200d40098e9a801f003c018c00113ba02bc0468366802700040308339012e15d459c88cd02421ae471b400f88de0de4000836100c2227c06b80a700c222d444f800106720e6c04b85751672233406a400d891a000400781390062000400680af001e18f4030836102a20ce43f18221163d003e0ff800f00260034015812301aa014433e8033001e0034009802b024603540ff800106c200f416e85db0bf213bc67d8904807b11bc4af8b65198100ce007800d002600ac09180d5012a2b2c4fa400f801e0004018848d0066124420f80cd011a0c22019c0610066227c49c89e9024100ce007800100621234057808d06ca0c22007c0310066003c3f3850d1bbe006a019c00103fe0d8423781cf0cfa19440a284cf0c4a10ca018c0310002003c07380eb01060772018c11903fe00041b0846f039e00c423885f910b6003c0738ddf13d2020c20b40318b7e194404484ce805f03f466b837d0b5100761f2800106c2130c1b2886c803700ac00d803100660074017403996b2063c5c74031803a00c401583cc8063000404b8033003a006c53a80311482063c5264031803a0f942978061006205e444f848f091900c600d831114fd00be53a8a5f034e2932013c48918e90076021801b003a00ac520802f004e297c000847f00c229340c18a3106620542017c32505ea010a013c63d14fd0076000801d012e010c0e480b2803b006c017801d00020f8409180010aea090c1f0823d14b601843e5800107c20f6c1c7806b00aa299c52e8121051628c401386d70f3a371c14480fd14f5009e2948cf11a2608b415f401d800211fc030809709de009c091401b805e0004030806d006200cc026847f0246006c00e84ef004f00f401c401d847a090c036812302420a2c023805f01620364025800100c204045f28077004e1a6c34c82f70bba05ec3ce81250d1a0fcc12b80a10e1e108c2e281670a3a0a1200dc04d0062006c017804b000201241ed824300d62f9411e801c8093006c019804d1676065c5808b4500da048c018802f00960004080821700922d5c1708136809b00cc00d804d16a6069459d404d806201b41e6802f00020134027847908c2291c091404f80c212340bc404d87360bdc188804d04862f92026cbe1004f012c0008101004d011e589819716dd0076000810100ee1a6c6898b45169a2d0c00e84310c76059c5ab83fb04ca119c5ac403180c21f2c00d8047034600c459d404780362d24018c06d0242048c14583048037006c019818b03222de2013ce270dbd006e036803117ca006c013800108fe010c0c580611c5e2c22021c2b5000100c6018803380c21f2a018c18b03262e240c2818b005e2c24000847f0096040403b869b1a2601840a8800105920b94170806b13c20804294852718fa0f6c621402f805629b40308121170a048c3e5818b032e2d3c1458b228057025c000401f807a0f32007cd9900030da400f80010e6e003c1de8424801f007c4144001801e000200fc00f00020ea401785f90bee))) (q (q (ReplayFast.packedGroup 5 0x1c1de85e50005008e003867c803f0024260401d8012121a00dc6510e49005e1988090800f001c3e5801d0036005c003881d1056007c412802301860d3c23b813502f9007e004801b003a2074243897b1726007c3fe402382a208842e1886f161d007e15b85e501ed007600387cb00020024003801b103a053c15b8159003a11d400b882b021a0cc400f8825090e0ea42398ceb0eee19bc4a085c51026088c07280f0803f05f4465813508ee0d3a00ec009002e001c24e87cb104a20ac0be86190186066419d84ec8037001c3e58009003600742438824803b057c24483a901de11ca00dc017043220aa00bc009043500362e380cb0e1639fc3fe800d1025004e2e38b8c801311bc3fe8009000e20a406f800f01b63b0c40e80db007e124c0ac808f1971002600080090026036c3c64011802225ea009c00900563992008c00103da1e32004c001001211bc0a78b930022004c000863d08de1a2c0208cb30c1a088c18c851f111a0d64464401380020044237814f172618f4004801301f620ec27a8ace802700042378edd1416147c14c4009800211bc0a7800909062e52008c00108de1e1a004c00108de053c009801700020044004857508de004c0a786d51bbe14f436d800f80021e32004c001002633ec237814f001200742a88559004a091c1db806713be261c0c4801b001d0076000846f002600440a78009004614f400e83b700ce277c056401d8002004c237814f002f156c5c94013800211bc0a78013160605e2009c00108de007a008c00100121294237814f08d60044139844b189234bc29784ab068a024a008c20703b50026000801d0012004c2ba80270c0211c400885fb097e22bc12084bd08de053c049863d12921a2c19884df1966138c00b848a804f0004004801d0026021c008823b08de053c23584710bea009c5c9898b0c7a0c2c4e280fa804f12cc25e853d06060edc22e850f05ca00a200ec00100260024008846f092e1f2c01389d1010e091c1208339003a3694049401d88de00ac49e8b8916760f0c00e80bf007100ae000846f029d009e00084bd096600442358013001211bc18a845d09be0f4c3c7801f829e24f2009c00100120044123846f029e033a008c001001211bc241847f01a20082004c0130012120c23f802080130024009822f0f95002600f84bd0c7a0f3467e855b00220024709802709bd007e000846f0126000400f846f1a3a356c31e80bb004f0cc40a6401f8002004c23784b3097a007c31e8dd7061e117401383b50e660a9408184110fb9009e000801f08de15d4731814f08d617dc4c5401f804e1f2a00dc02f0549004e000846f02f2) (ReplayFast.packedGroup 4 0x206440e836d13a218b415e8ccf1256163401d8015006a0c4c4094009805a097c13387588007003c3fe8009005a000c412880b005620ac2c989850eda1d4c2e385ee801300242308003004600a2004c003003e002c2e18031001211dc0c080370505002e15b818100160dac198801280130dac00c820f0011004e15e803b044d002e0018825103211f441540038006208c01680130015000e0088003004a11d40c0882510320884196861f02360cec7294011801e1ff2001c36d0022005c1bf82b700360cc415e849905da02a400181110065005e008881d005a0dd400b816b05750046008801f904a264c40e4011839e0db432884a306fe0adc00d8011093200f4021813f0b6e22b200bc0470056202c2db830706ee1f7c30482db0c69004600b8332800f008c00680070aa6009c0108a550096012402c8247048a0dfc18d80390411003e01681f5005a0044017837b1a0e1f2c00f8822801b05ac5c5400b801a003a000c0010015012e0008514800f001c0ea404980020fa2023c007055e003a022c071001d002600484ca808700240b14041800e00241bc403d8002236a01cc001129900de0008964806b267c00740338002002445e4031800e07ea017c0db001d00b6003882880570ac40074029801211a2013c0070779009600484ae8007)) (q (ReplayFast.packedGroup 1 0x140228011000606040048325065a0cac40c881d0e3e0dfc14b8001005a001c006880b004e00ac60d4005804600140088003005a0024192832d0656) (ReplayFast.packedGroup 0 0x82000401f87ca8003000400e80028003))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24546 : (runProg 6 (evenMask 217) (s24546,get4 s24546 0) p24546).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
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
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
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
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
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
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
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
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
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
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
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
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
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
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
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
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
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
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3368 := (m.bitC 4 4 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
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
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4145 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5997 := (m.poolC false [3, 39] [12] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6013 := (m.poolC false [3, 54] [12] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6569 := (m.poolC false [34, 39] [12] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 51] [12] 0 0 (by decide))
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
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6702 := (m.poolC false [57, 58] [12] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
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
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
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
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  intro h14 h32 h40 h60 h63 h64 h78 h80 h84 h88 h96 h103 h104 h107 h124 h127
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u17 := (R (R (R (R Z4145 u14 14) u32 32) u78 78) u96 96)
  have u81 := (R (R (R (R Z4146 u14 14) u32 32) u78 78) u96 96)
  have u33 := (R (R (R (R Z4147 u14 14) u32 32) u78 78) u96 96)
  have u97 := (R (R (R (R Z4148 u14 14) u32 32) u78 78) u96 96)
  have u39 := (R (R (R (R (R Z5140 u14 14) u32 32) u78 78) u96 96) u103 103)
  have u43 := (R (R (R (R (R Z5142 u14 14) u32 32) u78 78) u96 96) u107 107)
  have u47 := (R u45 (R u43 (R u39 Z2393 39) 43) 45)
  have u59 := (R u63 (R u60 (R u43 Z3005 43) 60) 63)
  have good : Claims4 f s24546 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z5066 u14 14) u78 78),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R Z907 u17 17) u20 20),Z6632,(R (R Z907 u17 17) u20 20),(R (R Z907 u17 17) u20 20)⟩,⟨(R Z1948 u40 40),(R (R (R Z7661 u40 40) u88 88) u104 104),(R Z1948 u40 40),(R Z1948 u40 40)⟩,(R (R Z2892 u88 88) u104 104)⟩,⟨⟨(R u84 Z173 84),Z5962,(R u84 Z173 84),(R u84 Z173 84)⟩,⟨(R Z1143 u88 88),(R (R (R Z6862 u40 40) u64 64) u104 104),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u60 (R u43 Z2248 43) 60),(R (R (R Z7807 u40 40) u64 64) u104 104),(R u60 (R u43 Z2248 43) 60),(R u60 (R u43 Z2248 43) 60)⟩,(R (R Z3314 u96 96) u127 127)⟩,⟨⟨Z353,Z6198,Z353,Z353⟩,⟨(R Z1385 u59 59),(R (R Z7180 u40 40) u104 104),(R Z1385 u59 59),(R Z1385 u59 59)⟩,(R u49 Z2490 49),Z3641⟩,⟨⟨Z565,(R (R (R Z6464 u40 40) u88 88) u104 104),Z565,Z565⟩,⟨(R u93 Z1593 93),(R (R (R Z7445 u40 40) u80 80) u104 104),(R u93 Z1593 93),(R u93 Z1593 93)⟩,(R u113 Z2713 113),Z4737⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R (R Z5138 u14 14) u32 32) u78 78) u96 96),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z962 u17 17),(R Z6702 u59 59),(R Z962 u17 17),(R Z962 u17 17)⟩,⟨(R (R (R u39 Z1999 39) u40 40) u47 47),(R Z7704 u64 64),(R (R (R u39 Z1999 39) u40 40) u47 47),(R (R (R u39 Z1999 39) u40 40) u47 47)⟩,Z2965⟩,⟨⟨Z218,Z6034,Z218,Z218⟩,⟨(R Z1195 u88 88),(R Z6973 u88 88),(R Z1195 u88 88),(R Z1195 u88 88)⟩,(R (R Z2289 u107 107) u124 124),Z3359⟩,⟨⟨(R (R (R Z404 u80 80) u88 88) u104 104),(R Z6298 u80 80),(R (R (R Z404 u80 80) u88 88) u104 104),(R (R (R Z404 u80 80) u88 88) u104 104)⟩,⟨Z1411,(R (R Z7249 u40 40) u104 104),Z1411,Z1411⟩,(R u49 Z2528 49),Z3735⟩,⟨⟨Z581,Z6524,Z581,Z581⟩,⟨(R Z1761 u97 97),(R Z7501 u88 88),(R Z1761 u97 97),(R Z1761 u97 97)⟩,Z2768,Z4809⟩⟩,⟨⟨⟨Z87,(R (R Z5247 u32 32) u96 96),Z87,Z87⟩,⟨(R u84 Z1029 84),(R (R Z6771 u40 40) u104 104),(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z2156,(R (R Z7744 u40 40) u104 104),Z2156,Z2156⟩,(R (R (R Z3050 u107 107) u124 124) u127 127)⟩,⟨⟨Z277,Z6082,Z277,Z277⟩,⟨(R u93 Z1287 93),(R Z7020 u59 59),(R u93 Z1287 93),(R u93 Z1287 93)⟩,(R u109 Z2320 109),Z3465⟩,⟨⟨Z489,(R (R Z6348 u64 64) u80 80),Z489,Z489⟩,⟨(R (R u29 Z1483 29) u61 61),Z7323,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,(R u49 Z2576 49),Z3797⟩,⟨⟨(R Z612 u80 80),(R Z6562 u59 59),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1826,(R (R (R Z7545 u40 40) u64 64) u104 104),Z1826,Z1826⟩,Z2785,Z4874⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z5460 u32 32) u96 96),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u93 Z1083 93),Z6832,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z2185,(R Z7780 u59 59),Z2185,Z2185⟩,Z3198⟩,⟨⟨(R u39 Z315 39),Z6130,(R u39 Z315 39),(R u39 Z315 39)⟩,⟨Z1347,(R Z7135 u59 59),Z1347,Z1347⟩,(R u109 Z2358 109),Z3540⟩,⟨⟨Z524,Z6414,Z524,Z524⟩,⟨(R u93 Z1499 93),(R Z7381 u59 59),(R u93 Z1499 93),(R u93 Z1499 93)⟩,Z2626,Z3866⟩,⟨⟨Z767,(R (R Z6602 u40 40) u104 104),Z767,Z767⟩,⟨Z1864,(R (R (R Z7610 u40 40) u59 59) u104 104),Z1864,Z1864⟩,(R (R Z2839 u103 103) u127 127),Z4969⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5089 u14 14) u78 78),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 Z922 84),Z6658,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1967,(R (R (R (R Z7665 u40 40) u59 59) u88 88) u104 104),Z1967,Z1967⟩,(R u113 Z2928 113)⟩,⟨⟨Z178,(R Z5982 u88 88),Z178,Z178⟩,⟨Z1148,(R Z6879 u59 59),Z1148,Z1148⟩,⟨(R u60 (R u43 Z2252 43) 60),(R (R (R Z7813 u40 40) u59 59) u104 104),(R u60 (R u43 Z2252 43) 60),(R u60 (R u43 Z2252 43) 60)⟩,Z3318⟩,⟨⟨Z358,(R Z6228 u59 59),Z358,Z358⟩,⟨Z1392,(R (R (R Z7194 u40 40) u80 80) u104 104),Z1392,Z1392⟩,(R u113 Z2507 113),Z3680⟩,⟨⟨Z569,(R Z6478 u88 88),Z569,Z569⟩,⟨(R Z1733 u33 33),(R (R (R Z7461 u40 40) u80 80) u104 104),(R Z1733 u33 33),(R Z1733 u33 33)⟩,(R u113 Z2726 113),(R (R Z4753 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R (R Z5144 u14 14) u32 32) u78 78) u96 96),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z970 84),(R (R Z6740 u40 40) u104 104),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z2083,(R (R Z7708 u40 40) u104 104),Z2083,Z2083⟩,Z2989⟩,⟨⟨(R u65 Z232 65),Z6046,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1199 u88 88),(R (R Z6993 u40 40) u104 104),(R Z1199 u88 88),(R Z1199 u88 88)⟩,(R u45 Z2298 45),Z3375⟩,⟨⟨(R u65 Z434 65),(R Z6310 u80 80),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u60 Z1417 60),(R (R Z7267 u40 40) u104 104),(R u60 Z1417 60),(R u60 Z1417 60)⟩,(R u49 Z2532 49),Z3756⟩,⟨⟨Z585,(R Z6532 u64 64),Z585,Z585⟩,⟨(R u43 (R u39 Z1770 39) 43),(R (R Z7514 u40 40) u104 104),(R u43 (R u39 Z1770 39) 43),(R u43 (R u39 Z1770 39) 43)⟩,Z2772,Z4816⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z5261 u32 32) u96 96),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R u84 Z1036 84) u88 88),(R Z6783 u80 80),(R (R u84 Z1036 84) u88 88),(R (R u84 Z1036 84) u88 88)⟩,⟨Z2165,Z7748,Z2165,Z2165⟩,(R u60 Z3068 60)⟩,⟨⟨Z289,Z6090,Z289,Z289⟩,⟨Z1307,(R Z7069 u80 80),Z1307,Z1307⟩,(R u109 Z2324 109),Z3488⟩,⟨⟨Z501,Z6368,Z501,Z501⟩,⟨(R u93 Z1487 93),(R (R Z7345 u40 40) u104 104),(R u93 Z1487 93),(R u93 Z1487 93)⟩,(R u49 Z2588 49),Z3810⟩,⟨⟨Z618,(R (R Z6570 u40 40) u104 104),Z618,Z618⟩,⟨Z1833,(R Z7571 u88 88),Z1833,Z1833⟩,(R u63 Z2796 63),(R (R Z4906 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z5538 u32 32) u96 96),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1107,Z6841,Z1107,Z1107⟩,⟨(R u43 Z2191 43),(R Z7790 u64 64),(R u43 Z2191 43),(R u43 Z2191 43)⟩,Z3207⟩,⟨⟨Z329,Z6146,Z329,Z329⟩,⟨Z1353,(R (R Z7145 u40 40) u104 104),Z1353,Z1353⟩,(R u109 Z2412 109),Z3550⟩,⟨⟨Z541,Z6426,Z541,Z541⟩,⟨(R u29 Z1509 29),(R Z7406 u80 80),(R u29 Z1509 29),(R u29 Z1509 29)⟩,Z2660,Z3875⟩,⟨⟨(R Z774 u80 80),(R (R Z6608 u40 40) u104 104),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R Z1869 u104 104),(R Z7622 u64 64),(R Z1869 u104 104),(R Z1869 u104 104)⟩,Z2847,Z4992⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5103 u14 14) u78 78),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z927,(R Z6666 u59 59),Z927,Z927⟩,⟨(R Z1972 u104 104),(R Z7669 u88 88),(R Z1972 u104 104),(R Z1972 u104 104)⟩,Z2942⟩,⟨⟨(R u84 Z183 84),(R (R Z5998 u40 40) u104 104),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1158,(R (R Z6934 u80 80) u88 88),Z1158,Z1158⟩,⟨(R u60 Z2258 60),(R (R (R (R Z7817 u40 40) u59 59) u64 64) u104 104),(R u60 Z2258 60),(R u60 Z2258 60)⟩,Z3328⟩,⟨⟨Z365,Z6254,Z365,Z365⟩,⟨Z1396,(R (R Z7207 u40 40) u104 104),Z1396,Z1396⟩,(R u113 Z2515 113),Z3707⟩,⟨⟨Z573,Z6496,Z573,Z573⟩,⟨(R Z1737 u33 33),(R (R (R Z7465 u40 40) u80 80) u104 104),(R Z1737 u33 33),(R Z1737 u33 33)⟩,Z2748,(R (R Z4763 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5163 u14 14) u78 78),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z980,(R (R Z6756 u40 40) u104 104),Z980,Z980⟩,⟨(R u109 Z2128 109),Z7714,(R u109 Z2128 109),(R u109 Z2128 109)⟩,(R Z2994 u124 124)⟩,⟨⟨Z247,Z6058,Z247,Z247⟩,⟨Z1217,(R Z7007 u59 59),Z1217,Z1217⟩,(R (R (R u45 Z2312 45) u47 47) u61 61),Z3413⟩,⟨⟨(R u65 Z447 65),(R (R (R Z6320 u40 40) u80 80) u104 104),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u84 Z1441 84),(R (R (R Z7271 u40 40) u64 64) u104 104),(R u84 Z1441 84),(R u84 Z1441 84)⟩,(R u113 Z2552 113),Z3762⟩,⟨⟨Z595,(R (R Z6540 u40 40) u104 104),Z595,Z595⟩,⟨(R (R (R Z1813 u97 97) u103 103) u107 107),Z7534,(R (R (R Z1813 u97 97) u103 103) u107 107),(R (R (R Z1813 u97 97) u103 103) u107 107)⟩,Z2776,Z4836⟩⟩,⟨⟨⟨(R u1 Z102 1),Z5418,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R (R u84 Z1040 84) u88 88),(R Z6787 u80 80),(R (R u84 Z1040 84) u88 88),(R (R u84 Z1040 84) u88 88)⟩,⟨Z2174,(R (R Z7769 u40 40) u104 104),Z2174,Z2174⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨Z296,Z6102,Z296,Z296⟩,⟨Z1327,(R (R Z7087 u40 40) u104 104),Z1327,Z1327⟩,(R u45 Z2330 45),Z3495⟩,⟨⟨(R Z508 u78 78),Z6378,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R u93 Z1491 93),(R Z7369 u64 64),(R u93 Z1491 93),(R u93 Z1491 93)⟩,(R u113 Z2604 113),Z3826⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z6578,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1847,Z7590,Z1847,Z1847⟩,(R u63 (R u39 Z2807 39) 63),(R (R Z4914 u14 14) u78 78)⟩⟩,⟨⟨⟨Z159,(R (R Z5606 u32 32) u96 96),Z159,Z159⟩,⟨Z1127,Z6850,Z1127,Z1127⟩,⟨(R (R (R u43 Z2212 43) u47 47) u59 59),(R (R Z7799 u40 40) u104 104),(R (R (R u43 Z2212 43) u47 47) u59 59),(R (R (R u43 Z2212 43) u47 47) u59 59)⟩,(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64)⟩,⟨⟨Z340,(R Z6164 u59 59),Z340,Z340⟩,⟨Z1357,(R (R Z7149 u40 40) u104 104),Z1357,Z1357⟩,(R (R (R Z2459 u40 40) u47 47) u64 64),Z3586⟩,⟨⟨Z550,(R Z6442 u59 59),Z550,Z550⟩,⟨(R u29 Z1564 29),(R Z7419 u80 80),(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R u84 Z2667 84),Z3880⟩,⟨⟨Z786,(R (R Z6616 u40 40) u104 104),Z786,Z786⟩,⟨(R u45 Z1879 45),(R Z7638 u88 88),(R u45 Z1879 45),(R u45 Z1879 45)⟩,(R (R Z2865 u40 40) u64 64),(R (R Z5007 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R (R (R Z5116 u14 14) u32 32) u78 78) u96 96),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z957 u17 17) u20 20),Z6692,(R (R Z957 u17 17) u20 20),(R (R Z957 u17 17) u20 20)⟩,⟨(R Z1976 u104 104),(R (R Z7677 u64 64) u88 88),(R Z1976 u104 104),(R Z1976 u104 104)⟩,(R u60 Z2958 60)⟩,⟨⟨(R u84 Z187 84),Z6014,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1186,Z6950,Z1186,Z1186⟩,Z2279,Z3351⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z6266,(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1407,(R (R Z7240 u40 40) u104 104),Z1407,Z1407⟩,(R u49 Z2524 49),Z3719⟩,⟨⟨Z577,(R (R Z6504 u40 40) u104 104),Z577,Z577⟩,⟨Z1755,(R (R Z7473 u64 64) u80 80),Z1755,Z1755⟩,Z2755,Z4774⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5223,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z1019 84),(R Z6764 u80 80),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z2150,Z7738,Z2150,Z2150⟩,(R (R (R Z3046 u107 107) u124 124) u127 127)⟩,⟨⟨(R Z271 u14 14),(R (R Z6070 u40 40) u104 104),(R Z271 u14 14),(R Z271 u14 14)⟩,⟨(R (R Z1227 u20 20) u32 32),(R (R Z7012 u40 40) u104 104),(R (R Z1227 u20 20) u32 32),(R (R Z1227 u20 20) u32 32)⟩,(R u109 Z2316 109),Z3437⟩,⟨⟨(R Z481 u14 14),(R Z6338 u80 80),(R Z481 u14 14),(R Z481 u14 14)⟩,⟨(R (R Z1462 u96 96) u124 124),(R Z7296 u80 80),(R (R Z1462 u96 96) u124 124),(R (R Z1462 u96 96) u124 124)⟩,(R u113 Z2556 113),Z3773⟩,⟨⟨Z605,Z6554,Z605,Z605⟩,⟨Z1818,(R (R Z7541 u40 40) u104 104),Z1818,Z1818⟩,Z2781,(R (R Z4854 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z5427,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u93 Z1070 93),Z6809,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z2178,(R (R Z7773 u40 40) u104 104),Z2178,Z2178⟩,(R (R Z3180 u61 61) u64 64)⟩,⟨⟨Z300,Z6118,Z300,Z300⟩,⟨Z1336,(R Z7111 u88 88),Z1336,Z1336⟩,(R u45 Z2335 45),Z3501⟩,⟨⟨Z512,(R Z6394 u59 59),Z512,Z512⟩,⟨(R u93 Z1495 93),(R (R Z7373 u40 40) u104 104),(R u93 Z1495 93),(R u93 Z1495 93)⟩,(R u113 Z2614 113),Z3858⟩,⟨⟨(R Z746 u47 47),Z6590,(R Z746 u47 47),(R Z746 u47 47)⟩,⟨Z1854,(R (R Z7606 u40 40) u104 104),Z1854,Z1854⟩,(R Z2835 u127 127),(R (R Z4926 u32 32) u96 96)⟩⟩,⟨⟨⟨(R Z165 u20 20),Z5772,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1139,(R (R Z6858 u40 40) u104 104),Z1139,Z1139⟩,⟨(R u43 Z2244 43),(R (R Z7803 u40 40) u104 104),(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z3304⟩,⟨⟨(R Z349 u103 103),(R Z6174 u80 80),(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1368,(R Z7157 u64 64),Z1368,Z1368⟩,(R (R Z2483 u80 80) u104 104),Z3632⟩,⟨⟨(R Z561 u107 107),(R Z6456 u88 88),(R Z561 u107 107),(R Z561 u107 107)⟩,⟨(R u63 (R u29 Z1568 29) 63),(R (R (R Z7436 u40 40) u80 80) u104 104),(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,Z2681,Z3884⟩,⟨⟨Z883,(R (R (R Z6624 u40 40) u59 59) u104 104),Z883,Z883⟩,⟨(R (R Z1920 u97 97) u103 103),(R Z7655 u88 88),(R (R Z1920 u97 97) u103 103),(R (R Z1920 u97 97) u103 103)⟩,Z2877,(R (R Z5060 u14 14) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z5069 u14 14) u78 78),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z908 u17 17),(R Z6646 u59 59),(R Z908 u17 17),(R Z908 u17 17)⟩,⟨Z1956,(R (R (R Z7662 u40 40) u88 88) u104 104),Z1956,Z1956⟩,Z2893⟩,⟨⟨Z174,Z5966,Z174,Z174⟩,⟨(R Z1144 u88 88),Z6863,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u43 Z2249 43),(R (R Z7808 u40 40) u104 104),(R u43 Z2249 43),(R u43 Z2249 43)⟩,(R (R (R Z3315 u96 96) u124 124) u127 127)⟩,⟨⟨Z354,Z6200,Z354,Z354⟩,⟨Z1388,Z7181,Z1388,Z1388⟩,(R u49 Z2495 49),Z3672⟩,⟨⟨Z566,(R Z6468 u88 88),Z566,Z566⟩,⟨(R (R Z1604 u96 96) u127 127),(R Z7447 u80 80),(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,(R u113 Z2714 113),(R (R Z4740 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R (R Z5139 u14 14) u32 32) u78 78) u96 96),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z967 84),(R Z6704 u59 59),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R (R (R u39 Z2001 39) u40 40) u47 47),(R (R Z7705 u40 40) u104 104),(R (R (R u39 Z2001 39) u40 40) u47 47),(R (R (R u39 Z2001 39) u40 40) u47 47)⟩,Z2978⟩,⟨⟨(R u65 Z221 65),Z6036,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1196 u88 88),(R (R (R Z6974 u40 40) u88 88) u104 104),(R Z1196 u88 88),(R Z1196 u88 88)⟩,(R (R Z2291 u107 107) u124 124),Z3368⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),(R Z6300 u80 80),(R (R (R Z405 u80 80) u88 88) u104 104),(R (R (R Z405 u80 80) u88 88) u104 104)⟩,⟨Z1412,(R (R Z7257 u40 40) u104 104),Z1412,Z1412⟩,(R u49 Z2529 49),Z3737⟩,⟨⟨Z582,(R Z6526 u59 59),Z582,Z582⟩,⟨(R Z1762 u97 97),(R Z7503 u88 88),(R Z1762 u97 97),(R Z1762 u97 97)⟩,Z2769,Z4811⟩⟩,⟨⟨⟨Z88,Z5249,Z88,Z88⟩,⟨(R u84 Z1030 84),Z6772,(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z2157,(R (R Z7745 u40 40) u104 104),Z2157,Z2157⟩,(R (R Z3051 u107 107) u127 127)⟩,⟨⟨Z283,Z6084,Z283,Z283⟩,⟨(R u93 Z1292 93),(R Z7021 u64 64),(R u93 Z1292 93),(R u93 Z1292 93)⟩,(R u109 Z2321 109),Z3469⟩,⟨⟨Z495,Z6358,Z495,Z495⟩,⟨(R u93 Z1484 93),(R (R Z7324 u40 40) u104 104),(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R u49 Z2578 49),Z3799⟩,⟨⟨(R Z613 u80 80),(R Z6564 u59 59),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1827,Z7547,Z1827,Z1827⟩,Z2786,Z4887⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5479,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1091 u81 81),Z6834,(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨Z2186,(R Z7781 u64 64),Z2186,Z2186⟩,Z3199⟩,⟨⟨(R u39 Z320 39),Z6134,(R u39 Z320 39),(R u39 Z320 39)⟩,⟨Z1348,(R (R Z7137 u40 40) u104 104),Z1348,Z1348⟩,(R u109 Z2360 109),Z3545⟩,⟨⟨(R u43 Z531 43),Z6416,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1500,(R Z7393 u59 59),Z1500,Z1500⟩,Z2628,Z3868⟩,⟨⟨(R Z771 u80 80),(R (R Z6604 u40 40) u104 104),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R Z1865 u104 104),(R (R (R Z7611 u40 40) u64 64) u104 104),(R Z1865 u104 104),(R Z1865 u104 104)⟩,Z2840,(R (R Z4980 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R (R Z5091 u14 14) u32 32) u78 78) u96 96),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u84 Z923 84),Z6660,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1968,(R (R (R (R Z7666 u40 40) u64 64) u88 88) u104 104),Z1968,Z1968⟩,(R u113 Z2933 113)⟩,⟨⟨(R u84 Z179 84),Z5986,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z1149,(R (R Z6893 u40 40) u104 104),Z1149,Z1149⟩,⟨(R u60 Z2254 60),(R (R (R Z7814 u40 40) u64 64) u104 104),(R u60 Z2254 60),(R u60 Z2254 60)⟩,Z3319⟩,⟨⟨Z359,(R Z6234 u80 80),Z359,Z359⟩,⟨Z1393,(R Z7195 u80 80),Z1393,Z1393⟩,(R u113 Z2508 113),Z3684⟩,⟨⟨Z570,(R Z6484 u88 88),Z570,Z570⟩,⟨(R Z1734 u33 33),(R (R (R Z7462 u40 40) u80 80) u104 104),(R Z1734 u33 33),(R Z1734 u33 33)⟩,Z2731,(R (R Z4754 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R (R Z5146 u14 14) u32 32) u78 78) u96 96),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z971 84),Z6748,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨(R u45 (R u43 Z2084 43) 45),(R (R Z7709 u40 40) u104 104),(R u45 (R u43 Z2084 43) 45),(R u45 (R u43 Z2084 43) 45)⟩,Z2990⟩,⟨⟨(R u65 Z233 65),Z6048,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1204,(R Z6999 u59 59),Z1204,Z1204⟩,(R u45 Z2299 45),Z3382⟩,⟨⟨(R u65 Z440 65),(R Z6314 u80 80),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u60 Z1423 60),(R (R Z7268 u40 40) u104 104),(R u60 Z1423 60),(R u60 Z1423 60)⟩,(R u113 Z2549 113),Z3758⟩,⟨⟨Z588,Z6534,Z588,Z588⟩,⟨(R u43 Z1774 43),Z7517,(R u43 Z1774 43),(R u43 Z1774 43)⟩,Z2773,Z4822⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z5263 u32 32) u96 96),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R (R u84 Z1037 84) u88 88),(R Z6784 u80 80),(R (R u84 Z1037 84) u88 88),(R (R u84 Z1037 84) u88 88)⟩,⟨Z2166,(R Z7752 u59 59),Z2166,Z2166⟩,(R u60 Z3072 60)⟩,⟨⟨Z292,Z6092,Z292,Z292⟩,⟨Z1321,(R (R Z7070 u80 80) u88 88),Z1321,Z1321⟩,(R u109 Z2325 109),Z3489⟩,⟨⟨Z505,(R (R Z6369 u40 40) u104 104),Z505,Z505⟩,⟨(R u93 Z1488 93),Z7349,(R u93 Z1488 93),(R u93 Z1488 93)⟩,(R u49 Z2591 49),Z3811⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z6572 u40 40) u104 104),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1834,(R (R Z7580 u40 40) u104 104),Z1834,Z1834⟩,(R u39 Z2797 39),(R (R (R (R Z4910 u14 14) u32 32) u78 78) u96 96)⟩⟩,⟨⟨⟨Z139,Z5568,Z139,Z139⟩,⟨Z1108,Z6842,Z1108,Z1108⟩,⟨(R u43 Z2198 43),(R Z7795 u64 64),(R u43 Z2198 43),(R u43 Z2198 43)⟩,Z3208⟩,⟨⟨Z331,Z6154,Z331,Z331⟩,⟨Z1354,(R (R Z7146 u40 40) u104 104),Z1354,Z1354⟩,Z2435,Z3564⟩,⟨⟨Z543,Z6428,Z543,Z543⟩,⟨(R u93 Z1531 93),(R (R Z7411 u80 80) u88 88),(R u93 Z1531 93),(R u93 Z1531 93)⟩,(R u84 Z2661 84),Z3876⟩,⟨⟨Z776,(R (R Z6610 u40 40) u104 104),Z776,Z776⟩,⟨(R Z1870 u104 104),(R (R (R Z7635 u40 40) u88 88) u104 104),(R Z1870 u104 104),(R Z1870 u104 104)⟩,Z2853,(R (R Z5002 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R (R Z5104 u14 14) u32 32) u78 78) u96 96),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z928,(R Z6668 u59 59),Z928,Z928⟩,⟨(R Z1973 u104 104),(R Z7670 u88 88),(R Z1973 u104 104),(R Z1973 u104 104)⟩,Z2946⟩,⟨⟨(R u84 Z184 84),(R (R Z6000 u40 40) u104 104),(R u84 Z184 84),(R u84 Z184 84)⟩,⟨Z1167,(R (R (R Z6938 u40 40) u80 80) u104 104),Z1167,Z1167⟩,⟨(R u60 Z2259 60),(R Z7821 u59 59),(R u60 Z2259 60),(R u60 Z2259 60)⟩,Z3331⟩,⟨⟨Z367,Z6258,Z367,Z367⟩,⟨Z1401,(R (R Z7219 u40 40) u104 104),Z1401,Z1401⟩,(R u113 (R (R Z2521 u81 81) u97 97) 113),Z3708⟩,⟨⟨Z574,Z6498,Z574,Z574⟩,⟨Z1749,(R (R (R (R Z7466 u40 40) u59 59) u80 80) u104 104),Z1749,Z1749⟩,Z2749,(R (R Z4764 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5174 u14 14) u78 78),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z988 u81 81),Z6757,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨(R (R Z2133 u97 97) u107 107),(R (R Z7733 u40 40) u104 104),(R (R Z2133 u97 97) u107 107),(R (R Z2133 u97 97) u107 107)⟩,(R Z2995 u124 124)⟩,⟨⟨Z263,Z6060,Z263,Z263⟩,⟨(R (R Z1222 u20 20) u32 32),(R (R Z7009 u40 40) u104 104),(R (R Z1222 u20 20) u32 32),(R (R Z1222 u20 20) u32 32)⟩,(R u109 Z2313 109),Z3417⟩,⟨⟨Z455,(R Z6322 u80 80),Z455,Z455⟩,⟨Z1442,(R Z7282 u64 64),Z1442,Z1442⟩,(R u113 Z2553 113),Z3763⟩,⟨⟨Z599,Z6542,Z599,Z599⟩,⟨(R (R Z1814 u97 97) u103 103),(R Z7538 u64 64),(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,Z2777,(R (R Z4849 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z5420 u32 32) u96 96),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R (R u84 Z1041 84) u88 88),(R Z6788 u80 80),(R (R u84 Z1041 84) u88 88),(R (R u84 Z1041 84) u88 88)⟩,⟨Z2175,(R (R Z7770 u40 40) u104 104),Z2175,Z2175⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R Z297 u78 78),Z6106,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1328,(R (R Z7099 u40 40) u104 104),Z1328,Z1328⟩,(R u45 Z2331 45),Z3496⟩,⟨⟨Z509,Z6382,Z509,Z509⟩,⟨(R u93 Z1492 93),(R (R Z7370 u40 40) u104 104),(R u93 Z1492 93),(R u93 Z1492 93)⟩,(R u113 Z2605 113),Z3829⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z6580,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1848,(R (R Z7597 u40 40) u104 104),Z1848,Z1848⟩,Z2817,(R (R Z4917 u14 14) u78 78)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z5659 u32 32) u96 96),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1128,(R Z6855 u64 64),Z1128,Z1128⟩,⟨(R (R (R u43 Z2214 43) u47 47) u59 59),(R (R Z7800 u40 40) u104 104),(R (R (R u43 Z2214 43) u47 47) u59 59),(R (R (R u43 Z2214 43) u47 47) u59 59)⟩,(R (R u63 (R (R (R Z3234 u47 47) u59 59) u61 61) 63) u64 64)⟩,⟨⟨Z343,(R Z6166 u64 64),Z343,Z343⟩,⟨Z1358,(R (R (R Z7151 u40 40) u64 64) u104 104),Z1358,Z1358⟩,(R (R (R Z2460 u40 40) u47 47) u64 64),Z3591⟩,⟨⟨Z555,(R Z6444 u59 59),Z555,Z555⟩,⟨(R u29 Z1565 29),(R (R (R (R Z7426 u40 40) u80 80) u88 88) u104 104),(R u29 Z1565 29),(R u29 Z1565 29)⟩,(R u84 Z2670 84),Z3881⟩,⟨⟨Z795,(R (R Z6618 u40 40) u104 104),Z795,Z795⟩,⟨(R u45 (R u39 Z1886 39) 45),(R (R (R Z7644 u40 40) u88 88) u104 104),(R u45 (R u39 Z1886 39) 45),(R u45 (R u39 Z1886 39) 45)⟩,Z2867,(R (R Z5008 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R Z5123 u14 14) u78 78),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z958 u17 17) u20 20),(R Z6694 u59 59),(R (R Z958 u17 17) u20 20),(R (R Z958 u17 17) u20 20)⟩,⟨(R u39 Z1989 39),(R (R (R Z7687 u59 59) u64 64) u88 88),(R u39 Z1989 39),(R u39 Z1989 39)⟩,(R u60 Z2959 60)⟩,⟨⟨Z189,Z6018,Z189,Z189⟩,⟨Z1191,(R (R Z6951 u40 40) u104 104),Z1191,Z1191⟩,Z2281,Z3352⟩,⟨⟨(R (R Z401 u80 80) u104 104),Z6272,(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨Z1408,Z7241,Z1408,Z1408⟩,(R u49 Z2525 49),Z3721⟩,⟨⟨Z578,Z6512,Z578,Z578⟩,⟨Z1756,(R (R Z7482 u64 64) u80 80),Z1756,Z1756⟩,Z2757,Z4799⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5224 u32 32) u96 96),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z1023 84),Z6766,(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨Z2151,(R (R Z7741 u40 40) u104 104),Z2151,Z2151⟩,(R (R Z3047 u124 124) u127 127)⟩,⟨⟨(R Z272 u14 14),(R (R Z6072 u40 40) u104 104),(R Z272 u14 14),(R Z272 u14 14)⟩,⟨(R u29 Z1255 29),(R (R Z7013 u40 40) u104 104),(R u29 Z1255 29),(R u29 Z1255 29)⟩,(R u109 Z2317 109),Z3460⟩,⟨⟨Z483,(R Z6340 u80 80),Z483,Z483⟩,⟨(R u29 Z1468 29),(R (R (R Z7299 u40 40) u80 80) u104 104),(R u29 Z1468 29),(R u29 Z1468 29)⟩,(R u113 Z2557 113),Z3774⟩,⟨⟨Z606,Z6556,Z606,Z606⟩,⟨Z1820,(R (R Z7542 u40 40) u104 104),Z1820,Z1820⟩,Z2782,(R (R Z4855 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z5434,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u93 Z1076 93),(R (R Z6810 u40 40) u104 104),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z2182,(R (R (R Z7774 u40 40) u59 59) u104 104),Z2182,Z2182⟩,(R (R Z3181 u61 61) u64 64)⟩,⟨⟨(R u39 Z309 39),(R Z6122 u88 88),(R u39 Z309 39),(R u39 Z309 39)⟩,⟨Z1342,(R Z7114 u88 88),Z1342,Z1342⟩,(R u45 Z2337 45),Z3503⟩,⟨⟨Z515,(R Z6398 u64 64),Z515,Z515⟩,⟨(R u93 Z1496 93),(R (R (R Z7375 u40 40) u59 59) u104 104),(R u93 Z1496 93),(R u93 Z1496 93)⟩,(R u113 Z2615 113),Z3859⟩,⟨⟨(R Z747 u47 47),Z6592,(R Z747 u47 47),(R Z747 u47 47)⟩,⟨Z1858,(R (R Z7607 u40 40) u104 104),Z1858,Z1858⟩,(R Z2836 u103 103),Z4927⟩⟩,⟨⟨⟨(R Z166 u20 20),Z5848,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1140,(R (R Z6859 u40 40) u104 104),Z1140,Z1140⟩,⟨(R u60 (R u43 Z2245 43) 60),(R (R Z7804 u40 40) u104 104),(R u60 (R u43 Z2245 43) 60),(R u60 (R u43 Z2245 43) 60)⟩,(R (R Z3311 u124 124) u127 127)⟩,⟨⟨(R Z350 u103 103),Z6178,(R Z350 u103 103),(R Z350 u103 103)⟩,⟨Z1374,(R Z7162 u64 64),Z1374,Z1374⟩,(R (R Z2485 u80 80) u104 104),Z3633⟩,⟨⟨(R Z562 u107 107),(R Z6458 u88 88),(R Z562 u107 107),(R Z562 u107 107)⟩,⟨(R u63 (R u29 Z1569 29) 63),(R Z7437 u80 80),(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,(R u49 Z2682 49),Z3885⟩,⟨⟨(R (R Z904 u17 17) u20 20),(R (R (R Z6626 u40 40) u64 64) u104 104),(R (R Z904 u17 17) u20 20),(R (R Z904 u17 17) u20 20)⟩,⟨Z1924,(R (R Z7658 u59 59) u88 88),Z1924,Z1924⟩,(R (R Z2889 u88 88) u104 104),(R (R Z5061 u14 14) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z5071 u14 14) u78 78),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u84 Z920 84),(R Z6648 u59 59),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1957,(R (R (R Z7663 u40 40) u88 88) u104 104),Z1957,Z1957⟩,(R u113 Z2921 113)⟩,⟨⟨(R u84 Z175 84),(R Z5970 u80 80),(R u84 Z175 84),(R u84 Z175 84)⟩,⟨(R Z1145 u88 88),(R Z6867 u59 59),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u60 (R u43 Z2250 43) 60),(R (R Z7809 u40 40) u104 104),(R u60 (R u43 Z2250 43) 60),(R u60 (R u43 Z2250 43) 60)⟩,(R (R Z3316 u96 96) u124 124)⟩,⟨⟨Z355,(R (R Z6202 u40 40) u104 104),Z355,Z355⟩,⟨Z1389,(R Z7186 u59 59),Z1389,Z1389⟩,(R u49 (R (R Z2505 u17 17) u33 33) 49),Z3675⟩,⟨⟨Z567,(R Z6470 u88 88),Z567,Z567⟩,⟨Z1712,(R (R (R Z7453 u40 40) u80 80) u104 104),Z1712,Z1712⟩,(R u113 Z2719 113),Z4741⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R (R Z5141 u14 14) u32 32) u78 78) u96 96),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z968 84),(R (R Z6710 u59 59) u64 64),(R u84 Z968 84),(R u84 Z968 84)⟩,⟨(R (R (R u39 Z2002 39) u40 40) u47 47),(R (R Z7706 u40 40) u104 104),(R (R (R u39 Z2002 39) u40 40) u47 47),(R (R (R u39 Z2002 39) u40 40) u47 47)⟩,Z2979⟩,⟨⟨(R u65 Z226 65),Z6038,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1197 u88 88),(R Z6975 u88 88),(R Z1197 u88 88),(R Z1197 u88 88)⟩,(R (R Z2292 u107 107) u124 124),Z3370⟩,⟨⟨Z406,(R (R Z6302 u80 80) u88 88),Z406,Z406⟩,⟨Z1413,(R Z7264 u64 64),Z1413,Z1413⟩,(R u49 Z2530 49),Z3738⟩,⟨⟨Z583,(R Z6528 u59 59),Z583,Z583⟩,⟨(R Z1763 u97 97),(R (R (R Z7504 u40 40) u88 88) u104 104),(R Z1763 u97 97),(R Z1763 u97 97)⟩,Z2770,Z4814⟩⟩,⟨⟨⟨(R u1 Z89 1),Z5256,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u84 Z1031 84),(R Z6777 u59 59),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z2159,(R (R (R Z7746 u40 40) u59 59) u104 104),Z2159,Z2159⟩,(R u60 Z3066 60)⟩,⟨⟨Z285,Z6086,Z285,Z285⟩,⟨(R u93 Z1293 93),(R Z7033 u64 64),(R u93 Z1293 93),(R u93 Z1293 93)⟩,(R u109 Z2322 109),Z3470⟩,⟨⟨Z499,Z6362,Z499,Z499⟩,⟨(R u93 Z1485 93),(R (R (R Z7335 u40 40) u88 88) u104 104),(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u49 Z2579 49),Z3800⟩,⟨⟨(R Z616 u80 80),(R Z6566 u64 64),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1828,(R Z7556 u64 64),Z1828,Z1828⟩,Z2787,Z4899⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z5521 u32 32) u96 96),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1095,Z6839,Z1095,Z1095⟩,⟨Z2187,Z7784,Z2187,Z2187⟩,Z3202⟩,⟨⟨Z321,(R (R Z6138 u40 40) u104 104),Z321,Z321⟩,⟨Z1349,(R Z7143 u59 59),Z1349,Z1349⟩,(R u109 Z2361 109),Z3546⟩,⟨⟨Z533,(R (R Z6418 u40 40) u104 104),Z533,Z533⟩,⟨(R u29 Z1505 29),(R (R Z7399 u80 80) u88 88),(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R u60 Z2645 60),Z3873⟩,⟨⟨(R Z772 u80 80),(R (R Z6605 u40 40) u104 104),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R Z1866 u104 104),Z7614,(R Z1866 u104 104),(R Z1866 u104 104)⟩,Z2841,Z4981⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5093 u14 14) u78 78),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z924 84),Z6662,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨Z1969,(R Z7667 u88 88),Z1969,Z1969⟩,(R u113 Z2934 113)⟩,⟨⟨Z180,Z5990,Z180,Z180⟩,⟨Z1154,(R (R Z6924 u40 40) u104 104),Z1154,Z1154⟩,⟨Z2255,(R (R (R Z7815 u40 40) u59 59) u104 104),Z2255,Z2255⟩,Z3320⟩,⟨⟨Z361,Z6238,Z361,Z361⟩,⟨Z1394,(R Z7197 u80 80),Z1394,Z1394⟩,(R u113 Z2511 113),Z3686⟩,⟨⟨Z571,(R (R Z6488 u59 59) u88 88),Z571,Z571⟩,⟨(R Z1735 u33 33),(R (R (R Z7463 u40 40) u80 80) u104 104),(R Z1735 u33 33),(R Z1735 u33 33)⟩,Z2734,(R (R (R (R Z4757 u14 14) u32 32) u78 78) u96 96)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5158 u14 14) u78 78),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z972 84),(R Z6749 u80 80),(R u84 Z972 84),(R u84 Z972 84)⟩,⟨(R u109 Z2115 109),(R (R (R Z7710 u40 40) u59 59) u104 104),(R u109 Z2115 109),(R u109 Z2115 109)⟩,Z2991⟩,⟨⟨(R u65 Z239 65),Z6050,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1205,(R (R Z7001 u40 40) u104 104),Z1205,Z1205⟩,(R u45 Z2306 45),Z3384⟩,⟨⟨(R u65 Z441 65),(R Z6316 u80 80),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u60 Z1429 60),(R (R Z7269 u40 40) u104 104),(R u60 Z1429 60),(R u60 Z1429 60)⟩,(R u113 Z2550 113),Z3759⟩,⟨⟨Z593,Z6536,Z593,Z593⟩,⟨(R u43 (R u39 Z1783 39) 43),(R (R Z7523 u40 40) u104 104),(R u43 (R u39 Z1783 39) 43),(R u43 (R u39 Z1783 39) 43)⟩,Z2774,(R (R Z4827 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z5264 u32 32) u96 96),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R (R u84 Z1038 84) u88 88),(R (R (R Z6785 u40 40) u80 80) u104 104),(R (R u84 Z1038 84) u88 88),(R (R u84 Z1038 84) u88 88)⟩,⟨Z2170,(R Z7757 u59 59),Z2170,Z2170⟩,(R (R u60 (R Z3075 u59 59) 60) u64 64)⟩,⟨⟨(R Z294 u78 78),(R Z6094 u59 59),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1322,(R (R (R Z7074 u40 40) u80 80) u104 104),Z1322,Z1322⟩,(R u109 Z2326 109),Z3491⟩,⟨⟨(R Z506 u78 78),(R (R Z6370 u40 40) u104 104),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R u93 Z1489 93),(R (R Z7354 u40 40) u104 104),(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R u113 Z2602 113),Z3813⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z6574,(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨Z1838,Z7588,Z1838,Z1838⟩,(R u63 (R u39 Z2801 39) 63),(R (R Z4911 u14 14) u78 78)⟩⟩,⟨⟨⟨Z141,(R (R Z5587 u32 32) u96 96),Z141,Z141⟩,⟨Z1111,(R (R Z6848 u40 40) u104 104),Z1111,Z1111⟩,⟨(R u43 Z2204 43),(R (R Z7797 u40 40) u104 104),(R u43 Z2204 43),(R u43 Z2204 43)⟩,Z3209⟩,⟨⟨Z332,Z6156,Z332,Z332⟩,⟨Z1355,(R (R Z7147 u40 40) u104 104),Z1355,Z1355⟩,(R (R (R Z2456 u40 40) u47 47) u64 64),Z3575⟩,⟨⟨Z544,Z6434,Z544,Z544⟩,⟨(R u93 Z1533 93),(R Z7414 u80 80),(R u93 Z1533 93),(R u93 Z1533 93)⟩,(R u84 Z2664 84),Z3877⟩,⟨⟨Z782,(R (R Z6612 u40 40) u104 104),Z782,Z782⟩,⟨Z1871,(R Z7636 u88 88),Z1871,Z1871⟩,(R (R Z2861 u40 40) u64 64),(R (R Z5003 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),(R (R Z5111 u14 14) u78 78),(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R Z934 u81 81),Z6680,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R Z1974 u104 104),(R (R Z7671 u59 59) u88 88),(R Z1974 u104 104),(R Z1974 u104 104)⟩,(R u60 Z2949 60)⟩,⟨⟨Z185,Z6002,Z185,Z185⟩,⟨Z1172,(R Z6941 u80 80),Z1172,Z1172⟩,⟨(R u60 Z2261 60),(R (R Z7832 u59 59) u64 64),(R u60 Z2261 60),(R u60 Z2261 60)⟩,Z3333⟩,⟨⟨Z370,(R (R Z6262 u40 40) u104 104),Z370,Z370⟩,⟨Z1404,Z7220,Z1404,Z1404⟩,Z2522,Z3710⟩,⟨⟨Z575,Z6500,Z575,Z575⟩,⟨Z1751,(R (R (R (R Z7467 u40 40) u64 64) u80 80) u104 104),Z1751,Z1751⟩,Z2750,Z4770⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5188 u14 14) u78 78),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z1017 84),Z6759,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z2136,Z7734,Z2136,Z2136⟩,(R Z2996 u124 124)⟩,⟨⟨(R Z269 u14 14),Z6062,(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R Z1224 u20 20),(R (R Z7010 u40 40) u104 104),(R Z1224 u20 20),(R Z1224 u20 20)⟩,(R u109 Z2314 109),Z3422⟩,⟨⟨Z459,(R Z6326 u80 80),Z459,Z459⟩,⟨(R u84 Z1447 84),(R Z7286 u64 64),(R u84 Z1447 84),(R u84 Z1447 84)⟩,(R u113 Z2554 113),Z3765⟩,⟨⟨Z600,Z6546,Z600,Z600⟩,⟨(R (R Z1815 u97 97) u107 107),(R (R Z7539 u40 40) u104 104),(R (R Z1815 u97 97) u107 107),(R (R Z1815 u97 97) u107 107)⟩,Z2778,(R (R Z4850 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z5421,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u29 Z1044 29),(R (R Z6792 u64 64) u80 80),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z2176,(R (R Z7771 u40 40) u104 104),Z2176,Z2176⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R Z298 u78 78),(R Z6110 u80 80),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1330,Z7100,Z1330,Z1330⟩,(R u45 Z2332 45),Z3498⟩,⟨⟨(R Z510 u78 78),Z6384,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u93 Z1493 93),(R (R Z7371 u40 40) u104 104),(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u113 Z2612 113),Z3830⟩,⟨⟨Z724,Z6586,Z724,Z724⟩,⟨Z1852,(R Z7604 u64 64),Z1852,Z1852⟩,Z2820,(R (R Z4919 u14 14) u78 78)⟩⟩,⟨⟨⟨Z163,(R (R Z5720 u32 32) u96 96),Z163,Z163⟩,⟨Z1131,(R (R Z6856 u40 40) u104 104),Z1131,Z1131⟩,⟨Z2242,(R (R (R Z7801 u40 40) u59 59) u104 104),Z2242,Z2242⟩,(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64)⟩,⟨⟨Z347,Z6170,Z347,Z347⟩,⟨Z1359,Z7154,Z1359,Z1359⟩,Z2467,Z3613⟩,⟨⟨Z559,(R Z6446 u64 64),Z559,Z559⟩,⟨(R u63 (R u29 Z1566 29) 63),(R (R Z7429 u80 80) u88 88),(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,(R u84 Z2673 84),Z3882⟩,⟨⟨(R (R Z798 u14 14) u32 32),(R (R Z6620 u40 40) u104 104),(R (R Z798 u14 14) u32 32),(R (R Z798 u14 14) u32 32)⟩,⟨(R u109 Z1905 109),(R Z7649 u88 88),(R u109 Z1905 109),(R u109 Z1905 109)⟩,Z2868,(R (R Z5010 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R (R (R (R Z5127 u14 14) u32 32) u78 78) u96 96),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z959 u17 17) u20 20),(R Z6696 u59 59),(R (R Z959 u17 17) u20 20),(R (R Z959 u17 17) u20 20)⟩,⟨(R u39 Z1996 39),(R (R Z7689 u40 40) u104 104),(R u39 Z1996 39),(R u39 Z1996 39)⟩,(R u60 Z2961 60)⟩,⟨⟨Z194,(R Z6026 u64 64),Z194,Z194⟩,⟨Z1193,Z6952,Z1193,Z1193⟩,Z2283,Z3353⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R Z6286 u59 59),(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨Z1409,Z7243,Z1409,Z1409⟩,(R u49 Z2526 49),Z3722⟩,⟨⟨Z579,Z6518,Z579,Z579⟩,⟨(R Z1759 u97 97),(R (R Z7493 u40 40) u104 104),(R Z1759 u97 97),(R Z1759 u97 97)⟩,Z2763,(R (R Z4802 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5231,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z1024 84),Z6768,(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z2152,(R (R Z7742 u40 40) u104 104),Z2152,Z2152⟩,(R (R (R Z3048 u107 107) u124 124) u127 127)⟩,⟨⟨(R Z273 u14 14),Z6074,(R Z273 u14 14),(R Z273 u14 14)⟩,⟨(R u93 Z1281 93),(R (R (R Z7014 u40 40) u59 59) u104 104),(R u93 Z1281 93),(R u93 Z1281 93)⟩,(R u109 Z2318 109),Z3463⟩,⟨⟨(R Z484 u14 14),(R (R Z6344 u59 59) u80 80),(R Z484 u14 14),(R Z484 u14 14)⟩,⟨(R u29 Z1473 29),(R Z7300 u80 80),(R u29 Z1473 29),(R u29 Z1473 29)⟩,(R u113 Z2558 113),Z3793⟩,⟨⟨Z607,Z6558,Z607,Z607⟩,⟨Z1821,(R (R Z7543 u40 40) u104 104),Z1821,Z1821⟩,Z2783,(R (R Z4857 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z5436,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u93 Z1077 93),(R (R (R Z6821 u40 40) u88 88) u104 104),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z2183,(R (R (R Z7775 u40 40) u64 64) u104 104),Z2183,Z2183⟩,(R (R Z3182 u61 61) u64 64)⟩,⟨⟨(R u39 Z310 39),Z6126,(R u39 Z310 39),(R u39 Z310 39)⟩,⟨Z1344,(R (R Z7120 u40 40) u104 104),Z1344,Z1344⟩,(R u109 Z2356 109),Z3505⟩,⟨⟨(R u43 Z519 43),(R Z6404 u88 88),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u93 Z1497 93),(R (R (R Z7376 u40 40) u64 64) u104 104),(R u93 Z1497 93),(R u93 Z1497 93)⟩,(R u113 Z2616 113),Z3860⟩,⟨⟨(R Z748 u47 47),(R Z6596 u59 59),(R Z748 u47 47),(R Z748 u47 47)⟩,⟨Z1859,(R (R Z7608 u40 40) u104 104),Z1859,Z1859⟩,(R (R Z2837 u103 103) u127 127),(R (R Z4955 u32 32) u96 96)⟩⟩,⟨⟨⟨(R Z167 u20 20),Z5954,(R Z167 u20 20),(R Z167 u20 20)⟩,⟨Z1141,(R (R Z6860 u40 40) u104 104),Z1141,Z1141⟩,⟨(R u43 Z2246 43),(R (R Z7805 u40 40) u104 104),(R u43 Z2246 43),(R u43 Z2246 43)⟩,(R (R (R Z3312 u96 96) u124 124) u127 127)⟩,⟨⟨(R Z351 u103 103),(R Z6188 u88 88),(R Z351 u103 103),(R Z351 u103 103)⟩,⟨(R Z1383 u59 59),(R Z7173 u80 80),(R Z1383 u59 59),(R Z1383 u59 59)⟩,(R (R Z2486 u80 80) u104 104),Z3635⟩,⟨⟨(R Z563 u107 107),(R Z6460 u88 88),(R Z563 u107 107),(R Z563 u107 107)⟩,⟨(R u93 Z1590 93),(R Z7439 u80 80),(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R Z2705 u61 61),(R (R Z4733 u14 14) u78 78)⟩,⟨⟨(R (R Z905 u17 17) u20 20),(R (R (R Z6628 u40 40) u64 64) u104 104),(R (R Z905 u17 17) u20 20),(R (R Z905 u17 17) u20 20)⟩,⟨Z1943,(R (R Z7659 u64 64) u88 88),Z1943,Z1943⟩,(R (R Z2890 u88 88) u104 104),(R (R (R (R Z5062 u14 14) u32 32) u78 78) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),(R (R Z5088 u14 14) u78 78),(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R u84 Z921 84),Z6656,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨Z1960,(R (R (R Z7664 u40 40) u88 88) u104 104),Z1960,Z1960⟩,(R u113 Z2927 113)⟩,⟨⟨(R u84 Z177 84),Z5974,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R Z1147 u88 88),(R Z6877 u64 64),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u43 Z2251 43),(R (R (R Z7810 u40 40) u59 59) u104 104),(R u43 Z2251 43),(R u43 Z2251 43)⟩,Z3317⟩,⟨⟨Z356,Z6218,Z356,Z356⟩,⟨Z1390,(R Z7191 u80 80),Z1390,Z1390⟩,(R u113 Z2506 113),Z3677⟩,⟨⟨Z568,(R Z6472 u88 88),Z568,Z568⟩,⟨Z1723,(R Z7455 u80 80),Z1723,Z1723⟩,(R u113 Z2720 113),(R (R Z4751 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R (R Z5143 u14 14) u32 32) u78 78) u96 96),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z969 84),(R (R Z6723 u40 40) u104 104),(R u84 Z969 84),(R u84 Z969 84)⟩,⟨(R (R u39 Z2003 39) u47 47),(R (R Z7707 u40 40) u104 104),(R (R u39 Z2003 39) u47 47),(R (R u39 Z2003 39) u47 47)⟩,Z2982⟩,⟨⟨(R u65 Z227 65),(R Z6042 u80 80),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1198 u88 88),Z6987,(R Z1198 u88 88),(R Z1198 u88 88)⟩,(R (R Z2293 u107 107) u124 124),Z3373⟩,⟨⟨(R u1 Z408 1),(R Z6306 u80 80),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1416,(R (R Z7266 u40 40) u104 104),Z1416,Z1416⟩,(R u49 Z2531 49),Z3739⟩,⟨⟨Z584,(R Z6530 u64 64),Z584,Z584⟩,⟨Z1765,(R Z7505 u88 88),Z1765,Z1765⟩,Z2771,(R (R Z4815 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z5259 u32 32) u96 96),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u84 Z1035 84),(R Z6782 u80 80),(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z2164,(R (R (R Z7747 u40 40) u64 64) u104 104),Z2164,Z2164⟩,(R u60 Z3067 60)⟩,⟨⟨Z286,Z6088,Z286,Z286⟩,⟨(R u93 Z1299 93),(R (R Z7060 u40 40) u104 104),(R u93 Z1299 93),(R u93 Z1299 93)⟩,(R u109 Z2323 109),Z3471⟩,⟨⟨Z500,Z6366,Z500,Z500⟩,⟨(R u93 Z1486 93),(R (R Z7341 u59 59) u88 88),(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R u49 Z2587 49),Z3803⟩,⟨⟨(R Z617 u80 80),(R (R Z6569 u40 40) u104 104),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1832,(R (R (R Z7570 u40 40) u88 88) u104 104),Z1832,Z1832⟩,(R u63 (R u39 Z2795 39) 63),(R (R Z4904 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z5532 u32 32) u96 96),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1096,(R (R Z6840 u40 40) u104 104),Z1096,Z1096⟩,⟨Z2188,(R Z7786 u64 64),Z2188,Z2188⟩,Z3205⟩,⟨⟨Z328,(R (R Z6140 u40 40) u104 104),Z328,Z328⟩,⟨Z1351,(R Z7144 u64 64),Z1351,Z1351⟩,(R u109 Z2363 109),Z3547⟩,⟨⟨Z539,(R (R Z6420 u40 40) u104 104),Z539,Z539⟩,⟨(R u29 Z1507 29),(R (R (R Z7403 u40 40) u80 80) u104 104),(R u29 Z1507 29),(R u29 Z1507 29)⟩,(R Z2651 u20 20),Z3874⟩,⟨⟨(R Z773 u80 80),(R (R Z6606 u40 40) u104 104),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R Z1867 u104 104),Z7615,(R Z1867 u104 104),(R Z1867 u104 104)⟩,Z2844,(R (R Z4991 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5098 u14 14) u78 78),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z926,Z6664,Z926,Z926⟩,⟨(R Z1971 u104 104),(R Z7668 u88 88),(R Z1971 u104 104),(R Z1971 u104 104)⟩,(R u113 Z2939 113)⟩,⟨⟨(R u84 Z181 84),(R (R Z5997 u40 40) u104 104),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1155,(R Z6932 u80 80),Z1155,Z1155⟩,⟨Z2257,(R (R (R Z7816 u40 40) u64 64) u104 104),Z2257,Z2257⟩,Z3325⟩,⟨⟨Z364,Z6242,Z364,Z364⟩,⟨Z1395,(R Z7199 u80 80),Z1395,Z1395⟩,(R u113 Z2512 113),Z3688⟩,⟨⟨Z572,Z6494,Z572,Z572⟩,⟨(R Z1736 u33 33),(R (R (R Z7464 u40 40) u80 80) u104 104),(R Z1736 u33 33),(R Z1736 u33 33)⟩,Z2737,(R (R Z4758 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5161 u14 14) u78 78),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z979,Z6753,Z979,Z979⟩,⟨(R u109 Z2116 109),(R (R (R Z7711 u40 40) u64 64) u104 104),(R u109 Z2116 109),(R u109 Z2116 109)⟩,(R Z2993 u124 124)⟩,⟨⟨Z244,(R Z6054 u88 88),Z244,Z244⟩,⟨Z1211,Z7004,Z1211,Z1211⟩,(R u45 Z2310 45),Z3385⟩,⟨⟨(R u65 Z446 65),(R (R (R Z6318 u40 40) u80 80) u104 104),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R Z1434 u20 20) u32 32),(R (R (R Z7270 u40 40) u59 59) u104 104),(R (R Z1434 u20 20) u32 32),(R (R Z1434 u20 20) u32 32)⟩,(R u113 Z2551 113),Z3760⟩,⟨⟨Z594,(R (R Z6538 u40 40) u104 104),Z594,Z594⟩,⟨(R (R (R Z1812 u97 97) u103 103) u107 107),(R (R Z7531 u40 40) u104 104),(R (R (R Z1812 u97 97) u103 103) u107 107),(R (R (R Z1812 u97 97) u103 103) u107 107)⟩,Z2775,Z4831⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z5266 u32 32) u96 96),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u84 Z1039 84),(R Z6786 u80 80),(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨Z2173,(R Z7762 u64 64),Z2173,Z2173⟩,(R (R u60 (R Z3077 u59 59) 60) u64 64)⟩,⟨⟨(R Z295 u78 78),(R Z6098 u64 64),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1323,(R Z7078 u80 80),Z1323,Z1323⟩,(R u109 Z2328 109),Z3493⟩,⟨⟨(R Z507 u78 78),(R (R Z6372 u40 40) u104 104),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u93 Z1490 93),(R (R Z7362 u40 40) u104 104),(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u113 Z2603 113),Z3823⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z6576,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1846,(R (R Z7589 u40 40) u104 104),Z1846,Z1846⟩,(R u63 Z2805 63),(R (R Z4912 u14 14) u78 78)⟩⟩,⟨⟨⟨Z150,(R (R Z5601 u32 32) u96 96),Z150,Z150⟩,⟨Z1114,Z6849,Z1114,Z1114⟩,⟨(R (R (R u43 Z2210 43) u47 47) u59 59),(R (R Z7798 u40 40) u104 104),(R (R (R u43 Z2210 43) u47 47) u59 59),(R (R (R u43 Z2210 43) u47 47) u59 59)⟩,(R (R u63 (R (R (R Z3232 u47 47) u59 59) u61 61) 63) u64 64)⟩,⟨⟨Z334,(R Z6162 u59 59),Z334,Z334⟩,⟨Z1356,(R (R Z7148 u40 40) u104 104),Z1356,Z1356⟩,(R (R Z2458 u47 47) u64 64),Z3581⟩,⟨⟨Z546,Z6440,Z546,Z546⟩,⟨(R u93 Z1535 93),(R (R (R Z7415 u40 40) u80 80) u104 104),(R u93 Z1535 93),(R u93 Z1535 93)⟩,Z2666,Z3878⟩,⟨⟨Z784,(R (R Z6614 u40 40) u104 104),Z784,Z784⟩,⟨(R u45 (R u39 Z1873 39) 45),(R Z7637 u88 88),(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,(R (R Z2864 u40 40) u64 64),(R (R Z5005 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z5115 u14 14) u78 78),Z35,Z35⟩,⟨Z936,Z6690,Z936,Z936⟩,⟨Z1975,(R Z7675 u88 88),Z1975,Z1975⟩,(R u60 Z2950 60)⟩,⟨⟨(R u84 Z186 84),Z6013,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1174,Z6948,Z1174,Z1174⟩,⟨(R u60 Z2262 60),(R Z7841 u64 64),(R u60 Z2262 60),(R u60 Z2262 60)⟩,Z3335⟩,⟨⟨Z380,(R (R Z6264 u40 40) u104 104),Z380,Z380⟩,⟨Z1406,(R (R (R Z7230 u40 40) u88 88) u104 104),Z1406,Z1406⟩,(R u49 Z2523 49),Z3716⟩,⟨⟨Z576,(R (R Z6502 u40 40) u104 104),Z576,Z576⟩,⟨Z1753,(R Z7469 u80 80),Z1753,Z1753⟩,Z2754,(R (R Z4773 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5208,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z1018 84),(R Z6762 u59 59),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z2145,Z7735,Z2145,Z2145⟩,(R Z2998 u124 124)⟩,⟨⟨Z270,Z6066,Z270,Z270⟩,⟨(R (R Z1226 u20 20) u32 32),(R (R Z7011 u40 40) u104 104),(R (R Z1226 u20 20) u32 32),(R (R Z1226 u20 20) u32 32)⟩,(R u109 Z2315 109),Z3427⟩,⟨⟨Z475,(R Z6334 u80 80),Z475,Z475⟩,⟨(R u84 Z1453 84),(R Z7288 u59 59),(R u84 Z1453 84),(R u84 Z1453 84)⟩,(R u113 Z2555 113),Z3767⟩,⟨⟨Z601,Z6548,Z601,Z601⟩,⟨(R (R (R Z1817 u97 97) u103 103) u107 107),(R (R Z7540 u40 40) u104 104),(R (R (R Z1817 u97 97) u103 103) u107 107),(R (R (R Z1817 u97 97) u103 103) u107 107)⟩,Z2780,(R (R Z4852 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z5422,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u29 Z1056 29),(R (R Z6798 u40 40) u104 104),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z2177,(R (R Z7772 u40 40) u104 104),Z2177,Z2177⟩,Z3158⟩,⟨⟨(R Z299 u78 78),Z6114,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1335,(R (R (R Z7110 u40 40) u88 88) u104 104),Z1335,Z1335⟩,(R u45 Z2334 45),Z3500⟩,⟨⟨(R Z511 u78 78),Z6386,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R u93 Z1494 93),(R (R Z7372 u40 40) u104 104),(R u93 Z1494 93),(R u93 Z1494 93)⟩,(R u113 Z2613 113),Z3854⟩,⟨⟨Z729,Z6588,Z729,Z729⟩,⟨Z1853,(R (R Z7605 u40 40) u104 104),Z1853,Z1853⟩,(R (R Z2834 u103 103) u127 127),Z4923⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z5736 u32 32) u96 96),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1138,(R (R Z6857 u40 40) u104 104),Z1138,Z1138⟩,⟨(R u43 Z2243 43),(R (R (R Z7802 u40 40) u64 64) u104 104),(R u43 Z2243 43),(R u43 Z2243 43)⟩,(R u63 (R (R (R Z3237 u47 47) u59 59) u61 61) 63)⟩,⟨⟨(R Z348 u103 103),Z6172,(R Z348 u103 103),(R Z348 u103 103)⟩,⟨Z1360,(R Z7156 u59 59),Z1360,Z1360⟩,Z2473,Z3620⟩,⟨⟨(R Z560 u107 107),(R Z6452 u88 88),(R Z560 u107 107),(R Z560 u107 107)⟩,⟨(R u29 Z1567 29),(R (R Z7430 u80 80) u88 88),(R u29 Z1567 29),(R u29 Z1567 29)⟩,(R Z2675 u124 124),Z3883⟩,⟨⟨(R Z802 u32 32),(R (R (R Z6622 u40 40) u59 59) u104 104),(R Z802 u32 32),(R Z802 u32 32)⟩,⟨(R u109 Z1906 109),(R (R (R Z7652 u40 40) u88 88) u104 104),(R u109 Z1906 109),(R u109 Z1906 109)⟩,Z2871,Z5040⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R (R Z5136 u14 14) u78 78),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z960 u17 17) u20 20),(R Z6698 u64 64),(R (R Z960 u17 17) u20 20),(R (R Z960 u17 17) u20 20)⟩,⟨(R (R (R u39 Z1998 39) u40 40) u47 47),(R (R Z7697 u40 40) u104 104),(R (R (R u39 Z1998 39) u40 40) u47 47),(R (R (R u39 Z1998 39) u40 40) u47 47)⟩,(R u60 Z2962 60)⟩,⟨⟨(R u1 Z195 1),Z6030,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1194,(R Z6971 u88 88),Z1194,Z1194⟩,Z2286,Z3357⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),(R Z6294 u80 80),(R (R (R Z403 u80 80) u88 88) u104 104),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨Z1410,(R Z7246 u59 59),Z1410,Z1410⟩,(R u49 Z2527 49),Z3733⟩,⟨⟨Z580,Z6520,Z580,Z580⟩,⟨(R Z1760 u97 97),(R Z7499 u59 59),(R Z1760 u97 97),(R Z1760 u97 97)⟩,Z2764,Z4804⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5236 u32 32) u96 96),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z1025 84),Z6770,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z2154,(R (R Z7743 u40 40) u104 104),Z2154,Z2154⟩,(R (R Z3049 u107 107) u124 124)⟩,⟨⟨Z276,Z6078,Z276,Z276⟩,⟨(R u93 Z1286 93),Z7017,(R u93 Z1286 93),(R u93 Z1286 93)⟩,(R u109 Z2319 109),Z3464⟩,⟨⟨Z488,(R (R Z6346 u64 64) u80 80),Z488,Z488⟩,⟨(R u29 Z1475 29),(R (R Z7312 u40 40) u104 104),(R u29 Z1475 29),(R u29 Z1475 29)⟩,Z2575,Z3794⟩,⟨⟨Z611,Z6560,Z611,Z611⟩,⟨Z1822,(R (R (R Z7544 u40 40) u59 59) u104 104),Z1822,Z1822⟩,Z2784,Z4872⟩⟩,⟨⟨⟨(R u65 Z125 65),Z5445,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u93 Z1082 93),(R (R Z6831 u40 40) u104 104),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z2184,Z7776,Z2184,Z2184⟩,Z3195⟩,⟨⟨Z314,Z6128,Z314,Z314⟩,⟨Z1346,(R (R Z7129 u40 40) u104 104),Z1346,Z1346⟩,(R u109 Z2357 109),Z3506⟩,⟨⟨(R u43 Z522 43),Z6408,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R u93 Z1498 93),Z7379,(R u93 Z1498 93),(R u93 Z1498 93)⟩,(R u113 Z2617 113),Z3861⟩,⟨⟨(R Z750 u47 47),(R Z6598 u64 64),(R Z750 u47 47),(R Z750 u47 47)⟩,⟨Z1860,(R (R Z7609 u40 40) u104 104),Z1860,Z1860⟩,(R (R Z2838 u103 103) u127 127),(R (R Z4968 u32 32) u96 96)⟩⟩,⟨⟨⟨Z172,Z5958,Z172,Z172⟩,⟨(R Z1142 u88 88),(R (R (R Z6861 u40 40) u59 59) u104 104),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u43 Z2247 43),(R (R (R Z7806 u40 40) u59 59) u104 104),(R u43 Z2247 43),(R u43 Z2247 43)⟩,(R (R (R Z3313 u96 96) u124 124) u127 127)⟩,⟨⟨(R Z352 u103 103),Z6194,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R Z1384 u59 59),Z7177,(R Z1384 u59 59),(R Z1384 u59 59)⟩,(R (R Z2487 u80 80) u104 104),Z3639⟩,⟨⟨(R Z564 u107 107),(R (R (R Z6462 u40 40) u88 88) u104 104),(R Z564 u107 107),(R Z564 u107 107)⟩,⟨(R u93 Z1591 93),(R Z7444 u80 80),(R u93 Z1591 93),(R u93 Z1591 93)⟩,(R u113 Z2708 113),Z4734⟩,⟨⟨(R (R Z906 u17 17) u20 20),Z6630,(R (R Z906 u17 17) u20 20),(R (R Z906 u17 17) u20 20)⟩,⟨(R Z1945 u40 40),(R (R (R Z7660 u40 40) u88 88) u104 104),(R Z1945 u40 40),(R Z1945 u40 40)⟩,(R (R Z2891 u88 88) u104 104),(R (R Z5064 u14 14) u78 78)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24546 ok24546)
