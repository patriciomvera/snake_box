import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1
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
private def s27409 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1597584) (lf 57349) (lf 57349)) (node (lf 8486322024707362447522) (lf 94566321848344) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 13490495621) (lf 8855401024664405458996) (lf 13490495621) (lf 13490495621)) (node (lf 15906676909) (lf 17181925456) (lf 15906676909) (lf 15906676909))) (node (node (lf 79791760605869319544422404) (lf 878296496611885096) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 8707709974640019669132) (lf 95667980976156) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 64327403610133) (lf 1144046255204073556) (lf 64327403610133) (lf 64327403610133)) (node (lf 140204310323415) (lf 8707691943194918322190) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 79724190736521) (lf 8322187331) (lf 79724190736521) (lf 79724190736521)) (node (lf 1499191) (lf 8265006123018195828766) (lf 1499191) (lf 1499191)) (node (lf 1810589) (lf 698140415144149006) (lf 1810589) (lf 1810589)) (node (lf 3375389) (lf 17181229094) (lf 3375389) (lf 3375389))) (node (node (lf 237595) (lf 94567664353324) (lf 237595) (lf 237595)) (node (lf 2056363) (lf 6715425585324827770924) (lf 2056363) (lf 2056363)) (node (lf 16443613413) (lf 90170355925028) (lf 16443613413) (lf 16443613413)) (node (lf 3178841) (lf 8707908128071660404772) (lf 3178841) (lf 3178841)))) (node (node (node (lf 1597579) (lf 131952334995480) (lf 1597579) (lf 1597579)) (node (lf 2751766537) (lf 1144013269854748696) (lf 2751766537) (lf 2751766537)) (node (lf 57730333745223) (lf 109963377180726) (lf 57730333745223) (lf 57730333745223)) (node (lf 16040943791) (lf 666607517010395144) (lf 16040943791) (lf 16040943791))) (node (node (lf 1138699) (lf 13087637548) (lf 1138699) (lf 1138699)) (node (lf 1071961176664260750) (lf 864776898684125212) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 135804250415255) (lf 16107143280) (lf 135804250415255) (lf 135804250415255)) (node (lf 14020088513050138345532) (lf 1098959680724058132) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 46731190509587) (lf 131952335093872) (lf 46731190509587) (lf 46731190509587)) (node (lf 135802102669463) (lf 1008893186271871006) (lf 135802102669463) (lf 135802102669463)) (node (lf 1826975) (lf 137998641971220) (lf 1826975) (lf 1826975)) (node (lf 3211559) (lf 655430) (lf 3211559) (lf 3211559))) (node (node (lf 1302559) (lf 1144014370574942262) (lf 1302559) (lf 1302559)) (node (lf 12953559197) (lf 94566322176044) (lf 12953559197) (lf 12953559197)) (node (lf 6912794663) (lf 137999850012710) (lf 6912794663) (lf 6912794663)) (node (lf 3424615) (lf 1062950674377605176) (lf 3424615) (lf 3424615)))) (node (node (node (lf 9463472261) (lf 89620667334684) (lf 9463472261) (lf 9463472261)) (node (lf 128105521160357) (lf 688152) (lf 128105521160357) (lf 128105521160357)) (node (lf 128107668906121) (lf 963875879145603136) (lf 128107668906121) (lf 128107668906121)) (node (lf 132507192107241) (lf 7969732104954111623176) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 11610988683) (lf 12080021539) (lf 11610988683) (lf 11610988683)) (node (lf 92487031301390908245950482) (lf 10469998620) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 53332287234073) (lf 137997836664840) (lf 53332287234073) (lf 53332287234073)) (node (lf 1157564758318907584) (lf 7969822184643240591382) (lf 1157564758318907584) (lf 1157564758318907584))) (node (node (lf 17044108140563) (lf 105562780467224) (lf 17044108140563) (lf 17044108140563)) (node (lf 35737953558553) (lf 8264952085320225423400) (lf 35737953558553) (lf 35737953558553)) (node (lf 942181) (lf 1130534358420930582) (lf 942181) (lf 942181)) (node (lf 3375425) (lf 130856380121176) (lf 3375425) (lf 3375425))) (node (node (lf 417827) (lf 1179772) (lf 417827) (lf 417827)) (node (lf 12953575583) (lf 105564793733166) (lf 12953575583) (lf 12953575583)) (node (lf 132506789404873) (lf 1130531062167699512) (lf 132506789404873) (lf 132506789404873)) (node (lf 3252619) (lf 8560262135479863541828) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1543626759) (lf 89620801552414) (lf 1543626759) (lf 1543626759)) (node (lf 8633859947400709554314) (lf 6198817663272125448220) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1818766) (lf 139650862661696) (lf 1818766) (lf 1818766)) (node (lf 68727329415221) (lf 8707908112678497615880) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 87420906365067) (lf 12885450816) (lf 87420906365067) (lf 87420906365067)) (node (lf 101716973740181) (lf 7084333437505344225310) (lf 101716973740181) (lf 101716973740181)) (node (lf 1810587) (lf 1130494775330652172) (lf 1810587) (lf 1810587)) (node (lf 3211529) (lf 118758262374436) (lf 3211529) (lf 3211529))) (node (node (lf 963870386419851410) (lf 864777999537930270) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 516147) (lf 1080956277062533160) (lf 516147) (lf 516147)) (node (lf 1990819) (lf 15570526312) (lf 1990819) (lf 1990819)) (node (lf 3342663) (lf 747687702794911780) (lf 3342663) (lf 3342663))) (node (node (lf 6641602578041397330052) (lf 1008893184392282136) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1153027620231151800) (lf 819754096549871668) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16040943787) (lf 118757658394694) (lf 16040943787) (lf 16040943787)) (node (lf 3441023) (lf 140751984590928) (lf 3441023) (lf 3441023))))) (node (node (node (node (lf 286739) (lf 139651064135806) (lf 286739) (lf 286739)) (node (lf 1384489) (lf 963865983540641816) (lf 1384489) (lf 1384489)) (node (lf 12027664485213765386246) (lf 123157382692916) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 69826438324271) (lf 1130533264412213352) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 110510650499207) (lf 13087604776) (lf 110510650499207) (lf 110510650499207)) (node (lf 7449468967) (lf 810733700471226396) (lf 7449468967) (lf 7449468967)) (node (lf 1761367) (lf 8855446079352376918102) (lf 1761367) (lf 1761367)) (node (lf 1144050111280365750) (lf 90169885884436) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 9731948684) (lf 1080981571400237142) (lf 9731948684) (lf 9731948684)) (node (lf 65424767508519) (lf 7896107270340352737310) (lf 65424767508519) (lf 65424767508519)) (node (lf 6510338079) (lf 85221681184782) (lf 6510338079) (lf 6510338079)) (node (lf 3522845) (lf 127555697705016) (lf 3522845) (lf 3522845))) (node (node (lf 1302683) (lf 900815592649981998) (lf 1302683) (lf 1302683)) (node (lf 4362575925) (lf 810742499248603180) (lf 4362575925) (lf 4362575925)) (node (lf 16443547813) (lf 1130531060825522212) (lf 16443547813) (lf 16443547813)) (node (lf 3490139) (lf 7969876236634862157862) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1089541) (lf 10939760664) (lf 1089541) (lf 1089541)) (node (lf 57727112224777) (lf 1144014369366392856) (lf 57727112224777) (lf 57727112224777)) (node (lf 57729796874309) (lf 8855401025763917086774) (lf 57729796874309) (lf 57729796874309)) (node (lf 17114718383) (lf 91268592222216) (lf 17114718383) (lf 17114718383))) (node (node (lf 11476770955) (lf 878307492130979886) (lf 11476770955) (lf 11476770955)) (node (lf 4362461229) (lf 963856087936303132) (lf 4362461229) (lf 4362461229)) (node (lf 1108007568621101206) (lf 1130484879457419272) (lf 1108007568621101206) (lf 1108007568621101206)) (node (lf 141304358953199) (lf 90170020102166) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 29139004465157) (lf 17046986878) (lf 29139004465157) (lf 29139004465157)) (node (lf 135802505322663) (lf 10604216350) (lf 135802505322663) (lf 135802505322663)) (node (lf 12986944728738600517712) (lf 1130537656821645332) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3178801) (lf 15972810822) (lf 3178801) (lf 3178801))) (node (node (lf 10551960982613777399822) (lf 105562780958784) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1564735) (lf 1008900882853265452) (lf 1564735) (lf 1564735)) (node (lf 15638257831) (lf 1130531060959739942) (lf 15638257831) (lf 15638257831)) (node (lf 3342697) (lf 1153040264211398712) (lf 3342697) (lf 3342697)))) (node (node (node (lf 10000375941) (lf 10940022812) (lf 10000375941) (lf 10000375941)) (node (lf 1044936279962468516) (lf 14362001432) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 127557845983368) (lf 105561438453824) (lf 127557845983368) (lf 127557845983368)) (node (lf 1153054011731837160) (lf 7969741112153366380552) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 95118293082253) (lf 1144013272338382900) (lf 95118293082253) (lf 95118293082253)) (node (lf 12282388627) (lf 6420223629252828135454) (lf 12282388627) (lf 12282388627)) (node (lf 123159866687688) (lf 1044920334828765192) (lf 123159866687688) (lf 123159866687688)) (node (lf 3187075) (lf 8707836062781040951318) (lf 3187075) (lf 3187075))) (node (node (lf 47830836371475) (lf 1179672) (lf 47830836371475) (lf 47830836371475)) (node (lf 31339638497305) (lf 7379517376979811090472) (lf 31339638497305) (lf 31339638497305)) (node (lf 1925349) (lf 11141341222) (lf 1925349) (lf 1925349)) (node (lf 3522881) (lf 129757942218856) (lf 3522881) (lf 3522881))) (node (node (lf 1466531) (lf 783712100156669976) (lf 1466531) (lf 1466531)) (node (lf 17114325175) (lf 11677630510) (lf 17114325175) (lf 17114325175)) (node (lf 132506789388457) (lf 1130538758749208632) (lf 132506789388457) (lf 132506789388457)) (node (lf 3449251) (lf 118753162035270) (lf 3449251) (lf 3449251)))) (node (node (node (lf 4764917767) (lf 1080953531370700830) (lf 4764917767) (lf 4764917767)) (node (lf 7315234853) (lf 711654508668895260) (lf 7315234853) (lf 7315234853)) (node (lf 62128917192777) (lf 123158724870216) (lf 62128917192777) (lf 62128917192777)) (node (lf 16443654372) (lf 129751768203276) (lf 16443654372) (lf 16443654372))) (node (node (lf 96216999387271) (lf 963880284506996808) (lf 96216999387271) (lf 96216999387271)) (node (lf 134702859493557) (lf 7084360459103108497438) (lf 134702859493557) (lf 134702859493557)) (node (lf 2056403) (lf 85221546967052) (lf 2056403) (lf 2056403)) (node (lf 3178765) (lf 135250937036836) (lf 3178765) (lf 3178765))) (node (node (lf 31337759301653) (lf 774711504548495400) (lf 31337759301653) (lf 31337759301653)) (node (lf 1548467) (lf 117659019165736) (lf 1548467) (lf 1548467)) (node (lf 7047258181) (lf 16846323828) (lf 7047258181) (lf 7047258181)) (node (lf 3178833) (lf 1153012775078117412) (lf 3178833) (lf 3178833))) (node (node (lf 8412526040113556504708) (lf 810740295393411096) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 565315) (lf 8855301945472603127860) (lf 565315) (lf 565315)) (node (lf 68726792478765) (lf 138004547862598) (lf 68726792478765) (lf 68726792478765)) (node (lf 10939924504) (lf 140753058463824) (lf 10939924504) (lf 10939924504))))) (node (node (node (node (lf 1204357) (lf 92369915805720) (lf 1204357) (lf 1204357)) (node (lf 57727112241189) (lf 1144009971319816216) (lf 57727112241189) (lf 57727112241189)) (node (lf 1646665) (lf 9372026952319524274228) (lf 1646665) (lf 1646665)) (node (lf 132507192090799) (lf 1130534364192292972) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 110512261111941) (lf 819749701120606252) (lf 110512261111941) (lf 110512261111941)) (node (lf 131403384971431) (lf 98966515908636) (lf 131403384971431) (lf 131403384971431)) (node (lf 48934106488855) (lf 14362312790) (lf 48934106488855) (lf 48934106488855)) (node (lf 9372058511608756486326) (lf 9932767252) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 82814444134824463330082835) (lf 117660831416406) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 93694038668630720082395158) (lf 10603888670) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 15101321431) (lf 1130534357884059662) (lf 15101321431) (lf 15101321431)) (node (lf 3490079) (lf 13153910852) (lf 3490079) (lf 3490079))) (node (node (lf 10478164998020038606868) (lf 11678122030) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 4094074925) (lf 8265006130714777223212) (lf 4094074925) (lf 4094074925)) (node (lf 7986815079) (lf 1130537657895387172) (lf 7986815079) (lf 7986815079)) (node (lf 3440993) (lf 8560262118987189125158) (lf 3440993) (lf 3440993)))) (node (node (node (lf 4630585349) (lf 139651063988248) (lf 4630585349) (lf 4630585349)) (node (lf 57728185999369) (lf 1080969471201902616) (lf 57728185999369) (lf 57728185999369)) (node (lf 57729259970569) (lf 8855446061760190873654) (lf 57729259970569) (lf 57729259970569)) (node (lf 7584211053) (lf 9127460872) (lf 7584211053) (lf 7584211053))) (node (node (lf 1206980094170578948) (lf 95668451377198) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 7583834159) (lf 85770229153820) (lf 7583834159) (lf 7583834159)) (node (lf 48934106603593) (lf 738675560167014408) (lf 48934106603593) (lf 48934106603593)) (node (lf 9408965512754617893054) (lf 118757322850326) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 99516339626117) (lf 139646433460291) (lf 99516339626117) (lf 99516339626117)) (node (lf 9076653869361651925142) (lf 7084324435803647606824) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1585320401323098192) (lf 747682760361295894) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3424565) (lf 15570108496) (lf 3424565) (lf 3424565))) (node (node (lf 999886538786652302) (lf 13422952520) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 8523358271) (lf 139649520484396) (lf 8523358271) (lf 8523358271)) (node (lf 1108016365787996326) (lf 1130538757541249062) (lf 1108016365787996326) (lf 1108016365787996326)) (node (lf 3211631) (lf 1153052358839484472) (lf 3211631) (lf 3211631)))) (node (node (node (lf 13221666949) (lf 107212853706780) (lf 13221666949) (lf 13221666949)) (node (lf 1044936279962452104) (lf 15033171992) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 15906414733) (lf 117660629778496) (lf 15906414733) (lf 15906414733)) (node (lf 140753663525096) (lf 882780299124572168) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 10537246853) (lf 100066497560630) (lf 10537246853) (lf 10537246853)) (node (lf 64324987412501) (lf 9371702681051725103134) (lf 64324987412501) (lf 64324987412501)) (node (lf 15034163400) (lf 1130537656016338952) (lf 15034163400) (lf 15034163400)) (node (lf 3326211) (lf 1153049058022850582) (lf 3326211) (lf 3326211))) (node (node (lf 100615985488019) (lf 85771571331100) (lf 100615985488019) (lf 100615985488019)) (node (lf 106115288719529) (lf 7896071247040891846696) (lf 106115288719529) (lf 106115288719529)) (node (lf 1925351) (lf 16845930564) (lf 1925351) (lf 1925351)) (node (lf 3227973) (lf 134156257230956) (lf 3227973) (lf 3227973))) (node (node (lf 88255274414894044227608610) (lf 1008892084880637976) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 1581121) (lf 8855446057362144362542) (lf 1581121) (lf 1581121)) (node (lf 1080992019110461608) (lf 138001863278660) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3391869) (lf 140751984590918) (lf 3391869) (lf 3391869)))) (node (node (node (lf 11208302727) (lf 10603749406) (lf 11208302727) (lf 11208302727)) (node (lf 130303739125925) (lf 6641584557038233780252) (lf 130303739125925) (lf 130303739125925)) (node (lf 1513271053890756680) (lf 1080981565829988436) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 2023543) (lf 90169483231246) (lf 2023543) (lf 2023543))) (node (node (lf 11745239183) (lf 13423370312) (lf 11745239183) (lf 11745239183)) (node (lf 103915996881045) (lf 810734802667208734) (lf 103915996881045) (lf 103915996881045)) (node (lf 6510321749) (lf 1044920335097200652) (lf 6510321749) (lf 6510321749)) (node (lf 3162383) (lf 11140644902) (lf 3162383) (lf 3162383))) (node (node (lf 48932092846103) (lf 900812294115098664) (lf 48932092846103) (lf 48932092846103)) (node (lf 1564851) (lf 9371954888128416448552) (lf 1564851) (lf 1564851)) (node (lf 7315693605) (lf 16846340214) (lf 7315693605) (lf 7315693605)) (node (lf 3375445) (lf 8707691955289546227748) (lf 3375445) (lf 3375445))) (node (node (lf 88859811120682653817520134) (lf 11274616856) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1614019) (lf 7896107282434980642868) (lf 1614019) (lf 1614019)) (node (lf 13429788193594314408036) (lf 138005219033158) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 95668451541038) (lf 1153056759033544792) (lf 95668451541038) (lf 95668451541038))))) (node (node (node (node (lf 1335431) (lf 98966985670680) (lf 1335431) (lf 1335431)) (node (lf 31338833174537) (lf 1008905279020367896) (lf 31338833174537) (lf 31338833174537)) (node (lf 40136939708425) (lf 864791189650931766) (lf 40136939708425) (lf 40136939708425)) (node (lf 140203907735727) (lf 1130538762775740532) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 7379454313395251101828) (lf 94568939421740) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 131403384938639) (lf 819740902410338332) (lf 131403384938639) (lf 131403384938639)) (node (lf 103366625961301253300994070) (lf 1080987064193646688) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 2056435) (lf 134150351650836) (lf 2056435) (lf 2056435))) (node (node (lf 14161207443) (lf 15033983072) (lf 14161207443) (lf 14161207443)) (node (lf 105015777091751) (lf 117658348077086) (lf 105015777091751) (lf 105015777091751)) (node (lf 1827031) (lf 1130494775867523092) (lf 1827031) (lf 1827031)) (node (lf 3227941) (lf 129755526299716) (lf 3227941) (lf 3227941))) (node (node (lf 990878240020267148) (lf 12080775220) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 8389107757) (lf 109962706092076) (lf 8389107757) (lf 8389107757)) (node (lf 7449927751) (lf 1130511269750145062) (lf 7449927751) (lf 7449927751)) (node (lf 3195235) (lf 1062950674377523256) (lf 3195235) (lf 3195235)))) (node (node (node (lf 2483200005) (lf 878296495806578716) (lf 2483200005) (lf 2483200005)) (node (lf 101716168335497) (lf 963880277192015896) (lf 101716168335497) (lf 101716168335497)) (node (lf 57730333745161) (lf 12214829110) (lf 57730333745161) (lf 57730333745161)) (node (lf 62129722695761) (lf 130851011411976) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 86321394720907) (lf 864790095440904244) (lf 86321394720907) (lf 86321394720907)) (node (lf 7583834153) (lf 8855446047466539712540) (lf 7583834153) (lf 7583834153)) (node (lf 48934106505241) (lf 1130504670667014152) (lf 48934106505241) (lf 48934106505241)) (node (lf 141303419248833) (lf 7231862349700968775702) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 98966046916740) (lf 94567664025624) (lf 98966046916740) (lf 98966046916740)) (node (lf 1515577) (lf 8264925063722461151272) (lf 1515577) (lf 1515577)) (node (lf 140752589668572) (lf 85222218055702) (lf 140752589668572) (lf 140752589668572)) (node (lf 3359035) (lf 16509747280) (lf 3359035) (lf 3359035))) (node (node (lf 1335331) (lf 139647641436244) (lf 1335331) (lf 1335331)) (node (lf 8523341871) (lf 100067235512366) (lf 8523341871) (lf 8523341871)) (node (lf 108807456308923179341512744) (lf 138001057890360) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3342703) (lf 140750642266180) (lf 3342703) (lf 3342703)))) (node (node (node (lf 1006706695) (lf 774708756708950046) (lf 1006706695) (lf 1006706695)) (node (lf 11611234443) (lf 1144046255204073496) (lf 11611234443) (lf 11611234443)) (node (lf 15839297676) (lf 1008911877969543232) (lf 15839297676) (lf 15839297676)) (node (lf 16577880275) (lf 1044909887320539144) (lf 16577880275) (lf 16577880275))) (node (node (lf 1171471) (lf 100066497888310) (lf 1171471) (lf 1171471)) (node (lf 64324987297813) (lf 8264916051025648255006) (lf 64324987297813) (lf 64324987297813)) (node (lf 104576584825608356753915930) (lf 16845471756) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3449251) (lf 101166076067876) (lf 3449251) (lf 3449251))) (node (node (lf 118208171532423) (lf 756691608480841758) (lf 118208171532423) (lf 118208171532423)) (node (lf 105565532897448) (lf 7896107275837910876200) (lf 105565532897448) (lf 105565532897448)) (node (lf 1990891) (lf 1269840) (lf 1990891) (lf 1990891)) (node (lf 3211591) (lf 17181818990) (lf 3211591) (lf 3211591))) (node (node (lf 95119098552453) (lf 1144000075715018776) (lf 95119098552453) (lf 95119098552453)) (node (lf 141300197744825) (lf 11677958190) (lf 141300197744825) (lf 141300197744825)) (node (lf 7449976939) (lf 1130537660042870852) (lf 7449976939) (lf 7449976939)) (node (lf 3539325) (lf 1062968266563715152) (lf 3539325) (lf 3539325)))) (node (node (node (lf 1122313) (lf 107212987924510) (lf 1122313) (lf 1122313)) (node (lf 846771849111306380) (lf 9371702679952213475356) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 16309182611) (lf 15033172052) (lf 16309182611) (lf 16309182611)) (node (lf 69826975031351) (lf 6125057700878335901710) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 10671480967) (lf 1335380) (lf 10671480967) (lf 10671480967)) (node (lf 9002857885867424759956) (lf 8264961087021922041886) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 6241820701) (lf 1130537656284774412) (lf 6241820701) (lf 6241820701)) (node (lf 3162391) (lf 129753513033766) (lf 3162391) (lf 3162391))) (node (node (lf 48932092846089) (lf 11275468840) (lf 48932092846089) (lf 48932092846089)) (node (lf 1466539) (lf 139649252048936) (lf 1466539) (lf 1466539)) (node (lf 15906709733) (lf 1130494776941264932) (lf 15906709733) (lf 15906709733)) (node (lf 3408215) (lf 972867685371658276) (lf 3408215) (lf 3408215))) (node (node (lf 127005338443943) (lf 864785690750451736) (lf 127005338443943) (lf 127005338443943)) (node (lf 11953868501719538221060) (lf 1080962874132299828) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 15906726061) (lf 138004547862608) (lf 15906726061) (lf 15906726061)) (lf 131952335257712))))) (node (node (node (node (node (lf 90117) (lf 10939924604) (lf 90117) (lf 90117)) (node (lf 8486285992611741450374) (lf 1144008871808172056) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 15369543813) (lf 117659824472116) (lf 15369543813) (lf 15369543813)) (node (lf 1080994218402152620) (lf 1044953871208480856) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 9740205152083657170950) (lf 810740302842593320) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 1062952877763625100) (lf 783712105391308828) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 64327135043605) (lf 1015892) (lf 64327135043605) (lf 64327135043605)) (node (lf 140204310323383) (lf 8707908115977032499214) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 79724123619464) (lf 13087244372) (lf 79724123619464) (lf 79724123619464)) (node (lf 31339772796967) (lf 8855301933377975222302) (lf 31339772796967) (lf 31339772796967)) (node (lf 1826911) (lf 16845488142) (lf 1826911) (lf 1826911)) (node (lf 3391773) (lf 12348604472) (lf 3391773) (lf 3391773))) (node (node (lf 253979) (lf 1080958478233501740) (lf 253979) (lf 253979)) (node (lf 2056347) (lf 7084360466799689891884) (lf 2056347) (lf 2056347)) (node (lf 15906676933) (lf 137999715713060) (lf 15906676933) (lf 15906676933)) (node (lf 3359067) (lf 828753596270444582) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1335443) (lf 1335320) (lf 1335443) (lf 1335443)) (node (lf 7046766629) (lf 1008906378532012056) (lf 7046766629) (lf 7046766629)) (node (lf 48933166964745) (lf 963870381587464246) (lf 48933166964745) (lf 48933166964745)) (node (lf 17114718439) (lf 6124994647185017716744) (lf 17114718439) (lf 17114718439))) (node (node (lf 1006739467) (lf 1144021519279570988) (lf 1006739467) (lf 1006739467)) (node (lf 1071961176664227982) (lf 9371810766343270563868) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1108007568621101266) (lf 17046683772) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 2089087) (lf 1098959680724140052) (lf 2089087) (lf 2089087))) (node (node (lf 29139004497941) (lf 1335420) (lf 29139004497941) (lf 29139004497941)) (node (lf 100617327796375) (lf 9371954882630858309662) (lf 100617327796375) (lf 100617327796375)) (node (lf 17114587295) (lf 85222083919892) (lf 17114587295) (lf 17114587295)) (node (lf 3227943) (lf 14496235590) (lf 3227943) (lf 3227943))) (node (node (lf 10551816850382935736334) (lf 105562780631104) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 12685058221) (lf 1144008871808499756) (lf 12685058221) (lf 12685058221)) (node (lf 108203214782563847118569510) (lf 972868789379727398) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 3178857) (lf 1098979471933440056) (lf 3178857) (lf 3178857)))) (node (node (node (lf 10000343173) (lf 963856087936163868) (lf 10000343173) (lf 10000343173)) (node (lf 128104447385737) (lf 8322187288) (lf 128104447385737) (lf 128104447385737)) (node (lf 127557845983428) (lf 1008911876090396736) (lf 127557845983428) (lf 127557845983428)) (node (lf 141303419363565) (lf 8707601867903835865096) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 86321394720901) (lf 12080930868) (lf 86321394720901) (lf 86321394720901)) (node (lf 12282405043) (lf 139648446742556) (lf 12282405043) (lf 12282405043)) (node (lf 12691760790363645214744) (lf 85221278613512) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 1157564758318907584) (lf 1098960780235767830) (lf 1157564758318907584) (lf 1157564758318907584))) (node (node (lf 30238650343447) (lf 109960827043864) (lf 30238650343447) (lf 30238650343447)) (node (lf 31339772715033) (lf 8855247895680004816936) (lf 31339772715033) (lf 31339772715033)) (node (lf 876647) (lf 1130538756467507222) (lf 876647) (lf 876647)) (node (lf 3408193) (lf 134154915053656) (lf 3408193) (lf 3408193))) (node (node (lf 1351843) (lf 17046831230) (lf 1351843) (lf 1351843)) (node (lf 17114341567) (lf 864786794288775214) (lf 17114341567) (lf 17114341567)) (node (lf 132506789404841) (lf 1130533261190987832) (lf 132506789404841) (lf 132506789404841)) (node (lf 3277175) (lf 8707836088069808390212) (lf 3277175) (lf 3277175)))) (node (node (node (lf 2617368583) (lf 86867056287774) (lf 2617368583) (lf 2617368583)) (node (lf 1417261) (lf 6641539521041959993372) (lf 1417261) (lf 1417261)) (node (lf 1949838) (lf 1144019866925105216) (lf 1949838) (lf 1949838)) (node (lf 68727329300565) (lf 666609716033650700) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 96216999387275) (lf 105561438314560) (lf 96216999387275) (lf 96216999387275)) (node (lf 99517816152213) (lf 8264925058224903012382) (lf 99517816152213) (lf 99517816152213)) (node (lf 1827027) (lf 828747552983023628) (lf 1827027) (lf 1827027)) (node (lf 3227913) (lf 127554355527716) (lf 3227913) (lf 3227913))) (node (node (lf 963870385950048390) (lf 900806796556959774) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1007679) (lf 11274977320) (lf 1007679) (lf 1007679)) (node (lf 8929278100447367282850) (lf 16846225512) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3244363) (lf 7969741127546529169444) (lf 3244363) (lf 3244363))) (node (node (lf 8412526040113757855906) (lf 1080950779503951896) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 140750441922748) (lf 9371765743541136310324) (lf 140750441922748) (lf 140750441922748)) (node (lf 1126030764565946538) (lf 138003205521478) (lf 1126030764565946538) (lf 1126030764565946538)) (node (lf 3506559) (lf 1062977062656868432) (lf 3506559) (lf 3506559))))) (node (node (node (node (lf 77978150488493595035746308) (lf 89620666875928) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 2751782949) (lf 1008901980485435416) (lf 2751782949) (lf 2751782949)) (node (lf 12027736542807803314182) (lf 9371954894725486215220) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 13503521126143666995246) (lf 1130534363923857512) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 110512261111943) (lf 1144006675268616232) (lf 110512261111943) (lf 110512261111943)) (node (lf 7449468943) (lf 7896017197248293535772) (lf 7449468943) (lf 7449468943)) (node (lf 48934106587207) (lf 123159664394326) (lf 48934106587207) (lf 48934106587207)) (node (lf 1144050111280234678) (lf 91269397528596) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 9731948680) (lf 14362632278) (lf 9731948680) (lf 9731948680)) (node (lf 65424767508503) (lf 109961766567966) (lf 65424767508503) (lf 65424767508503)) (node (lf 8523604055) (lf 137998239318030) (lf 8523604055) (lf 8523604055)) (node (lf 3359007) (lf 129754720993336) (lf 3359007) (lf 3359007))) (node (node (lf 1269907) (lf 95667175981102) (lf 1269907) (lf 1269907)) (node (lf 4362575917) (lf 9371756731943835041836) (lf 4362575917) (lf 4362575917)) (node (lf 15369543845) (lf 1130533259848810532) (lf 15369543845) (lf 15369543845)) (node (lf 3318163) (lf 972868784883367974) (lf 3318163) (lf 3318163)))) (node (node (node (lf 872488965) (lf 8322048024) (lf 872488965) (lf 872488965)) (node (lf 3825541129) (lf 105558753935384) (lf 3825541129) (lf 3825541129)) (node (lf 44535120437257) (lf 117659958689846) (lf 44535120437257) (lf 44535120437257)) (node (lf 9372026984762366017710) (lf 101164197019656) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 11476787339) (lf 1008901984982138926) (lf 11476787339) (lf 11476787339)) (node (lf 7583686701) (lf 1008892084881096732) (lf 7583686701) (lf 7583686701)) (node (lf 1108007568553951382) (lf 1130485978969063432) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 9445881521099734106334) (lf 101165136543766) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 46731190509573) (lf 17046683715) (lf 46731190509573) (lf 46731190509573)) (node (lf 135801968320663) (lf 139648580960286) (lf 135801968320663) (lf 135801968320663)) (node (lf 1585320401457348696) (lf 1130538756333289492) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3211569) (lf 16509747270) (lf 3211569) (lf 3211569))) (node (node (lf 86441664369572064459407374) (lf 1144019868133081152) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 4362592311) (lf 9371954890327439704108) (lf 4362592311) (lf 4362592311)) (node (lf 16577847527) (lf 1130533259983028262) (lf 16577847527) (lf 16577847527)) (node (lf 3195245) (lf 8707908139066776682552) (lf 3195245) (lf 3195245)))) (node (node (node (lf 11074117765) (lf 10469531676) (lf 11074117765) (lf 11074117765)) (node (lf 1044928033423917192) (lf 117656066375704) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1044953874296242312) (lf 1144019866924777536) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 132507124990184) (lf 8707610875103090622472) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 10537279629) (lf 864791188308672547) (lf 10537279629) (lf 10537279629)) (node (lf 16308920467) (lf 7084306415907579953182) (lf 16308920467) (lf 16308920467)) (node (lf 15034163414) (lf 1130531058946473992) (lf 15034163414) (lf 15034163414)) (node (lf 3195139) (lf 8781623039076013375510) (lf 3195139) (lf 3195139))) (node (node (lf 47830836371463) (lf 9664692248) (lf 47830836371463) (lf 47830836371463)) (node (lf 35737953443865) (lf 7896026211044618059816) (lf 35737953443865) (lf 35737953443865)) (node (lf 1990885) (lf 16845684774) (lf 1990885) (lf 1990885)) (node (lf 3547567) (lf 130857453863016) (lf 3547567) (lf 3547567))) (node (node (lf 1351717) (lf 810733698323546136) (lf 1351717) (lf 1351717)) (node (lf 12819226783) (lf 95665833803822) (lf 12819226783) (lf 12819226783)) (node (lf 128108474212521) (lf 107762541969476) (lf 128108474212521) (lf 128108474212521)) (node (lf 3187075) (lf 127550328799302) (lf 3187075) (lf 3187075)))) (node (node (node (lf 4765048839) (lf 1080971123556745246) (lf 4765048839) (lf 4765048839)) (node (lf 7315234829) (lf 8855148809891132719132) (lf 7315234829) (lf 7315234829)) (node (lf 1513271053890756680) (lf 131954818023496) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 134706416615604) (lf 134149814779916) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 9731956871) (lf 13422362659) (lf 9731956871) (lf 9731956871)) (node (lf 101716973625493) (lf 810734799982854174) (lf 101716973625493) (lf 101716973625493)) (node (lf 1728667) (lf 137998105100300) (lf 1728667) (lf 1728667)) (node (lf 3195149) (lf 17181212708) (lf 3195149) (lf 3195149))) (node (node (lf 48929945346069) (lf 783718703803252776) (lf 48929945346069) (lf 48929945346069)) (node (lf 1548459) (lf 8855446054063609479208) (lf 1548459) (lf 1548459)) (node (lf 7047258149) (lf 16509747227) (lf 7047258149) (lf 7047258149)) (node (lf 3211601) (lf 828752496087728164) (lf 3211601) (lf 3211601))) (node (node (lf 1368103) (lf 963862685005709336) (lf 1368103) (lf 1368103)) (node (lf 581699) (lf 105565196386356) (lf 581699) (lf 581699)) (node (lf 68727060930661) (lf 130852286480454) (lf 68727060930661) (lf 68727060930661)) (node (lf 107213659177000) (lf 1071986461069115472) (lf 107213659177000) (lf 107213659177000))))) (node (node (node (node (lf 1335429) (lf 94568939094040) (lf 1335429) (lf 1335429)) (node (lf 3825541159) (lf 864790088797028376) (lf 3825541159) (lf 3825541159)) (node (lf 44535120453701) (lf 12080611380) (lf 44535120453701) (lf 44535120453701)) (node (lf 16175194343) (lf 1130537662727225452) (lf 16175194343) (lf 16175194343))) (node (node (lf 110512261177481) (lf 864785697394393132) (lf 110512261177481) (lf 110512261177481)) (node (lf 131403384971407) (lf 9371756723147742019612) (lf 131403384971407) (lf 131403384971407)) (node (lf 65426915254295) (lf 139652339056726) (lf 65426915254295) (lf 65426915254295)) (node (lf 1024123) (lf 118757188632596) (lf 1024123) (lf 1024123))) (node (node (lf 10134659219) (lf 1144031966183538774) (lf 10134659219) (lf 10134659219)) (node (lf 93696104730989123407855638) (lf 86869740781598) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1843423) (lf 1130538755930636302) (lf 1843423) (lf 1843423)) (node (lf 3522847) (lf 13153992772) (lf 3522847) (lf 3522847))) (node (node (lf 10478164998020038606860) (lf 95667176308782) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 4094074909) (lf 105564659515436) (lf 4094074909) (lf 4094074909)) (node (lf 7047274567) (lf 1107975678689460260) (lf 7047274567) (lf 7047274567)) (node (lf 3490145) (lf 1153040263003439142) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1409392645) (lf 878288799225069596) (lf 1409392645) (lf 1409392645)) (node (lf 101716168335525) (lf 12885426200) (lf 101716168335525) (lf 101716168335525)) (node (lf 57730333810761) (lf 123157516910646) (lf 57730333810761) (lf 57730333810761)) (node (lf 62129856913489) (lf 118756383326216) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1206988890263601156) (lf 1144009973803499566) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 4362444841) (lf 1144000075715477532) (lf 4362444841) (lf 4362444841)) (node (lf 48934106603545) (lf 1130493675550572552) (lf 48934106603545) (lf 48934106603545)) (node (lf 141304358904033) (lf 129752439291926) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 810733704834072708) (lf 139651063988348) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 9076626847213796245654) (lf 8264916056523206393896) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 141302345490649) (lf 1130494776001740822) (lf 141302345490649) (lf 141302345490649)) (node (lf 3359031) (lf 15838576720) (lf 3359031) (lf 3359031))) (node (node (lf 999903581552459926) (lf 131951059927124) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 4228309023) (lf 98967723868206) (lf 4228309023) (lf 4228309023)) (node (lf 1908841) (lf 140754334040102) (lf 1908841) (lf 1908841)) (node (lf 3244399) (lf 1153056756886061112) (lf 3244399) (lf 3244399)))) (node (node (node (lf 13221798021) (lf 1144003926019784732) (lf 13221798021) (lf 13221798021)) (node (lf 1400875) (lf 123153624596504) (lf 1400875) (lf 1400875)) (node (lf 15906611341) (lf 963875881695756352) (lf 15906611341) (lf 15906611341)) (node (lf 7986913395) (lf 7969876220142187741192) (lf 7986913395) (lf 7986913395))) (node (node (lf 11610988677) (lf 1080963977066709046) (lf 11610988677) (lf 11610988677)) (node (lf 31339638464533) (lf 6420241643651337650206) (lf 31339638464533) (lf 31339638464533)) (node (lf 778333) (lf 1130538755527983112) (lf 778333) (lf 778333)) (node (lf 3350935) (lf 1153052356557783062) (lf 3350935) (lf 3350935))) (node (node (lf 118208171532435) (lf 10470162460) (lf 118208171532435) (lf 118208171532435)) (node (lf 106115288703145) (lf 8265006128515753967656) (lf 106115288703145) (lf 106115288703145)) (node (lf 1990887) (lf 573467) (lf 1990887) (lf 1990887)) (node (lf 3293509) (lf 135255768875116) (lf 3293509) (lf 3293509))) (node (node (lf 88255274378863047984037892) (lf 1080949679992307736) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 4362592313) (lf 123156980039726) (lf 4362592313) (lf 4362592313)) (node (lf 1049465172316979368) (lf 972885282054144068) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3416479) (lf 1062977062656868422) (lf 3416479) (lf 3416479)))) (node (node (node (lf 10134610055) (lf 13087522846) (lf 10134610055) (lf 10134610055)) (node (lf 103915460010125) (lf 756690504942682140) (lf 103915460010125) (lf 103915460010125)) (node (lf 5839167571) (lf 14362001492) (lf 5839167571) (lf 5839167571)) (node (lf 69826975260759) (lf 101164599672846) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 10671480971) (lf 109964250021960) (lf 10671480971) (lf 10671480971)) (node (lf 134702322458773) (lf 9371756724247253647390) (lf 134702322458773) (lf 134702322458773)) (node (lf 8389402717) (lf 1130531059214909452) (lf 8389402717) (lf 8389402717)) (node (lf 3211535) (lf 11140726822) (lf 3211535) (lf 3211535))) (node (node (lf 31337759285257) (lf 92368641097768) (lf 31337759285257) (lf 31337759285257)) (node (lf 1564843) (lf 131952670539816) (lf 1564843) (lf 1564843)) (node (lf 7852564549) (lf 2097307) (lf 7852564549) (lf 7852564549)) (node (lf 3391829) (lf 9002839860469435924516) (lf 3391829) (lf 3391829))) (node (node (lf 88859811120685952352403462) (lf 92367298560024) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1728707) (lf 109963242962996) (lf 1728707) (lf 1728707)) (node (lf 13429734148749317144620) (lf 138003205521488) (lf 13429734148749317144620) (lf 13429734148749317144620)) (node (lf 107214061830190) (lf 8781713156148537688168) (lf 107214061830190) (lf 107214061830190))))) (node (node (node (node (lf 1597575) (lf 100066497314840) (lf 1597575) (lf 1597575)) (node (lf 57728185999399) (lf 1080962874132037656) (lf 57728185999399) (lf 57728185999399)) (node (lf 48933703852103) (lf 8265006136212335362102) (lf 48933703852103) (lf 48933703852103)) (node (lf 16175194287) (lf 140754334695542) (lf 16175194287) (lf 16175194287))) (node (node (lf 900812293645844612) (lf 963877534184423468) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 855780147877691534) (lf 9371765730346996776988) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 103367511432038939215151126) (lf 15033401440) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2056427) (lf 135249863294996) (lf 2056427) (lf 2056427))) (node (node (lf 7748434236364146507923) (lf 123156242071648) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105015777091735) (lf 9371909846634584522782) (lf 105015777091735) (lf 105015777091735)) (node (lf 17114587351) (lf 1130504671472320532) (lf 17114587351) (lf 17114587351)) (node (lf 3309861) (lf 130855037943876) (lf 3309861) (lf 3309861))) (node (node (lf 990895282651873428) (lf 98965711192116) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 8389107741) (lf 900814491796176940) (lf 8389107741) (lf 8389107741)) (node (lf 7449927719) (lf 91269867552806) (lf 7449927719) (lf 7449927719)) (node (lf 3228003) (lf 1098979471933358136) (lf 3228003) (lf 3228003)))) (node (node (node (lf 4630683653) (lf 783715955829489692) (lf 4630683653) (lf 4630683653)) (node (lf 128105521160359) (lf 13422362648) (lf 128105521160359) (lf 128105521160359)) (node (lf 128107668906181) (lf 139650191573046) (lf 128107668906181) (lf 128107668906181)) (node (lf 7584194665) (lf 134149546344456) (lf 7584194665) (lf 7584194665))) (node (node (lf 95117487743115) (lf 98966985932852) (lf 95117487743115) (lf 95117487743115)) (node (lf 1369155862459154472) (lf 123155772080156) (lf 1369155862459154472) (lf 1369155862459154472)) (node (lf 53332287332425) (lf 882790748243132424) (lf 53332287332425) (lf 53332287332425)) (node (lf 141304291786976) (lf 738672806958759958) (lf 141304291786976) (lf 141304291786976))) (node (node (lf 810733704834072708) (lf 95667175669784) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 35737953558581) (lf 9371729708147047514152) (lf 35737953558581) (lf 35737953558581)) (node (lf 140752589668568) (lf 137998776188950) (lf 140752589668568) (lf 140752589668568)) (node (lf 3391803) (lf 2097232) (lf 3391803) (lf 3391803))) (node (node (lf 303139) (lf 14362476630) (lf 303139) (lf 303139)) (node (lf 8523341855) (lf 9371765740242601426990) (lf 8523341855) (lf 8523341855)) (node (lf 13282128667113555558440) (lf 138001057972280) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3195253) (lf 972885277557784644) (lf 3195253) (lf 3195253)))) (node (node (node (lf 1543577607) (lf 878297595452440606) (lf 1543577607) (lf 1543577607)) (node (lf 15772000427) (lf 1015832) (lf 15772000427) (lf 15772000427)) (node (lf 15839494284) (lf 9371954901322555981888) (lf 15839494284) (lf 15839494284)) (node (lf 9224480056519836713138) (lf 972852292208951304) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 25840603750411) (lf 1144014371850010678) (lf 25840603750411) (lf 25840603750411)) (node (lf 93089501971846011145191444) (lf 8855211861385427648542) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1827037) (lf 738675560435449868) (lf 1827037) (lf 1827037)) (node (lf 3514795) (lf 107763145932836) (lf 3514795) (lf 3514795))) (node (node (lf 118209782210711) (lf 774706006990356510) (lf 118209782210711) (lf 118209782210711)) (node (lf 105565532881064) (lf 8855337967672552390696) (lf 105565532881064) (lf 105565532881064)) (node (lf 1925315) (lf 2056272) (lf 1925315) (lf 1925315)) (node (lf 3227975) (lf 135256305746036) (lf 3227975) (lf 3227975))) (node (node (lf 125905692598437) (lf 756691601501437976) (lf 125905692598437) (lf 125905692598437)) (node (lf 141300197728441) (lf 1144009971320455214) (lf 141300197728441) (lf 141300197728441)) (node (lf 7449960523) (lf 1130538759554515012) (lf 7449960523) (lf 7449960523)) (node (lf 3359103) (lf 1071975465952673872) (lf 3359103) (lf 3359103)))) (node (node (node (lf 9740061028098481635332) (lf 1144003926154002462) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 1062952877763674276) (lf 7379472334386467536924) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 1089988771729391762) (lf 1144037459110920276) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 13798700558169410289718) (lf 6789140487533087719438) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 11745222791) (lf 688195) (lf 11745222791) (lf 11745222791)) (node (lf 9002839869819446395028) (lf 100066161770526) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 8389369885) (lf 1107970729880502284) (lf 8389369885) (lf 8389369885)) (node (lf 3326231) (lf 130853024677926) (lf 3326231) (lf 3326231))) (node (node (lf 10330573011789929414664) (lf 783720902826508332) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 1466523) (lf 1144006672785571880) (lf 1466523) (lf 1466523)) (node (lf 16443580645) (lf 828752501791981604) (lf 16443580645) (lf 16443580645)) (node (lf 3424599) (lf 1044925280483328036) (lf 3424599) (lf 3424599))) (node (node (lf 100616656707719) (lf 1008900880973791256) (lf 100616656707719) (lf 100616656707719)) (node (lf 11953940559313576148996) (lf 12080283700) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16175177957) (lf 138004682096720) (lf 16175177957) (lf 16175177957)) (lf 131954482741360))))) (node (node (node (node (node (lf 286725) (lf 13087408252) (lf 286725) (lf 286725)) (node (lf 8486322021408760414342) (lf 864786790262095896) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1026930679425286276) (lf 963869284625989684) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1957999) (lf 1130533263338471512) (lf 1957999) (lf 1957999))) (node (node (lf 9740205152083657170948) (lf 1008898681950502947) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 1433647) (lf 9371729701549977747484) (lf 1433647) (lf 1433647)) (node (lf 102762089264516544363790356) (lf 17046683732) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 140204310192311) (lf 9003074035555431710734) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 79724123619464) (lf 139648916504660) (lf 79724123619464) (lf 79724123619464)) (node (lf 34638441930791) (lf 105563719991326) (lf 34638441930791) (lf 34638441930791)) (node (lf 6510338135) (lf 738675560569667598) (lf 6510338135) (lf 6510338135)) (node (lf 3440925) (lf 12348686392) (lf 3440925) (lf 3440925))) (node (node (lf 221203) (lf 11543904300) (lf 221203) (lf 221203)) (node (lf 9224227824150015983770) (lf 8855247897879028072492) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 15906676901) (lf 1130522264732368932) (lf 15906676901) (lf 15906676901)) (node (lf 3391835) (lf 8560118003799113007142) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1597587) (lf 548888) (lf 1597587) (lf 1597587)) (node (lf 31338833158153) (lf 12214255640) (lf 31338833158153) (lf 31338833158153)) (node (lf 57729259986953) (lf 12214501430) (lf 57729259986953) (lf 57729259986953)) (node (lf 140203773452463) (lf 675614715594063880) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 5033287691) (lf 810743601377476654) (lf 5033287691) (lf 5033287691)) (node (lf 8781505959233624260750) (lf 109961632350236) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 999917878962176150) (lf 1130480481410842632) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 14093884496544902398014) (lf 9002983966861419020308) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 46731190542357) (lf 1015875) (lf 46731190542357) (lf 46731190542357)) (node (lf 135801968418983) (lf 131951999451166) (lf 135801968418983) (lf 135801968418983)) (node (lf 1843297) (lf 1130533258775068692) (lf 1843297) (lf 1843297)) (node (lf 3309863) (lf 15570108486) (lf 3309863) (lf 3309863))) (node (node (lf 10551960965571011592206) (lf 1080969473349779520) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 12685058205) (lf 117659287601196) (lf 12685058205) (lf 12685058205)) (node (lf 16040927463) (lf 1130522264866586662) (lf 16040927463) (lf 16040927463)) (node (lf 3211625) (lf 1107986671322398776) (lf 3211625) (lf 3211625)))) (node (node (node (lf 11074084997) (lf 1080953531236483100) (lf 11074084997) (lf 11074084997)) (node (lf 128105521160329) (lf 139646433132568) (lf 128105521160329) (lf 128105521160329)) (node (lf 118760746287240) (lf 1080969471202066496) (lf 118760746287240) (lf 118760746287240)) (node (lf 141303419363561) (lf 747672309632122888) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 95117487743109) (lf 12080144436) (lf 95117487743109) (lf 95117487743109)) (node (lf 12148170899) (lf 1144000075715805212) (lf 12148170899) (lf 12148170899)) (node (lf 123709622509769) (lf 137997836746760) (lf 123709622509769) (lf 123709622509769)) (node (lf 141303352131776) (lf 1107967979624726550) (lf 141303352131776) (lf 141303352131776))) (node (node (lf 47830836387863) (lf 9664364568) (lf 47830836387863) (lf 47830836387863)) (node (lf 35737953542185) (lf 98967321215016) (lf 35737953542185) (lf 35737953542185)) (node (lf 106994141370981130044981282) (lf 11007123492) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3440961) (lf 135254426697816) (lf 3440961) (lf 3440961))) (node (node (lf 1368227) (lf 139647641436284) (lf 1368227) (lf 1368227)) (node (lf 12819292335) (lf 109962840309806) (lf 12819292335) (lf 12819292335)) (node (lf 128108608430249) (lf 1130534360702631992) (lf 128108608430249) (lf 128108608430249)) (node (lf 3309943) (lf 8781623064364780814404) (lf 3309943) (lf 3309943)))) (node (node (node (lf 4764852231) (lf 963857187447791646) (lf 4764852231) (lf 4764852231)) (node (lf 59926403964941) (lf 6715326497336932417564) (lf 59926403964941) (lf 59926403964941)) (node (lf 15973728398) (lf 13422461000) (lf 15973728398) (lf 15973728398)) (node (lf 68727329169461) (lf 6051207673089068548108) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 9731956875) (lf 1144019869408149568) (lf 9731956875) (lf 9731956875)) (node (lf 103916265447589) (lf 95668115193886) (lf 103916265447589) (lf 103916265447589)) (node (lf 2056415) (lf 1130504670935449612) (lf 2056415) (lf 2056415)) (node (lf 3293449) (lf 129753378816036) (lf 3293449) (lf 3293449))) (node (node (lf 963870386419851398) (lf 10604380190) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 94905178124558540946620442) (lf 8265105207707556298792) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 7315726437) (lf 15838961772) (lf 7315726437) (lf 7315726437)) (node (lf 3293515) (lf 8560036937906308562980) (lf 3293515) (lf 3293515))) (node (node (lf 8412490009117514285188) (lf 10603446296) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 140750441922744) (lf 864790090139303988) (lf 140750441922744) (lf 140750441922744)) (node (lf 1941613) (lf 127553751547974) (lf 1941613) (lf 1941613)) (node (lf 3539327) (lf 1071984262045827152) (lf 3539327) (lf 3539327))))) (node (node (node (node (lf 1106053) (lf 107212852920344) (lf 1106053) (lf 1106053)) (node (lf 31338833174565) (lf 1080959575597105176) (lf 31338833174565) (lf 31338833174565)) (node (lf 98531217821732469624815622) (lf 131953475846196) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 140203907735787) (lf 1130537662458789992) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 92918464454789) (lf 783720904101576748) (lf 92918464454789) (lf 92918464454789)) (node (lf 25841409253391) (lf 8264952078723155656732) (lf 25841409253391) (lf 25841409253391)) (node (lf 48934106587159) (lf 1008923972597448790) (lf 48934106587159) (lf 48934106587159)) (node (lf 1112522164304265398) (lf 101165002326036) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 9731932296) (lf 14362001475) (lf 9731932296) (lf 9731932296)) (node (lf 65424633258007) (lf 963857187447930910) (lf 65424633258007) (lf 65424633258007)) (node (lf 6376054815) (lf 85221681266702) (lf 6376054815) (lf 6376054815)) (node (lf 3408159) (lf 135252279214136) (lf 3408159) (lf 3408159))) (node (node (lf 1269899) (lf 963865987433283630) (lf 1269899) (lf 1269899)) (node (lf 4362575901) (lf 7084369473998944649260) (lf 4362575901) (lf 4362575901)) (node (lf 1892455) (lf 1071946881670430756) (lf 1892455) (lf 1892455)) (node (lf 3375457) (lf 1044926379995037734) (lf 3375457) (lf 3375457)))) (node (node (node (lf 1409359877) (lf 13087244312) (lf 1409359877) (lf 1409359877)) (node (lf 7046897705) (lf 963875879145439256) (lf 7046897705) (lf 7046897705)) (node (lf 57730333745221) (lf 963870384137617462) (lf 57730333745221) (lf 57730333745221)) (node (lf 1974385) (lf 107761266884616) (lf 1974385) (lf 1974385))) (node (node (lf 765696608578928779) (lf 1080959579020197934) (lf 765696608578928779) (lf 765696608578928779)) (node (lf 4362461225) (lf 1080949679992766492) (lf 4362461225) (lf 4362461225)) (node (lf 1777753) (lf 10402988040) (lf 1777753) (lf 1777753)) (node (lf 9445881521099733975230) (lf 10066903062) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 46732801187861) (lf 17047249022) (lf 46732801187861) (lf 46732801187861)) (node (lf 7010591510958326464662) (lf 1144001175227432990) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1585320401457348688) (lf 16845553686) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3277107) (lf 2097222) (lf 3277107) (lf 3277107))) (node (node (lf 105014031999119) (lf 963880281084444744) (lf 105014031999119) (lf 105014031999119)) (node (lf 4362592303) (lf 131952938975276) (lf 4362592303) (lf 4362592303)) (node (lf 16040911015) (lf 1130534359494672422) (lf 16040911015) (lf 16040911015)) (node (lf 3244397) (lf 9003056044246666379320) (lf 3244397) (lf 3244397)))) (node (node (node (lf 13221601413) (lf 13087506460) (lf 13221601413) (lf 13221601413)) (node (lf 8560118005452542083208) (lf 1144031961552699416) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 1486246156182241290) (lf 8265105220901695832128) (lf 1486246156182241290) (lf 1486246156182241290)) (node (lf 140753663541484) (lf 828737103596027912) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 11611021453) (lf 864791194952532022) (lf 11611021453) (lf 11611021453)) (node (lf 1482805) (lf 8264898036627138740254) (lf 1482805) (lf 1482805)) (node (lf 14564376776) (lf 1130533257969762312) (lf 14564376776) (lf 14564376776)) (node (lf 3219847) (lf 9002983967960930648086) (lf 3219847) (lf 3219847))) (node (node (lf 47832447049751) (lf 139647641436184) (lf 47832447049751) (lf 47832447049751)) (node (lf 106115288719541) (lf 100066832859176) (lf 106115288719541) (lf 106115288719541)) (node (lf 1876163) (lf 16845832248) (lf 1876163) (lf 1876163)) (node (lf 3178821) (lf 135255500439656) (lf 3178821) (lf 3178821))) (node (node (lf 29140078370853) (lf 85767544340504) (lf 29140078370853) (lf 29140078370853)) (node (lf 17114325167) (lf 1144009971320127534) (lf 17114325167) (lf 17114325167)) (node (lf 132506789159081) (lf 138001863196740) (lf 132506789159081) (lf 132506789159081)) (node (lf 3219847) (lf 17180524614) (lf 3219847) (lf 3219847)))) (node (node (node (lf 9597689991) (lf 10603487262) (lf 9597689991) (lf 9597689991)) (node (lf 59926403915789) (lf 86871887822876) (lf 59926403915789) (lf 59926403915789)) (node (lf 184724396580936) (lf 13422788680) (lf 184724396580936) (lf 184724396580936)) (node (lf 16443654324) (lf 135249326424076) (lf 16443654324) (lf 16443654324))) (node (node (lf 96217938927759) (lf 13423108168) (lf 96217938927759) (lf 96217938927759)) (node (lf 134702591025317) (lf 8264952079822667284510) (lf 134702591025317) (lf 134702591025317)) (node (lf 1126021967398977690) (lf 85221547048972) (lf 1126021967398977690) (lf 1126021967398977690)) (node (lf 3244301) (lf 101166210285606) (lf 3244301) (lf 3244301))) (node (node (lf 31337759301641) (lf 819747500822282280) (lf 31337759301641) (lf 31337759301641)) (node (lf 1548443) (lf 123156577386536) (lf 1548443) (lf 1548443)) (node (lf 7852630117) (lf 16510050422) (lf 7852630117) (lf 7852630117)) (node (lf 3244369) (lf 7969822192339821985828) (lf 3244369) (lf 3244369))) (node (node (lf 56628003282983) (lf 1008898681950502936) (lf 56628003282983) (lf 56628003282983)) (node (lf 614467) (lf 864790092823658548) (lf 614467) (lf 614467)) (node (lf 68727060930605) (lf 138004682096710) (lf 68727060930605) (lf 68727060930605)) (node (lf 94568939913260) (lf 1099008059235991632) (lf 94568939913260) (lf 94568939913260))))) (node (node (node (node (lf 1597573) (lf 95668450738200) (lf 1597573) (lf 1597573)) (node (lf 2751782921) (lf 98961684070424) (lf 2751782921) (lf 2751782921)) (node (lf 48933166964805) (lf 139650057355316) (lf 48933166964805) (lf 48933166964805)) (node (lf 132507192058031) (lf 1130537662861443182) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 756683911430455428) (lf 878307491996762156) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 105015105872015) (lf 7896026204447548293148) (lf 105015105872015) (lf 105015105872015)) (node (lf 65426781003799) (lf 1144031961553010774) (lf 65426781003799) (lf 65426781003799)) (node (lf 1040507) (lf 129752305074196) (lf 1040507) (lf 1040507))) (node (node (lf 14161191059) (lf 15033172003) (lf 14161191059) (lf 14161191059)) (node (lf 101717107957927) (lf 1144001175227105310) (lf 101717107957927) (lf 101717107957927)) (node (lf 17114603743) (lf 738675560972320788) (lf 17114603743) (lf 17114603743)) (node (lf 3178789) (lf 118760409858116) (lf 3178789) (lf 3178789))) (node (node (lf 103914386137229) (lf 900818891184865332) (lf 103914386137229) (lf 103914386137229)) (node (lf 8389107765) (lf 900814489111822380) (lf 8389107765) (lf 8389107765)) (node (lf 7047274535) (lf 1130504672680280102) (lf 7047274535) (lf 7047274535)) (node (lf 3514795) (lf 8707908129171172032550) (lf 3514795) (lf 3514795)))) (node (node (node (lf 2483134469) (lf 756694358065217564) (lf 2483134469) (lf 2483134469)) (node (lf 92919941079177) (lf 105561438289944) (lf 92919941079177) (lf 92919941079177)) (node (lf 48933703852041) (lf 9371954895824997842998) (lf 48933703852041) (lf 48933703852041)) (node (lf 7584211049) (lf 127552476479496) (lf 7584211049) (lf 7584211049))) (node (node (lf 1206988891270258698) (lf 1144021519413788718) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 7583670313) (lf 117658213859356) (lf 7583670313) (lf 7583670313)) (node (lf 53332287348809) (lf 747682759421771784) (lf 53332287348809) (lf 53332287348809)) (node (lf 141304358904001) (lf 135249997512726) (lf 141304358904001) (lf 141304358904001))) (node (node (lf 85771907383428) (lf 85771570872344) (lf 85771907383428) (lf 85771907383428)) (node (lf 9076653869361651826838) (lf 9371720700947792756776) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 141302345474265) (lf 1130504671606538262) (lf 141302345474265) (lf 141302345474265)) (node (lf 3408183) (lf 15972810832) (lf 3408183) (lf 3408183))) (node (node (lf 999903581552459918) (lf 1179732) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 8523341879) (lf 7896026214343152943150) (lf 8523341879) (lf 8523341879)) (node (lf 13282160193960349040712) (lf 1130511270958104632) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3285391) (lf 107757508804676) (lf 3285391) (lf 3285391)))) (node (node (node (lf 7231862348606289805445) (lf 1144021518205829148) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 3154485291) (lf 16107044888) (lf 3154485291) (lf 3154485291)) (node (lf 15839494340) (lf 8855446067257749012544) (lf 15839494340) (lf 15839494340)) (node (lf 16577896691) (lf 74772159971336) (lf 16577896691) (lf 16577896691))) (node (node (lf 11611119757) (lf 12215148598) (lf 11611119757) (lf 11611119757)) (node (lf 64325255864357) (lf 7084324430306089467934) (lf 64325255864357) (lf 64325255864357)) (node (lf 761939) (lf 698139315498287116) (lf 761939) (lf 761939)) (node (lf 3375365) (lf 1153056754604359702) (lf 3375365) (lf 3375365))) (node (node (lf 118209782145171) (lf 85771571658780) (lf 118209782145171) (lf 118209782145171)) (node (lf 105565532897460) (lf 105564391079976) (lf 105565532897460) (lf 105565532897460)) (node (lf 1892547) (lf 1269830) (lf 1892547) (lf 1892547)) (node (lf 3342661) (lf 17181802604) (lf 3342661) (lf 3342661))) (node (node (lf 88255274414891845003001860) (lf 10469212184) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 4362575929) (lf 1008901982364893230) (lf 4362575929) (lf 4362575929)) (node (lf 1080992019110232232) (lf 1130522266879852612) (lf 1080992019110232232) (lf 1080992019110232232)) (node (lf 3441021) (lf 1099008059235991622) (lf 3441021) (lf 3441021)))) (node (node (node (lf 11208351879) (lf 89620801880094) (lf 11208351879) (lf 11208351879)) (node (lf 130304812884133) (lf 92369446043676) (lf 130304812884133) (lf 130304812884133)) (node (lf 16309215443) (lf 117656066375764) (lf 16309215443) (lf 16309215443)) (node (lf 69826975162455) (lf 129751902421006) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 11745222795) (lf 1144024269602144328) (lf 11745222795) (lf 11745222795)) (node (lf 6936804533563976614036) (lf 7379517371482252951582) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 6510321693) (lf 1071941932861472780) (lf 6510321693) (lf 6510321693)) (node (lf 3244303) (lf 118758396592166) (lf 3244303) (lf 3244303))) (node (node (lf 48929945329673) (lf 963862688898400296) (lf 48929945329673) (lf 48929945329673)) (node (lf 1564827) (lf 9372026945722454507560) (lf 1564827) (lf 1564827)) (node (lf 7852564517) (lf 2097403) (lf 7852564517) (lf 7852564517)) (node (lf 3424597) (lf 882795691616272420) (lf 3424597) (lf 3424597))) (node (node (lf 100617059377319) (lf 783720896249823256) (lf 100617059377319) (lf 100617059377319)) (node (lf 1613893) (lf 963869282075836468) (lf 1613893) (lf 1613893)) (node (lf 16175177963) (lf 127553751547984) (lf 16175177963) (lf 16175177963)) (node (lf 105564056191040) (lf 9003074085033454960744) (lf 105564056191040) (lf 105564056191040))))) (node (node (node (node (lf 1204363) (lf 105564055535640) (lf 1204363) (lf 1204363)) (node (lf 57727112241161) (lf 12080021528) (lf 57727112241161) (lf 57727112241161)) (node (lf 57729796874311) (lf 105565330604086) (lf 57729796874311) (lf 57729796874311)) (node (lf 17114718443) (lf 630578719991365640) (lf 17114718443) (lf 17114718443))) (node (node (lf 900812294115631238) (lf 1080958479508570156) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 1071961176664260774) (lf 864776895999770652) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 119311441748119) (lf 139653010145376) (lf 119311441748119) (lf 119311441748119)) (node (lf 14020088513050675347516) (lf 17181081620) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 1220629) (lf 16107462768) (lf 1220629) (lf 1220629)) (node (lf 101717107859607) (lf 8855446048566051340318) (lf 101717107859607) (lf 101717107859607)) (node (lf 14967038111) (lf 1130511268542185492) (lf 14967038111) (lf 14967038111)) (node (lf 3326245) (lf 135253084520516) (lf 3326245) (lf 3326245))) (node (node (lf 990895282651873420) (lf 1144013271063314484) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 12953559221) (lf 963864884029325356) (lf 12953559221) (lf 12953559221)) (node (lf 7986798663) (lf 137999849930790) (lf 7986798663) (lf 7986798663)) (node (lf 3260771) (lf 972878680488017976) (lf 3260771) (lf 3260771)))) (node (node (node (lf 4630814725) (lf 878297595318222876) (lf 4630814725) (lf 4630814725)) (node (lf 128104447402121) (lf 123151745450008) (lf 128104447402121) (lf 128104447402121)) (node (lf 119310502109321) (lf 1144014369366966326) (lf 119310502109321) (lf 119310502109321)) (node (lf 7584194641) (lf 135249057988616) (lf 7584194641) (lf 7584194641))) (node (node (lf 9731940491) (lf 963869287243235380) (lf 9731940491) (lf 9731940491)) (node (lf 1369155863667130408) (lf 131951865233436) (lf 1369155863667130408) (lf 1369155863667130408)) (node (lf 53332287332377) (lf 1130511267736879112) (lf 53332287332377) (lf 53332287332377)) (node (lf 141304291786944) (lf 8560027923010472411158) (lf 141304291786944) (lf 141304291786944))) (node (node (lf 98966516703364) (lf 98965710602264) (lf 98966516703364) (lf 98966516703364)) (node (lf 31339772813337) (lf 7379508369780556333096) (lf 31339772813337) (lf 31339772813337)) (node (lf 140752589652184) (lf 972862741730230294) (lf 140752589652184) (lf 140752589652184)) (node (lf 3506491) (lf 127557845188696) (lf 3506491) (lf 3506491))) (node (node (lf 319523) (lf 15033565280) (lf 319523) (lf 319523)) (node (lf 12953575607) (lf 864786791604420654) (lf 12953575607) (lf 12953575607)) (node (lf 13282160193960348811304) (lf 1130522266074546232) (lf 13282160193960348811304) (lf 13282160193960348811304)) (node (lf 3277173) (lf 1098986069003206724) (lf 3277173) (lf 3277173)))) (node (node (node (lf 2617319431) (lf 819744752982736926) (lf 2617319431) (lf 2617319431)) (node (lf 11745452171) (lf 17046683672) (lf 11745452171) (lf 11745452171)) (node (lf 16040845455) (lf 1080969472007602240) (lf 16040845455) (lf 16040845455)) (node (lf 2007157) (lf 1044909887320621064) (lf 2007157) (lf 2007157))) (node (node (lf 1215997189164187654) (lf 1080969474624847936) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 93091568025198314593337364) (lf 94568603549726) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1810643) (lf 1130493675819008012) (lf 1810643) (lf 1810643)) (node (lf 3547567) (lf 11006427172) (lf 3547567) (lf 3547567))) (node (node (lf 819742003734659206) (lf 783713206245113886) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 516157) (lf 109962437656616) (lf 516157) (lf 516157)) (node (lf 1925283) (lf 14496784472) (lf 1925283) (lf 1925283)) (node (lf 3260743) (lf 17181868148) (lf 3260743) (lf 3260743))) (node (node (lf 99517413499013) (lf 819741997224149016) (lf 99517413499013) (lf 99517413499013)) (node (lf 106115624304824) (lf 8855256909476329340980) (lf 106115624304824) (lf 106115624304824)) (node (lf 16040960235) (lf 10402529350) (lf 16040960235) (lf 16040960235)) (node (lf 3383707) (lf 1098997064119550032) (lf 3383707) (lf 3383707)))) (node (node (node (lf 9740205143286557491204) (lf 1144021518340046878) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 1062944631225090188) (lf 7379481341585722294300) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 64327403610181) (lf 16107044948) (lf 64327403610181) (lf 64327403610181)) (node (lf 140204310421719) (lf 738668408912248846) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 11745353871) (lf 1597524) (lf 11745353871) (lf 11745353871)) (node (lf 9002857884217955877012) (lf 9371765731446508404766) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1843421) (lf 1130538755796418572) (lf 1843421) (lf 1843421)) (node (lf 3424537) (lf 134151559610406) (lf 3424537) (lf 3424537))) (node (node (lf 10330573028832560988180) (lf 864785696119324716) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 2056371) (lf 7379481350381815316524) (lf 2056371) (lf 2056371)) (node (lf 15638241477) (lf 1130504672546062372) (lf 15638241477) (lf 15638241477)) (node (lf 3490135) (lf 8560262117887677497380) (lf 3490135) (lf 3490135))) (node (node (lf 100617059360903) (lf 1080958476085461016) (lf 100617059360903) (lf 100617059360903)) (node (lf 97926681115941660810297348) (lf 98964368687156) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 132507057823917) (lf 138005084799056) (lf 132507057823917) (lf 132507057823917)) (lf 1335440))))) (node (node (node (node (node (lf 90119) (lf 139648916652158) (lf 90119) (lf 90119)) (node (lf 8486322024707295297670) (lf 95663149137944) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12027736550504451858498) (lf 9371909858729212428340) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 69826572574767) (lf 1130538760896692312) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 92918464454791) (lf 11275624488) (lf 92918464454791) (lf 92918464454791)) (node (lf 3154436111) (lf 7379508363183486566428) (lf 3154436111) (lf 3154436111)) (node (lf 102762974726248130400632852) (lf 139646433460308) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1144050111280365782) (lf 82473304375316) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 79724123619464) (lf 139646433132611) (lf 79724123619464) (lf 79724123619464)) (node (lf 31339772698647) (lf 864777998195752990) (lf 31339772698647) (lf 31339772698647)) (node (lf 8523620447) (lf 882790748645785614) (lf 8523620447) (lf 8523620447)) (node (lf 3490077) (lf 118759604551736) (lf 3490077) (lf 3490077))) (node (node (lf 1286299) (lf 864786795630952494) (lf 1286299) (lf 1286299)) (node (lf 1548349) (lf 98967589650476) (lf 1548349) (lf 1548349)) (node (lf 16443547845) (lf 1044925283906158628) (lf 16443547845) (lf 16443547845)) (node (lf 3440987) (lf 1153022670817132582) (lf 3440987) (lf 3440987)))) (node (node (node (lf 7158066364012550996100) (lf 1597464) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 57728185999397) (lf 100063880069144) (lf 57728185999397) (lf 57728185999397)) (node (lf 48933703852101) (lf 8265105215404137693238) (lf 48933703852101) (lf 48933703852101)) (node (lf 16040911023) (lf 90169080578056) (lf 16040911023) (lf 16040911023))) (node (node (lf 9597722763) (lf 864786796906020910) (lf 9597722763) (lf 9597722763)) (node (lf 3154485289) (lf 900805695703154716) (lf 3154485289) (lf 3154485289)) (node (lf 1108004270019068054) (lf 1130481580922486792) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 14093884496544365527102) (lf 1153055654958497812) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 46732801155093) (lf 1597564) (lf 46732801155093) (lf 46732801155093)) (node (lf 105015642742935) (lf 1080950780309930014) (lf 105015642742935) (lf 105015642742935)) (node (lf 53332690018385) (lf 1130534358286712852) (lf 53332690018385) (lf 53332690018385)) (node (lf 3326247) (lf 15838576710) (lf 3326247) (lf 3326247))) (node (node (lf 10551960982613777399830) (lf 12886081600) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 12684992669) (lf 123156845821996) (lf 12684992669) (lf 12684992669)) (node (lf 16577798375) (lf 1044926383417786406) (lf 16577798375) (lf 16577798375)) (node (lf 3309929) (lf 140749837041720) (lf 3309929) (lf 3309929)))) (node (node (node (lf 13221568645) (lf 1080971123422527516) (lf 13221568645) (lf 13221568645)) (node (lf 828755251310133384) (lf 1008923970718318616) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 127556839309448) (lf 12885590080) (lf 127556839309448) (lf 127556839309448)) (node (lf 141303419347177) (lf 747672310303211528) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 9731940485) (lf 98966986260532) (lf 9731940485) (lf 9731940485)) (node (lf 16308936883) (lf 6346436652957855711262) (lf 16308936883) (lf 16308936883)) (node (lf 123159866687688) (lf 1130522262853320712) (lf 123159866687688) (lf 123159866687688)) (node (lf 3162371) (lf 140747555340310) (lf 3162371) (lf 3162371))) (node (node (lf 47832447000599) (lf 131951059927064) (lf 47832447000599) (lf 47832447000599)) (node (lf 35737953542169) (lf 9371756729744811786280) (lf 35737953542169) (lf 35737953542169)) (node (lf 1892581) (lf 16845668388) (lf 1892581) (lf 1892581)) (node (lf 3506497) (lf 17181638744) (lf 3506497) (lf 3506497))) (node (node (lf 1400995) (lf 711654505045000216) (lf 1400995) (lf 1400995)) (node (lf 12819292319) (lf 963865983540953134) (lf 12819292319) (lf 12819292319)) (node (lf 132506789388489) (lf 1130537659237564472) (lf 132506789388489) (lf 132506789388489)) (node (lf 3342711) (lf 1153040265016705092) (lf 3342711) (lf 3342711)))) (node (node (node (lf 2617434119) (lf 963877533244899358) (lf 2617434119) (lf 2617434119)) (node (lf 3020201997) (lf 7084261378811794538524) (lf 3020201997) (lf 3020201997)) (node (lf 15973728398) (lf 117661166649416) (lf 15973728398) (lf 15973728398)) (node (lf 13724904574675183108148) (lf 90169349013516) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 87420906365063) (lf 1144021520621748288) (lf 87420906365063) (lf 87420906365063)) (node (lf 103916265447573) (lf 9371729702649489375262) (lf 103916265447573) (lf 103916265447573)) (node (lf 1826971) (lf 882790748511567884) (lf 1826971) (lf 1826971)) (node (lf 3326217) (lf 134151425392676) (lf 3326217) (lf 3326217))) (node (node (lf 13745439023113) (lf 1144001176435408926) (lf 13745439023113) (lf 13745439023113)) (node (lf 1564861) (lf 8855401018067335692328) (lf 1564861) (lf 1564861)) (node (lf 7852597349) (lf 16846274670) (lf 7852597349) (lf 7852597349)) (node (lf 3342667) (lf 8707610890496253411364) (lf 3342667) (lf 3342667))) (node (node (lf 8412526037914533249156) (lf 1144001175226662936) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 140750441906360) (lf 8265006135112823734324) (lf 140750441906360) (lf 140750441906360)) (node (lf 68727060930667) (lf 138004279394374) (lf 68727060930667) (lf 68727060930667)) (node (lf 1335363) (lf 1099005860212703312) (lf 1335363) (lf 1335363))))) (node (node (node (node (lf 1138821) (lf 89620801110040) (lf 1138821) (lf 1138821)) (node (lf 22542605918217) (lf 11677319192) (lf 22542605918217) (lf 22542605918217)) (node (lf 12027736550504384708614) (lf 1080962874937835572) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16175194347) (lf 1130538761970434152) (lf 16175194347) (lf 16175194347))) (node (node (lf 110510650499205) (lf 810742501865848876) (lf 110510650499205) (lf 110510650499205)) (node (lf 96218744414351) (lf 8855247889082935050268) (lf 96218744414351) (lf 96218744414351)) (node (lf 65426915254343) (lf 131955757547606) (lf 65426915254343) (lf 65426915254343)) (node (lf 1144050110474928310) (lf 9932685332) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 1543675923) (lf 14362894422) (lf 1543675923) (lf 1543675923)) (node (lf 65424633159703) (lf 1080950779504394270) (lf 65424633159703) (lf 65424633159703)) (node (lf 8523603999) (lf 1044920335231418382) (lf 8523603999) (lf 8523603999)) (node (lf 3440927) (lf 17181376568) (lf 3440927) (lf 3440927))) (node (node (lf 1286173) (lf 1080959577745129518) (lf 1286173) (lf 1286173)) (node (lf 8389140541) (lf 8264961094718503436332) (lf 8389140541) (lf 8389140541)) (node (lf 7449944167) (lf 1130534359360454692) (lf 7449944167) (lf 7449944167)) (node (lf 3408225) (lf 1107976775717748774) (lf 3408225) (lf 3408225)))) (node (node (node (lf 2483101701) (lf 139648916504600) (lf 2483101701) (lf 2483101701)) (node (lf 7046766601) (lf 1008911876090232856) (lf 7046766601) (lf 7046766601)) (node (lf 48933166948361) (lf 9371909859828724056118) (lf 48933166948361) (lf 48933166948361)) (node (lf 62129856946257) (lf 9127378952) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1155085) (lf 11678277678) (lf 1155085) (lf 1155085)) (node (lf 7583686697) (lf 10469670940) (lf 7583686697) (lf 7583686697)) (node (lf 53332287348821) (lf 16845438984) (lf 53332287348821) (lf 53332287348821)) (node (lf 9445881521099197104318) (lf 10066984982) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 99516339626131) (lf 139648916504700) (lf 99516339626131) (lf 99516339626131)) (node (lf 9076653869361651925158) (lf 6641602578033813061672) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1585320401457315920) (lf 738675561106538518) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3391797) (lf 14496235600) (lf 3391797) (lf 3391797))) (node (node (lf 855771350710796430) (lf 1080973871396290632) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 4362592287) (lf 11543740460) (lf 4362592287) (lf 4362592287)) (node (lf 16577781927) (lf 1130537658029604902) (lf 16577781927) (lf 16577781927)) (node (lf 3309933) (lf 1153051259327840312) (lf 3309933) (lf 3309933)))) (node (node (node (lf 11074183301) (lf 89620667662364) (lf 11074183301) (lf 11074183301)) (node (lf 1044936279962468488) (lf 1080987063388209176) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 14832672909) (lf 8855401031261475225664) (lf 14832672909) (lf 14832672909)) (node (lf 140753663541480) (lf 882780298453483528) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 95118293049477) (lf 900827140072210486) (lf 95118293049477) (lf 95118293049477)) (node (lf 64324987412517) (lf 92369580261406) (lf 64324987412517) (lf 64324987412517)) (node (lf 123159866687688) (lf 1130534357481406472) (lf 123159866687688) (lf 123159866687688)) (node (lf 3227907) (lf 1153040261929697302) (lf 3227907) (lf 3227907))) (node (node (lf 84023517546404981246148614) (lf 810733704497758236) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 101717107974313) (lf 819747499480105000) (lf 101717107974313) (lf 101717107974313)) (node (lf 1876131) (lf 13154607172) (lf 1876131) (lf 1876131)) (node (lf 3195205) (lf 17181769832) (lf 3195205) (lf 3195205))) (node (node (lf 88253503491431971867082756) (lf 963856087935844376) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 17114325151) (lf 117659421818926) (lf 17114325151) (lf 17114325151)) (node (lf 1080992019110461640) (lf 107762542051396) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3375485) (lf 1044953867785797702) (lf 3375485) (lf 3375485)))) (node (node (node (lf 10134560903) (lf 10940039198) (lf 10134560903) (lf 10134560903)) (node (lf 95119232770189) (lf 711654511353249820) (lf 95119232770189) (lf 95119232770189)) (node (lf 184725470322760) (lf 139651399532616) (lf 184725470322760) (lf 184725470322760)) (node (lf 16443539636) (lf 972854491232206860) (lf 16443539636) (lf 16443539636))) (node (node (lf 10671497359) (lf 13422362691) (lf 10671497359) (lf 10671497359)) (node (lf 134702591025301) (lf 98966650126366) (lf 134702591025301) (lf 134702591025301)) (node (lf 1810525) (lf 972862741059141644) (lf 1810525) (lf 1810525)) (node (lf 3326221) (lf 107763280150566) (lf 3326221) (lf 3326221))) (node (node (lf 48929945346057) (lf 864783497096069160) (lf 48929945346057) (lf 48929945346057)) (node (lf 2056381) (lf 1008898683830009896) (lf 2056381) (lf 2056381)) (node (lf 7315693637) (lf 16509788278) (lf 7315693637) (lf 7315693637)) (node (lf 3342673) (lf 8560118002699601379364) (lf 3342673) (lf 3342673))) (node (node (lf 88859811084653856798556166) (lf 1080956277062172696) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 680003) (lf 9371810779537410097204) (lf 680003) (lf 680003)) (node (lf 68726792429613) (lf 138005084799046) (lf 68726792429613) (lf 68726792429613)) (node (lf 107213927612460) (lf 1153055659521900632) (lf 107213927612460) (lf 107213927612460))))) (node (node (node (node (lf 1204359) (lf 98959536447512) (lf 1204359) (lf 1204359)) (node (lf 7046766631) (lf 963869282075574296) (lf 7046766631) (lf 7046766631)) (node (lf 57729259987013) (lf 1144013269855338548) (lf 57729259987013) (lf 57729259987013)) (node (lf 17114734831) (lf 1130538762373087342) (lf 17114734831) (lf 17114734831))) (node (node (lf 900799099506311300) (lf 900814494413422636) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 131404458746023) (lf 100066027552796) (lf 131404458746023) (lf 131404458746023)) (node (lf 65426780905495) (lf 131956428636256) (lf 65426780905495) (lf 65426780905495)) (node (lf 2089211) (lf 130851816718356) (lf 2089211) (lf 2089211))) (node (node (lf 12013723795) (lf 15033172035) (lf 12013723795) (lf 12013723795)) (node (lf 101717107957911) (lf 8265105202209998159902) (lf 101717107957911) (lf 101717107957911)) (node (lf 15101321375) (lf 1130493676355878932) (lf 15101321375) (lf 15101321375)) (node (lf 3195173) (lf 127556503011396) (lf 3195173) (lf 3195173))) (node (node (lf 846763051944411276) (lf 98965710864436) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 4094009373) (lf 7896107278036934131756) (lf 4094009373) (lf 4094009373)) (node (lf 7986864231) (lf 882796796832153638) (lf 7986864231) (lf 7986864231)) (node (lf 3539297) (lf 7969876246530466807864) (lf 3539297) (lf 3539297)))) (node (node (node (lf 4630618117) (lf 774708756574732316) (lf 4630618117) (lf 4630618117)) (node (lf 128104447402149) (lf 1144019866924613656) (lf 128104447402149) (lf 128104447402149)) (node (lf 57729796874249) (lf 131953610063926) (lf 57729796874249) (lf 57729796874249)) (node (lf 7584211025) (lf 129751499767816) (lf 7584211025) (lf 7584211025))) (node (node (lf 1206988891270258692) (lf 819754099167117364) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 7583834157) (lf 963856090486456348) (lf 7583834157) (lf 7583834157)) (node (lf 53332287348761) (lf 1130494775062216712) (lf 53332287348761) (lf 53332287348761)) (node (lf 141304358772929) (lf 17181098006) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 98966516703378) (lf 92368640737304) (lf 98966516703378) (lf 98966516703378)) (node (lf 9076653868811560468630) (lf 7084333443002902364200) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 123709958095064) (lf 1130511268676403222) (lf 123709958095064) (lf 123709958095064)) (node (lf 3424567) (lf 16375513168) (lf 3424567) (lf 3424567))) (node (node (lf 8191210140077751713934) (lf 9664692308) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 4228243487) (lf 8264961095818015064110) (lf 4228243487) (lf 4228243487)) (node (lf 13282160193960349040680) (lf 101165472202808) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3309935) (lf 972885277557702724) (lf 3309935) (lf 3309935)))) (node (node (node (lf 1105927) (lf 756694358199435294) (lf 1105927) (lf 1105927)) (node (lf 11745468587) (lf 131949717749784) (lf 11745468587) (lf 11745468587)) (node (lf 14765555852) (lf 123158187999296) (lf 14765555852) (lf 14765555852)) (node (lf 16443662547) (lf 972852292208869384) (lf 16443662547) (lf 16443662547))) (node (node (lf 6346382602072256233604) (lf 13087719478) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 64325255864341) (lf 774706002963824670) (lf 64325255864341) (lf 64325255864341)) (node (lf 778323) (lf 1130484879725854732) (lf 778323) (lf 778323)) (node (lf 3416479) (lf 91270471270436) (lf 3416479) (lf 3416479))) (node (node (lf 100615985488007) (lf 1144000076923781148) (lf 100615985488007) (lf 100615985488007)) (node (lf 101717040857256) (lf 9371810772940340330536) (lf 101717040857256) (lf 101717040857256)) (node (lf 1892515) (lf 2056262) (lf 1892515) (lf 1892515)) (node (lf 3162439) (lf 135255903092846) (lf 3162439) (lf 3162439))) (node (node (lf 99517413531813) (lf 85770228695064) (lf 99517413531813) (lf 99517413531813)) (node (lf 1441187619047702584) (lf 131953073193006) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1080992018976014504) (lf 1044942876092203076) (lf 1080992018976014504) (lf 1080992018976014504)) (node (lf 3506557) (lf 1044953867785797712) (lf 3506557) (lf 3506557)))) (node (node (node (lf 11208417415) (lf 86869740642334) (lf 11208417415) (lf 11208417415)) (node (lf 130303739076749) (lf 756690507627036700) (lf 130303739076749) (lf 130303739076749)) (node (lf 14430134419) (lf 1144031961552699476) (lf 14430134419) (lf 14430134419)) (node (lf 69826975162423) (lf 135249460641806) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 96217938911367) (lf 131952334995540) (lf 96217938911367) (lf 96217938911367)) (node (lf 9002857885867424759972) (lf 819741999237611550) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 8389369941) (lf 1130534357749841932) (lf 8389369941) (lf 8389369941)) (node (lf 3490067) (lf 127554489745446) (lf 3490067) (lf 3490067))) (node (node (lf 48932092846101) (lf 1080956279210246184) (lf 48932092846101) (lf 48932092846101)) (node (lf 2056383) (lf 11275305000) (lf 2056383) (lf 2056383)) (node (lf 6778560549) (lf 747687708499165220) (lf 6778560549) (lf 6778560549)) (node (lf 3359063) (lf 7969876235535350530084) (lf 3359063) (lf 3359063))) (node (node (lf 96218610196615) (lf 810742494416699416) (lf 96218610196615) (lf 96218610196615)) (node (lf 11953940565910847266882) (lf 1008905279020630068) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 132507057873069) (lf 138004279394384) (lf 132507057873069) (lf 132507057873069)) (node (lf 117660831580246) (lf 9003083094431732973676) (lf 117660831580246) (lf 117660831580246))))) (node (node (node (node (lf 1335435) (lf 10939432984) (lf 1335435) (lf 1335435)) (node (lf 3825541157) (lf 98964368424984) (lf 3825541157) (lf 3825541157)) (node (lf 44535120453641) (lf 7896107283534492270646) (lf 44535120453641) (lf 44535120453641)) (node (lf 140203773485231) (lf 81372987424776) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 900812294115631236) (lf 11544059948) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 1071952929991475342) (lf 105563585773596) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 122610110881943) (lf 1144037459111149664) (lf 122610110881943) (lf 122610110881943)) (node (lf 14020088513050675216444) (lf 9002893894868871446548) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 29139004465171) (lf 16107724912) (lf 29139004465171) (lf 29139004465171)) (node (lf 135802102669479) (lf 123155906297886) (lf 135802102669479) (lf 135802102669479)) (node (lf 2089183) (lf 85222083837972) (lf 2089183) (lf 2089183)) (node (lf 3162407) (lf 17181474884) (lf 3162407) (lf 3162407))) (node (node (lf 8117414155484147122316) (lf 12214992950) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12953559213) (lf 11543412780) (lf 12953559213) (lf 12953559213)) (node (lf 7986798631) (lf 91269867634726) (lf 7986798631) (lf 7986798631)) (node (lf 3309923) (lf 1044936275599687736) (lf 3309923) (lf 3309923)))) (node (node (node (lf 78582687194285503361908741) (lf 810737553593761820) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 101716168319113) (lf 131948912214040) (lf 101716168319113) (lf 101716168319113)) (node (lf 128106595131529) (lf 109964048269376) (lf 128106595131529) (lf 128106595131529)) (node (lf 7584161873) (lf 17180983304) (lf 7584161873) (lf 7584161873))) (node (node (lf 10537246859) (lf 1080962877555081268) (lf 10537246859) (lf 10537246859)) (node (lf 3691421747) (lf 1080949680798302236) (lf 3691421747) (lf 3691421747)) (node (lf 48933972287513) (lf 85221278531592) (lf 48933972287513) (lf 48933972287513)) (node (lf 141304291655872) (lf 747680006213517334) (lf 141304291655872) (lf 141304291655872))) (node (node (lf 1237015) (lf 100065222246424) (lf 1237015) (lf 1237015)) (node (lf 35737953558569) (lf 810740297540993064) (lf 35737953558569) (lf 35737953558569)) (node (lf 843877) (lf 1130533258909286422) (lf 843877) (lf 843877)) (node (lf 3350935) (lf 129756868477016) (lf 3350935) (lf 3350935))) (node (node (lf 352291) (lf 16107307120) (lf 352291) (lf 352291)) (node (lf 12953575599) (lf 8265006131814288850990) (lf 12953575599) (lf 12953575599)) (node (lf 13282160193960214593576) (lf 1044936279022436408) (lf 13282160193960214593576) (lf 13282160193960214593576)) (node (lf 3211639) (lf 140750642348100) (lf 3211639) (lf 3211639)))) (node (node (node (lf 4764803079) (lf 864780749256523806) (lf 4764803079) (lf 4764803079)) (node (lf 15772016811) (lf 139646433460248) (lf 15772016811) (lf 15772016811)) (node (lf 1949918) (lf 12885917760) (lf 1949918) (lf 1949918)) (node (lf 68727329415253) (lf 8560262102494514708488) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 1215997190170861574) (lf 12886237248) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 101716973740197) (lf 6715398556030482104350) (lf 101716973740197) (lf 101716973740197)) (node (lf 2056413) (lf 747682759690207244) (lf 2056413) (lf 2056413)) (node (lf 3178761) (lf 11006509092) (lf 3178761) (lf 3178761))) (node (node (lf 963857191810515078) (lf 810734804009386014) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 499763) (lf 963862685006069800) (lf 499763) (lf 499763)) (node (lf 1990851) (lf 16846094424) (lf 1990851) (lf 1990851)) (node (lf 3293511) (lf 6789149506826970382372) (lf 3293511) (lf 3293511))) (node (node (lf 125906229502117) (lf 900806791724777496) (lf 125906229502117) (lf 125906229502117)) (node (lf 1153027620231151800) (lf 100067638165556) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 15906726059) (lf 16844980294) (lf 15906726059) (lf 15906726059)) (node (lf 3408255) (lf 1108004263508508752) (lf 3408255) (lf 3408255)))) (node (node (node (lf 9740205152082650513412) (lf 774711505823563816) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 1062952877763674252) (lf 783712102706954268) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 48933972254741) (lf 131949717749844) (lf 48933972254741) (lf 48933972254741)) (node (lf 140204310421687) (lf 8560027918612425900046) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 6420178585566483398790) (lf 10939760724) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 9002857885867424645268) (lf 864777995511398430) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 15101304989) (lf 140747891376140) (lf 15101304989) (lf 15101304989)) (node (lf 3490073) (lf 135251071254566) (lf 3490073) (lf 3490073))) (node (node (lf 10330573028832560971784) (lf 900814493138354220) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 1400987) (lf 8264925065921484406828) (lf 1400987) (lf 1400987)) (node (lf 15638241445) (lf 882795697320525860) (lf 15638241445) (lf 15638241445)) (node (lf 3539287) (lf 1153040262869221412) (lf 3539287) (lf 3539287))) (node (node (lf 6715398561535624495238) (lf 11543085080) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 15369576645) (lf 1144013269855010868) (lf 15369576645) (lf 15369576645)) (node (lf 16175177901) (lf 138005219033168) (lf 16175177901) (lf 16175177901)) (lf 1179715))))))
set_option maxRecDepth 524288 in
private def p27409 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x452e8a5875ea2e7113c27651718b32102a194c05f22ad0c961928329070945be29f90c4a2db1f343cc85448f8b1e2c3e2516b838a0812874c57d0ba5167e0de805d010b167c8744083810600040425169863e08128afc3f122bd459e2d090c4a2cb03c408550cd8e061c323a7d0cd0e9d458e0ca813aa2bf01448af5161837a16840f8508b8b52422a8afc43b0809457614381eea2b71b9c8acc73f0ec243828abc3eb0b3a123c2065155879e454e29186cca2a3125c329867aa29f1e9c2dd514da0a61d62254c4a90e4d452e3c58724a2931b243a651478b561aa487991458ab218aa24fc49f093b127427651438b76450685987a2a27f0a240f7513d8c061564334513b87d215cc23e83fc89531cfc3b0840a894f129c27184a8a273161c85d500f87e2403a89bc30f225144d62ce8497081944ce88b805f0f4e0204372c78b0dc90cd6037809a86670ccc1b88334a13f06ec84f5129837a44a2898c1bd0612086c0f890c90b791c8e39186f58f821bd2897c011001a0572896c00d02bd44ae0de821903de436404051298b2a019c0f842ff848a110404e42fb85fe0da417d51278a32128a892c5130a71448e28f86170d5541761e6905c970705945f68399170505961c7838907162e220b0c165002e0582890c3451e0d447e7ae8eeb05b23a7288ece1f1c760b64713511b8386012c0f04f07943a0d2c5f54eab9d563a4c78381691d613aae7558e8d02e23a1a755c17702d63aaa337c113026519b6337854b0cd9446600e80bf2025445e2c985baa22b162c0f45113814e035a888c0f3004d443e302845e840f0f1c1e58206a21b0f14196510b8226057a2a4c5490c5544262728460a20f062484d81b28f531cfc3d451058b2a01ac2dd91038d921e8a880c113027143fe05380fe8d1f1a5c35f468b8d16154c34750238312408c27650fd8b5e081a87dc4fd214543e61df9060a1ef136c22f453d8a26117a0d9c521036514ee29e84db0a7543d618987e10e6f1f2439b50f38b561aa434441b5879606d2878c6890d0e0cac252419d830e0672877c5170a6d1eee3e687baa1db071c12c8026a18b017c86250eb9ffa04ca874c30903e1439e1df83dca1cb1b7c364c6c90eae102a871c0190ac543862d0840b87d6102a86fc3eb00d610323dec7b50f7943761618384a1b707142d68562a1b31d2436f50d7887e173a86ac51308c1434e11c85ad00e2080a868c06d2139433e03f87178e2e43363e686e0a19716e40f790c98e921e8a394c7cb0e51431e8598768a18b0fac20590c380fe43063ab87cb0dbd42fe21b841d198142f66e382d31a511dd63e48774a1770fc421e8047080942e632c84eca16f149436247d18b4a174236bc7d10dae1e3c29550b5871a0f5a1fdc3e907f5101e1f58406a1671f2c3ab50b1a1623bdc1058ee2a163088c10b8ed6a15f138422b50ad800e02ca0e9c1bb03a51a76349869ca15701b423050a98b4a173a850c6992141429e1f4856908520fea852c6ed0e31428e2898536a143195c276509f85a615ac01c81d4a13b095c05580fea137044c09a50998a460f3c35750978d2e146c34286aca12b060c1d98143034d424e3c987950e8d1b360c481b287cf0f0c357413d830214ac2408190826f04dc008813c87cb070c022858905da08fc0f3409f87ce0d9c1f2409d813e003404e46cb8dc2002c36686caa12314b4353908f8fb61e3237ec7c90df942361e686b0a117071418e823b0409422631a858f0b79421e2b581d2a10b07d4610508381560a3c07f50818af6174283fc2c3065d41f63e587a2a0f7044c0b146b18d2e1ac283cc05f1e4141de1f881c300a6009a83ac5bb20e61e923a9c78b0ea541ce3e68716a0e31954346477d82261c7602782f302711b4e369871c815b0634056470b8efa1c2a831d0630e1541be30282a0a0db1a5c10385ad0b5e1ac2835c5af040941a60e28206a0cf045c0ae506582260572831c7dd0f19418612b82a0a0bf413c29641b58a42062407e81b4a09b061c826505d8d2e147c31486aea0b70e841f150598ea21bb63e086ec8f5b1f043d650578caa19a282ac4fd08ad414e3e6874e8eef1f743bb50518e061e3a827d0070f1d1df63ee87ce8ef71e543be46d98db21dea826c50107420672825c7530f161c6a824c39f135d1c1e2808706a08f1d3c3e687a4a08b0ac44c450438bba180a398c7310f921f52820c257053940fe2d385ce8baf095c30081db04f517562ea85470bad40f636d87d6a07702bc2f289aea07316ac344503787762bd280ec397203940d63ed87cea0670e7c1ee5031866e0de4152502f81a20672816c1c703920e124d7c25704fd25fe4bf89aea0231a4c808502ba02a0f5a814c7430e071f4c381502783ae40961d18278a04704640d9472f8fa61cba810c3f309d9407e239849a8503034c0ee8280a03b13ec2f686a0a0370b0c80cc25707460e1280bc18109f606424bfc2b712fd40568038742a02706740cc83a50271404627d869ea01f161c202500d8e2a1d263e5871e8dbb1b743a4500b8226009a804c1890369401e3e987d0a00b1d04801c7dd0e1540063f187118f2a1c423edc7dd0fb53ffe057827e9ffb0d4c7fdc39d07b93fe61d1827a8e0f061c06a83a703391b6e36d87068337061c0cd4531830213d41c681908a5f060c28483af034d134e29884d30a5d) (q (ReplayFast.packedGroup 6 0x14840d847d3a31e0fea391c06f0fb911c6037847100221f72238c06f013611c48ae8edf041208f41228f5f1cf63dac031913108363db42308513099d11c68ae8edf0fa60cd489a8471047239ec7b790871ed511c61048edf099e14942388e7f1cfa39e431f91b521c111c639184710ed21d248598f611ef643847b24f61a05e3d848e091a4a05f018c143859503dd1c8e836863f1eca1684391902f22b147362b485b8a26b44d476f47d3a2ba01bc3e9809aa397164c31f840b236b431c23847d39dbe1f4c1048ed9047246d2391c063050e07bc39180dea393452c8b0515d80de026c104913322ba08f48dace711dba3b5c8cfc0652261448689090e0a2bb44cc76f915d231339c47718edd210f01942c9863f210d4576899806f22b945d631f863d1f01457677087dd02263a240bb8a3aa2671334899514589c6118289acee3083a3b72899cedf1dc2106c76e40b98172009a898d0e10b420a1c890512b8d72027a7bcc51720111f4e3e98f79083a3df2890c7610e4e07ba878c6450ba9434e11682131ec9432e28984649eef16b41014f759eea3de42098f769eeb109c20d8f74a10f102c3ad876708e21494267506d8c7e3dea817c1a1203b0c040b050138a420f3c80447dd82be058c1e3852120111f4e219841b1ef50b9e0b582e6827b13d409e47cd8b5e43c23e5c07721a51f262ca91308f87017489547c1884a44ca3dac18720251e862ca90ca8eaf15943ab479f8b2a46d23cec5ab22891e6e03591888f2b071483647938c62467a3c5c05d22b91e2603591748f0f0fac89a478587a244820ddc1bb210d06460c081908347060c0d141a9830606a23c1c501205d07460dd81d0839f06ec0e741d5837607520c9c18103250fde1f483f687f30fa41fc41ab830606aa0d3c183034d06960c181a483e706f40f9440d87d610320f7c1bd03dd1a9634a86a48e971a4c80e469f8d261a7a207c3eb081d1a8634986a08d4f1a5435347138e961c4a384c74b0e111cee3ca873a82231e54088473f8f2a1e4a37fc7950dfd1b4639f86d08ddf1cfc37746e78e7e1b9a36ac78b0da91d7e3c5875e8b471f242d1472d8fa61cb2367c7d30d9d1cf63ee873c8e671f7439942c18f6a0b023b6c7b50f851bde3e086f68ecf1f043b646eb8f9a1baa363c7cb0d8d168e3d085a28a8b1e7c2a247658f3a15123b1c79b0a8913663c384d88e7b1e0c26c473b8f121362396c78509b111363b3844c8def1d8c22646d58eca11321b2c73d06c91b3e39d836485831cb416041118dee044201fc6d5007d002e367800a8d8f1b1c00546d18da2002a89ec5812279471e2ac8602a2e301948b851c589fe43ba8b0c06b22c10ca62118328840f0714103511583864452891c6972245438603590e0a13f089c84f51c3877e40ca1f3c69707cd420e03a90828237062c08d465b8d32196a130c1c704c11aae34b86aa8d5b1a5c35646af8d2e1aba101c1c5040508060e28200832f061c0cb4199830e06620cfc187033d07a60e181e883cf070c0f341e38386078a0f2c1c303c907fe0e281fe8bc71a6c2f1447b87e611ea0f0c1c303c106c60c481b0836f06240db41af831206ba808c39b202141ae03b906a8f8f147c3e3508b80ee422a84bc3c9212d426634b9098a38301940358e78a37f0de41b9832ea37b009c2aa8202a1a707140b080ed03fd0a0e070802683e316540de91b303e109f613e836b0505432e10b90caa0fb03c4084501b89b6118238fc5930e3e41f488b47c58f8a1d7a14bc3c52035081611c8071038a434c2d68291052e08128ddc2cd02711e66038823922d11c9e39f87268eaf08b43cc471f837a0fac38f875703e21034180848902c508161028315862a0e128dcc51908c1469e2d591a6a19706f414486352195432686485b88953164c25451b78b26440a8dac21b010a46ce86485baa0d70714195906aa36345042dc51af838a0c7c2d78200a35b148422f51198a0244628b4c1c522d11dce3e98772a3430fac8d05145a28a1a1a1fec3e907f946ae2b385baa35306f40f850e58b2643928d3c6a90d0d43f603b81c5065643f28d2c5930815468e0168175010103d607a8026a3431244206513f837a44fa8b4c5af22d1411e82391168f531b9c3d485b8a1231ea437347c78c5242323ccc63b0b711bee2839090829f12ec52040098b2e176433d87bf0f8e1f3439f87990df61514004814e8f571f343d546f18f961bc23d9c7c10f65467e135856f22f5466e2d0806b037a0a248cd42bd837a0af28cec0430135466e2ec81ef0f73182c393873f0f71457e2be915ea3331acc8cbc5150a711ce63ee873906c946561e186b507c5464e1d182fca2bb06f410a915ca323035409a5189892246228c7c53f08154636373873f0ec210261f58408a3130fac10c85a123120c1c8b0518b8086025a3c0c3c31ff9130e3ab87cb0f02130a8acc06b22b245828bec06b22f945668ac8726a0e3169c838440587e210128c4d14b0819461e205918581ba1bd43ad51838af61ca62d385d0857b07bc15e87290e3d46062d0806b095145fe1de832d06d20f72874c5a9047a1be621f90e885cf00ec23f810f07fa053c3a687cb0df10b8617382e1070945f68ab914b0109456e8ad8080810b06f4042517b8bb217ca8bcc4890d1506ce0d990fea2ef15542ab8026a2eb0fac187913522c2) (ReplayFast.packedGroup 6 0x1cc416e527785fa49d61bc827aa4e70dcc13d527187861adc1f1526f877e0f8a936c4ff1ef549ae33c86a4a4d303b47bc526781da0a82932c5a904011dee3bd87e2a4c703240ce4ffb877a0d347fd41e1809e0782930c13f0ce20cc292fc1f5053539162bf81e29c4b13fc0ce4e239d7e389403580691c45389675f8e4500ce389275fc05b00ba017c75f525d80ba108c2d0808121821032903c577240d496e2bf9259808a0792902c173240a1c5c041513b807a4874825913aa01701cc8055257822641da92ad0cf240d494e3728082a4a307a406a8136a49f01d48c4524d805e433c91c524b8b2a15ac924c63f0b71491e2bf85d0a48b012c0864c1f8906307a898c489060244c28aec07522b9458e2ca85ba827701248b1813b205a02e28f4c02d085e47a2921c2d3039d48ae2c5922aa4831c9420886e500fd488e0279222a36315dc8d8523f8a3a40228b1c04922c519be03b831d22d50bc602782f103c20e9c337523d809e162417981e6a47718fc2de52398ad6481a91bc07f23db1b948f652358e860f5a3d4c593084a00bc2b587a88bc3178413052338c5a16f2918c56b0b1e18d48f89206a45f016403f522d82260bac09c522b80a610123d4c7a900fd453e372914e9d77163c75d522980a64782807c051201d489e2ba9206a3c308dc8f0513f8b3644fa912c2670165488e120857f24430bac0f3521d85aa487290fc57b0b9d48762ba81d4a43715dc1fd52198b32485e01590c4a42b0b0c19852138afa10ec2e952118b52174a907c07723c1483618d835884e70b9413946e98c7e10742dc46c78d8e1ba4059520b80da48260808096a40f00d413381d2a40b00ec901c2d303a94806220804504860cd28ffc489081d13663ba84d8a3fb16240f351ef807a105c8f781d4a3ab47543d251fb85860f1419851f9874626ba8fbc0cd08b147d6121804500e247828f9c57f03c947c683987a50b7147be83987a5222d47b63d385bc8eab00f42bb91e905a61b4e3aa86d303a947ae03585a1227d47a623f83fca3cf2c2438a51e59cca16e2139c27303c1478e248841b08193db62d28f6ca3c316a42bf91dfa2d6080c0f3829703c926b62c581e692c726b44a1814512c547761cf83dd06e609fa8edc58b03c9130e8a68491098547660378094a0eb427c2b59074a3af146423251d5a0e607528e9c5210d994746023843f0131473e19c8333060e2d2a8e0c3a50a02066a8ddc5b90f4a46d682983faa36300f48dd81d4a34f165410e81eea3431684035828922410fe601d83f8a08f17fc3254af58ad2411c57a518fa1ee115a836c593083a41b28c4c2990b5a41a2141c1130506442a8aec2991eed453603491a09ce308b44f540df81be39c28a4c3bd07bd41c601b87d29ec314ac396878e8fa711bc3b5876920a642cc3e94edd80ca45c414591849db708b42de4ebd85860bd237ac5af0405150625b89ba8363097c2b140df9dba019476f80df0362150437a879908223b847748441087a16747718edb081615a485987a30c7e16d2754c4e708c11d768a691708deb150476e80650362104476c8ee1088210f47718edb045a28e22a0cedd01be01c40d88411095a3af4838914907ea110c2d4820322d60a1418086f50f32150477446f58362037c76e8ebd20e212b48a483f508863b6403885a922d60c041018285095a10442a08ee920d63d84754817114911506032859d22ae123c3ac875b0eba414c37a876d01ba19ec001854107f5452675e81b11db610fc7715071847a3b8a75ecedd00ca3b7c0d884110b26102c85987a320e2037c3cc8edf036210442c98ebd22923b947748eeb091e323c3218462a29318fc76f507180ca164c20590b30f4618fc2de822d1db102a62f080a904c116fe1e183e283430f041f140df9ce23b5c76e81b1082216fc220843f1db63b8403290e10ec21c9c2d0828703e60c043ad86f501be0374001875920a644ec754830f20e1037e0d080dea0b315bc051803704d602cc82c83faa03b295425b8c8e8b7f06c42088edf216216fa0d0c1a1203a07ca2dfc5bf1dc5450e2d285790c8217428a0c5011ef541c677490711dcd3d967b2846e87f311fc1fc51358af21742899c3c90709434e3818530a10f159c2da4ebd8aca18e42da4317862e058a32cc659234d16fe817863f0e9216fa75dc40b0c6646c2732c7a3161342cc8704a398b26102c2b4914293bf148c804447189fa11520d8ce71036201c486981b100e2421c76f8471226606c44ef82391dba3b7c51c91891db205c47704a39947212448c48ee095eb00dc85349df80e2277c04d8047008239924efcebb00ca082475e41b19ce23b5c76e847122663aa487087610e4e168403289df03622bd41808b08983f15cc1fe49df9472277c0a68b09850e07ca57acaf51612050c60f4af5828e051457a5131a352452c20649df8362277a869c23d210f026c02081090139002e00580dca0db102c3ad90318ece11ba7bdc3a103353af675e85930c7e102c8a085bc9edf0f1c0d74f6d8c8a173a7b5c23d00e202627afd0d31ede085c7af4eb99dba104c76d400b8dea002a732ce651d7a3aec75c859300ca00dc8a490a69ecb1d9c3a845bf8f4616f62df853f0b793d8676e8ee109223aa273fc58308b539f60238e7b8afa10120dbc523036d39e66c08d8309d91f761e290308363))) (q (q (ReplayFast.packedGroup 6 0x24c3f64897912e099c6a24cc988224a8265fd2ff0ed615e498c864121ae42ba53dc4e719be336c8578a7b19e210fc44d845e94f7082c20e88819cca492a43fc4e107e2115a3e9c18b031a21fc44080268ed71f4c6618ddd00be29ec6768cbf1992139c22f84611a2a32c46cf915d0ed6082492a8ede9a2b32fc66492ff0822226a673cd97196308548b34a7b831606348c49077261d1f4e0c584e1031a1f4c53d932119611dae11b915c800f104c01b846f20e21dac00386eb016532d6078810694f7139c22f836d06fe072c13c92ff197e33242bc85dd0c82180a44dc57914f51f4e97f8cbf199215e43e98411083e226c6f58a7b8c8242a244dc4e7221d1f4e97f8cbf199215e40c5818d113633a402f8a7b041208541108cdf19b641dc6c0930f19ce18b43e94a7b80be062c0c68a7b19b641dc9878ce7172b01fc370905322de0fea53dc05f25fe15e4017807f0dc21b7c371905321661d9c90d8ce71b6e33d43208d9b21c2337a44dc4e108ae34e444d83f106da0dfc0e582790316063453d8027021a1fb253dc36d06fe072c13c82210056061c028840114f62e5465a8d1f024a04b40418717039d32d6110802b00be495244dcd39005632fc66492ff06fe062c1b684e709c213ac0c6932304f239e402f8d8d041208ac65a93151af6071484591690ec234bc2558d930dce125c03e889b2626009c68a90ae9b1b017c0158579243201fc6c686df0c8242cc995532d8412139c8a1845e9b0316a42e84d39997e33241338d390dbe42cc6c093231af536de31b846e9af7139c27084eb1cf235ec02f8db70476422c8b48d2f0f0e364a6c0cd390dbe42cc13392ff197e33242bc822b1b0248649918d8d0c824cae8578d9b1b6f43846bb4d9b87e216940c5818d038a009c20085ce9b03099c0c584e1031a4c846c04d3984ce098c65f8cc92656017c02e805b1b36360469c8237260a422c0278db71a3e08ac0b98082a657099c0158cbf199201fc03e821504564cac6cd8d811b6e422c9118d3902ce347a995c2b5045608541338cbf19924bfc0c5818d08de1da4859840b0b3242bc83b8d771b1a4cac6bd4cc999e233246fa8de5031613840c6932d2642361a996c05f083e00ac1109255a2de4952995c23b228540c631b9030a65303c44b85327859a19b26dfc22b1b7d4c3e015803119cd26962d4930e931f139c2334983931e260c4be82ab1349260e15482b11305263e4bd898f056e261a992c59921894c56110822b1af54c3e11d85d0a14b4294059530ba01a44fa8c4c02f0056336a151c04f05450ca602f90c30651342611b85d0997f34248c48cc3083a32fa8c4d1891a1132ee65d8431261532ee66184291975462621b84251bb93426656822f1a1233b431f930e9a1313840c6818b264232b498a822f0b66139c27084eb1cf24934918805d00b2016c6f58d9b1a1234e48ae9189063a0942991c18b09c20634990d07708ad4c3e0c5818d19d24c842c9805f20ee339c018930f23994c560159314a643336c67487a980be1ea298fc07f00be355298ec4e708bd3b760518edca30f01948c35239844648e22ddc05f081916462c885baa637017c1128179010145de0c5818d22ed4c6627385a508bd4c5e2be843b24214c5611792faa15b028c0594f659eca0fea3d7c3fb0e9e01fa3a9c7af0ea60fea395d0730e5501ee856807aa627062c0c4817302ce35ec697831d02b94c4628492e89a2b014468a530fa12201fa986c5a904054c2e21b8dcea60b062c0c693048d9310443645309812617342235307a1b201fa982c1e5038615340135303875e0f5a65ad3030416088465a53039aee08546585301a602088c10b8d76a603361c1058da6a5ff138422d52fd8126092a97dc59321894be60a281a4897712ec4d845f58bea17ec2b152f787e6129297ac4f320561a82979c4f50e6105660a98159004d0a8e17982a2a5e30fc422a52ef878e14740ad86cca5db0f1c0ab81aea5d703440cf52e98352418e831852aa5cf1f6c80183bb259a06a430280d908cd4b960fa829ea5c7036408452e1810e042a243c4730966121a151c58903d10a7e1518373053d4b7e31486c0a5bb1acc969c61925a54b6e5f9833b18414b660fa92d7a37e0a7296ac57f03d14b4e1e686ae8333032c0cc42018b5e0802968c47702354af603a81fe8fab4af43ea52cf8c0e4b361dd850f0d4d4a1e08e9286a59713fc8cb52c9873a49ba8cbc6b7232d41be06c906e83c716140f152c789fe4492962c4fd23314b0e0fa829ca583032c82652bf8a2214e295ec775090d4aee0fe910c8bef17f42fb8562a5730ec435252b781e20a6a3bdc3950cca1a7a24dc77b09354ad61a883dc8a6f13f429b52ad818a4ab2959c25701e218a41e682a0a563075c17a52af8c0e1a9a956c0bb004d4aae07280aca553075c12352a785860be2952c53b0a6e145435e52a388ae4a862c18404a53f0334086529d8d6614ea16ec39505ba1a7a94dc7370e1d4a662d68200a52f18641e6829d00ea0a82948c3a725214a563ed86a6a52707f4074829aa52313fc931528f8b0a079a946c39b09f61794350528b83ae0bda944c39f24dd4a1e32e82f8a50b01d4013527f89fe49fa941c5ff019a09fa940c2ef0cd949fe35c9124a4d30f2c934527d87761a9493dd001035149e605785e504fd1cc6091819085bb) (ReplayFast.packedGroup 6 0x116a754c03d243536fe2d58dbe8ef713dc3bd4c1f8076307a73fc06f221539e61d3926284e7012c1394e03842e40ba3c3c0690f0d37961e08f789bc318c42cc828b0bb2182a3c1c1870f05225e2c288969bbb014c8ed4dd78486496a6e7c0532229372e1e6862503f241026dbc50f0f9e400c3ed81a91b470a2c96646a587761a926cfc39b09f61c0c8038191250e40426cdc4f7024a0e6c0c84d9783ea44326c3c50b24d535fe28790030fb6069c18586a49ac3141c2954d5d9cfe115a1f3c6b507cd34c6362905c9a3f141427a852a9a0f056c7b74d018a1a05140d34cff876a40da67dc5170d7214e267ac52119e303bc8044ce38a56423c3524cc9878a497a656c523079e1ab25cac6172131263e1bc836903ae09ea4c6c29d0542029c9424989874649d417b497589f6064a4b1c05125412566280819c9137075c12841b7879e06da44bc04b04ee07a23e0c0310ad21f042c98569222e00c43d287a320a642cc1fe84b30b75081e10386cc90ff01748d347fb8b0a09d40f247f3a0e646c23f5c06f20f51f4e0a2814715f51cae0c5818d1bc9119e0358eba83df43240f741f1860e07c202bc057195a119c754806d219d1bce6a78d5d082a3552233d0a90de635940c5818d0e561dac2288467038a009c3fd823d0fd5119e854818d030e1cac3b580d704c635942288cff08ce104437981890fa643fc1428cf119da33d23e9c72b0ed642a46b28cff031a0dfc0c5837505361f4c43f87f10fe6009a3e9c46708223594854872b0ed61144671472b88ce1f4c37984e709d601c4045806d00de12941ba837f053606244b5893712b225d40a2898888cf1f4c4c7876b06ea01c41bf806d0536226c23384e709d601bc2528189112e1cac4b189899a620a1c680472b8e5610742198de09137139c275806f094a06244c4898d12ba347c49d4467931e1dac6b2889b08cd263e85487d31aca139c2758cff08a22e548bb807100da01bc25280df19c633242d2898e99c706340c380d704c61bcc6768cfa972b3594854845119c6380c3fdcd65031a061c06b826319fe2e543e986f319921fec6c38dd719db15dc6764ce3a15235940c6818701ae180467146d38aee00f43694ce3972a173a3e9c057195a338c6b290a91c061dac2288d070fa61dac3798d6509ce117c23080f10c3633fc3fd4d078312139c0c68461219e03fa3e9c7d31bba105c6e74ce399c6358267fc187031a09dc06b4cfb9b96365c8cf8d068ff7061c0c680d704c6062c67d802719fe15a467687fb1dbd33fe6e787fb8c7e1fea67dc189038a3aa487f828519e215ac6768cf59b9633bc6cb4cf189ce13842758e791aee33be0358cf099db00f482546d3983e0b643694ce782021182671c057224211046564cd5807a15dc0e9446789ce01b42334b95830e06342ff80d680af359402b8b950822443a5cacd5500ae1bcc6b2805f172a00ac0168ce70ed64c3c8c48cd519da457c9118cef19c605e404186df0dc642cc3b3915719f6169c6db8cf520e233fa673cd651b3e2e5698e8da31aca015c2bc86f309ce1774320860308a2098c13b80cd172a11846bf805f1b36339a6bfc18d03120a6403a80fe972b017c5ca8d7ea15f006c8714da38ed6015c8b78ea900e601d402f86f300fe1b7c859805f196210248578d31092210ec6d1516f80ae44866b2910f91364c72825c3fb2096074a838c4e71b7e03ec2304cf18b42448265dc5772409253e65d893d024a253a65dc12d024e24d202bc0791aca015c6788451197635826f2c1c30096009a678ccf11ac1369e09381d499e3015c6b28cf11b3f00c42288d4e99e3367c6788ddc9b3f1bcc6cf86e1263d367e8298d9f214e353a6cfc4511ac933c637992fa80af1dac75480751b3e015c6f28cf11b4e33a60158cb080af1bcc6cf876b00ae33a42c990c5081600ac3ad8ced0ece417e31f846e99d31bcc3b580571bba18fc6f28ce91bba00ac21b92369beb15a41fd478b8b421e2a6dfc5dd0d52190c3154d9f9b3e109420f8df49b3f379421b8ddc9a1f417c3504d0da09e1a82395cd9f050e3432379cd6504124cb4838910f21ae1dac395807520e2139c23385dd265a08241bd84eb0e5636fc11782211bca343c6c3805f0b0a435c3b58cf10036003401580a321b6079c0f282ed04c6196c8d7828501ba1bcc37590ac9b7f08bc6df50d78096435a53dc57914f5459e3428336a0e341c4656510f9a8a08a46b050d78b0a09dc0f250cf82021daa838d07121530034020876aa0e3380c10480950ed604047544e0389ce42aa6f5c74f2345374e20c840a9b3715dc01e8d93a19e074a6c6c18709c2063406b804d08a935ee118816d0105352628781a89a7b159410e85b89a7313ec1cd86a09a5f40141eb4d1f8972051469e4d15883a472a682cd61042e3522395c215045e369a15dd2390e560aea3abd0910ead337e20f92188f37108c3cd4cdb82de124492e4cbf807a15dc65f92069993336c6648417085a378266dcdcb1bae10846e94cc99bca10547014cbfa0960fea3f6d2390ad647c23e9c41d0852372a3b5c4e10ed61f4c0e287ec94f7191c2e847d38fa6355244bcd0f050e369a43fcd77050e34123f6c457031606341f88047004d1f4e43f836d06fe4c8c13c8d590ed64bfc2708a7b263a32fc22b93010316063402380271992225c6a282670fa6)) (q (ReplayFast.packedGroup 6 0x500e2bf827ca80318bc35053ff8bca11629fec703200e405c16b9010a7f70e4c27c812d03214fe63a183ab07ad40ee1cd84fb0e06401c81d506f877641ba8d3c3b3234d40ee4ba903b0d414fde3818190935b014c4d653f58af619aa9f9c011002e02529f8c04b23f94fbe025804905e94fb66198c9d23df19e4645461f8c3e47ba9f5c5cd04a13ece3458fb2a7d3008400a80d6a7cf143c1dd81a69a930eec6a440f787964df407b806f035d4f962088ea8897f12fc5284ae395c6315a97cc62925f14f8e1eb900526a14f8635f8f0ea1cf0e7487353df8c3611929eec52301fa4f6e3148464a7b3097405f80aca28b14648a24b17828e050c58b53d78c0a036414f468d8ab2154434653d58b02180a9e9d3370d4d4f460e381c505394f3e23b815ca79b146c358529ba5360c4293dd2cd0776143c93d53cb85ea4eb40f253c98b0a180a310c6210c4e158a9e3c5790ba24f162a88602a7831f6c9e093c38c0a4b329e0c6950766060c80187db1a920c3406c873904a60a820abc15702a2009a186c3b50a1e1a9418681a6a4bf1a6492f45e18b5a45aa055c0ab0bc13bb628083a51dd94efe23b84eca67b1484810933ca77b1c3c9ddc6fd02f94a161d281870a021e0c8679284a7730be49d693b7a14219a2942d28522ad4ed632e811d090d4ece0c3850120414ec63e786a0a75f036430291d6a4c3143c1dd90030fb649829d6c2f50b120be28d8c2c323614eae801908ea7530924128807120d14e9e0218134a74b161482153a380e605729cdc3c327354e8687f800d22254e7e28f861708c94e7680a9010a6c70f0480446cb8d960202784c3c3273939ce9b18f091ce60874715539d8d6a0f829cdc6b526354e3e9b1938f1c554dc62d29370a73340a41eb539589f24e529cbc4f9071a4e560928190a6834d0462b538387460b7c9c153938b5a18aa99ac671027e4cd29afc5a726be1a229c8c22b271f08bc10a8f84a71b0e6c80b538b8bee178c2b153898d76027a999c3bb0a1e4ccc96653878c361aea6c6c6290f8e16bc6c65001877640029c2c2c306594e0e1388384a70314849bfc6cd00e64022098c3a30262033c0cb537d812a4dec0218196a6f7010404a5379997208b466553778cd20bda9bac06f02b94dce3e885d126e3169c358509da13a43fc13f536f86f209e29b6c66905f94dae28c845ea6d3169c3445367801e03fa9b2c50d0776361c0a69332841b083411282191dad0836714820d1c4d4d8e9b1821b043238d29b1cef7046238a29b0c5a70d1a4d7e2a585d0a6bb0e8c0ee813105e94d6e0378162a4f30e6c93c500184ae0a6c82080d90c0a40046a4498983be26229acc2a1053616b49abc07122d5400680092cca6ab142c86446158bfa185280fc4b3203d0c4e0a18312a6a7035484644bf98d212fc63c53438a320f243429342a6974a649a553518a1e42529a7d299257a475a9a6c0d5255d45168a284a4a6974af4231534987560d041eb4683823a1a0a3cac523079e1e529a3c38f0d3d4d1634286b0a687185c358534194a20d2c5b6533f8d1e35d299ed111201142360eb827c8c4b1894846533b8bfe09f212fc25f0bc54c6e30b931aa673147c30b845ea66f476c3f253358d4a4cce80081a6a4c31a9493081a6a663148430d80fd08c94cbe0e49286a63f0ec498f506fa59a41bc6a4532da07a25d2995c6c51ae54c8e26d845aa4f3401c38183a309f6367c4ba86a106f249e2990c69b04b60e1298fc7cf0fb235fe6bf91daa63b03540cb511181f2444298dc51f0d5d4c6606a8278a62b13ec3505313a00e1a8207ac0fb01e940660c582c520314bae27d839b26260642776c13125d539ce73992bd1dd94c4e81e9010a61f01dc1015301896631e297fc66905f14bee0978131004d4be628f845ea5eb19a417d4ae398660d0452849df875a0ebc57147958f2a01d44ef447b88f613b28c8c04923214abe280845a83630de41b5837f0361291e523814d13c14a2e1bc836b05ed309e366902302c5288e5118c27028a2be237fc6ff0e8d4a1e1628026a173408485c85628d07197417e467f8d0619fa942c12f004d363614e926b054113862708d8d08b506c681681b1070949f602591f2a4eb012c889516980ea45a2935c07522d5498e1e69060a4bf0b1c1c2525b87e2110a92ac54b0a8e1a32928c7ad0e31483e1d1920ea49b01dc3ca524b83be09f2921cd2f212948c603881fea43702ac13052199ae60a5a907c27b240f0b7c1c252058a460f3c35851f18cce1ef43b251ef8c4a158a33fc67f0ac5478e12d85e2a3b71b741eb51cb874e035413f51b1878e0e128d3c14d0a1a069a8c4c2571ff145b632f916ca2df183c3098562a2af0e940cd46158746077c12b827a8c23184430a8562a243012492846fb8d2a1bea3e0c4170f81119e20e84669a7b165469e5119871e4bd288ac42326350ca62118328a21f088c9264ebb883a3aea886c57723dd2bd620e8af48dd3164c37450e3846e483a51cc4171471433e0079118a1930ee495750a98ace16426e9c05f1ba5423e28692f8a0e3143c93e473187261cc2825c3a3251540de01c9242a05f088c91847a980d2478a18bc2290f51061601a921a822f045c18b4111830a0442160c1c105811bde1f686f6889b0fb422646d587da1b52352c50f0d49361e1da8d8692eb0e6c4ba4f6f89fa) (ReplayFast.packedGroup 6 0x14ac3c6878f20061c0c4b98d4903220e5c563497394f2352453044bb897625caa28c3bb26213df67be8978a79f15ec2bf82f681fb146403a9169269e128c25380fd279d097e9b5825e8b3738cc7a08ef500ba0a2410a82bd8b360af212fc25f096a4c5629284d11e5e38cc791841f136139ee3238e7b08a949ae27984f11891411e8238a2b096e3102823c4bd095e28b2755ceab148612dc63a4eab897a12bc52545e39e7a38cc79f8ef51dc2159469e802f23a9097e12f85cd0a4a514212fc25f208e514c12f83a321ee036499c86470b82171ca2d94471ff649ac8d6931506e20dcc1ec83bf0bc609ec84e8e6f00e6117c9b5845509c61a2c21d865b05e625844edceab1c664eac77a821513b54c562928ffb24d60e8c87b841107ba116c22f936b09ca139c2658961241e09bc98a4adfa88e2b7c4e1545b8c8e4d3412f5459874603e41e090ed130d338e59d906f15a12b7e2838ce320e20ee41da8ade84bf149412f9451a8b6112212fc25f08224ce429285c123e64dac265896128a23fec9359314858f42c44bc425f84be1004223425f8a4a4ce4009800d002a104432385c10b8e516412f8563058e1afc1ce83bf28ba10ec026805100a61dac17e925f0cae415c147912712c24c52a2ec525088a516e9b584caa8b346b40075457a6721afa7b1c50719c50b161628f62a8ab508c2b15453a672514629286be9ecb15bc7b24f6386fa0b1c23d4e49874a4cbc17c82f703864bea720cf631c92082c7204f63844208547b1544f8a0211529d5c509262214ac1dd83b30f1a30bc9d58a28a1fb43f4251544da21a3b7a5cdc19312ea0e5c5cd53ad83864eb2a25c0c7004d512616183c9065929de27984f514ed418e2c29258834b142483181a4801f003c00680fe8a8315044a4420d841a38ac1108ed8a88f13cc27a84f1156151163818192a75b071412353a39f923f5c2128e5aa4ef0e8c93b538586720f5a98acf411dea3b84791820b23412b865829315159d2b265648ae0a40f142483181a6a26719fc35842e585ca481a7c8c697058644ca7becf7d1f2208441148e489f23390410e8f629efb3df472f820f1f2113064f884c116b925864b58a49095e29024adc95b12c14dde1bc836b05f94a1e25e84c118c925be0398075270925a64b4896e96630e940c38987a05a4a1c1c2497d897626d24b7c98712fa25bc59845538aa6151c334536d8386486e0e4921aa6cf17fc9a6533d93ca12f458849598196256290dc5610a9e4dda570cacb15c20a9c56a4b9b97361304500495b92b60aa44ae4559874a061c2ac921b24bd4c5619f8afaa5ff28cc95bc4bd188d4a3e69781a8a0df0edc988496f854e25ba25ac96b09692b4e0f2936c95932b4c56482a9158d2b4e15682b315a533c628483af25d125b61a5834112d912d652484b51475195617c865512f74eb497f496b896e12f4639496992d225ec159896a99331a5c1e7933c92d30aa4156896892fb0a9c4be4c898fb6400c12b83c520dd068e1db8183034530c61e38cf496470ec41d78b22963b03bc8094ab9876e3402527c27f009e4a3a523c357013d0c4e64b8313148e4a241578bd2948f0c4c64b82b5174d078e6ee81e322361162189c31316d915263e885a50a910c4e52383c320b60c4c60445bf87361c0c8038975262a02bca164313937a1ccc523851f07861ab482e8671062616fc1cf8bd305562e9a189cab9163a293c5e883b7191230c418987350e063262644ca4f212e322468090cd1931291e6048c9d013e26f464b92c10e6633c458f850f256e432464d8abb17a60e5427d8a51077e4f0452352b78fc61c449a88a5099e30d4461947338a420f0467841a3a0061ccc39c81a3051a0c42841c1f5256d40d681a86a0948f1c043984a23948e288a2c4c5890cd50c968418324a15f020438b81d29cdf50c485785629cc701b49b38096962f50fc9d14a47962e291a70ece1d1cde05d47315443a7e64d6aa20c045012950fe00e801701fd42be857802101fd50f60e480230032057c19b531d874e4c72a1dc3c123a52aae0918aaaa4c30f149305439824a3a72a1bc38f0d4130d61d983bb18690e4612a83910d9d472e2ff91ca86270afc19e8312a66b0f140fa83bb0a1e365c99a832ea823410c2ee941083430e840d0533d8a42061c81685010f06408c99e542983b250a2a1ac2930e1950ce08c84ec8807100c22c5431803e006407f542f8786503aa16c5e504f9076e0ed860104f950aea0d8c78a853034c13c53e387764f8aa13c1f520030f148005425878a41029e9c3b127a5508e23c865aa82f505c353542189f650628f7d1ef1865507e34c82cb0709405e80187db20dd0b7633284f7024e0b7264cc3931932405c52752b5877a4ad2a0ec70327f52aae0938aaaa8374fec81e877aa82f0e6ca0b5419868e4e6439854178fbe1f9414991daa82b070c0e28248a8270764069827ca823151c31550f5828e43d280bc123202d503e1cf83e28f87108c2d087c2a81b1734328534587924d123eec1f50fb9502e1e281f506a2502c38887e30d4a4b34338860525ad502e1a883bb0a1e35240d380d9027e4ff666483791b2d4b9630d92e4a7774eec382429387364ff2055c293015543d61da867921ea361aa02c585280950260fe829aa80f012c2bf81e6a80b01140f35261a0061f6c930837920dd)))) (q (q (q (ReplayFast.packedGroup 6 0x15a48ac8dcca2fb36749d58d989b8f1a6c34c81c307e2162c2b1858d0b56371c2de863f1b41371e6e393d10b7a18fc6ff917d1bbd4f462de8e078c7e36ea6e3d3d100d6381c6de8dc9227242a46e34e07a3564fc46f98e070c7e1f229f8d1391c321f2431f8dfca7a3378c8d591391bdd4226844923b1bf54f2e2b485671bb14eee13481d2a773018c10b828703dd4ede0388045046a0262103c31d040d4eae2b48417222d4e3e1d08196a71716942d6824a881f01a424b840e87f7104c2b7840b00020fea0f7c59503dd4d9609293bb27294d3627e9124a62b181c37d5133878a44ca989c7430e8e473e38190070e7e04f609e9010a32304949c69051232142be28b83c10d993f861348221215d3f4617693f09f8f01bc8ce4fb99f8e3f347dc84271fa13f1e8e78fc708263f828e7c41b239d4c160658458a5e70c043a49160a1bf00ac86f52e980ba437e10a807e8f27168486f4753806e1d4c3c952e7884e106c7dc51cf9f7e10547e65191895e347a88ac39d04be0f7a87ac071040514a68288528a19f050c1d99206a19b02bc9ff4fffa71a43340d34f8d8e6243346804e7b857e43d2739c09f1b6f0f0c35d47d58ef619943ea4d1587260642687c075261934161dc8f628f7f1efc33d40f981f2514a671c0651a292eee01791149737061c86749a58af6269259dc39325e50b2e1659422966f0dfc02b85e506da09fa59ac02f1dbd1c7e035871e931b4f444c64b1b8a1e4b9a568c13f239d0a0e039828285cf0fa4173437589e6343a07cc375258203e2564c38d1ffd0dd6292837528ad2a9e111820b1f192a660c5941e86eb03e408680cd06e929e62838b2a889742c4682826f05ca32bc1178d6286eb0dd4225864526d6258253bc397288a1c321bac0f906ea0d34085810d0896191406c80af0e664ce49b58b1b15321e3c9d5870315ba2dec536444b86ea0d4c1a680f9021603c495e80eb01b204341ec8733073a4ce4225864b015229e48588a77154d29e616f8ddd00964c141c2898989be1152225d0d7216229dc671845108951306077810a86eb0dd407c80cd1591112e256844b0981166e2bd898886eb0dd4322859b049e464499c85250d7e3fec9274973875a36da2cdc3750c36191430280f92672166c086810b015e0364077915d271e032c5688a7914ee2cd42958b37095a1a9c22487df0fc61c0c3888b9b12e52cde1d883b9166d2cd65ab8b3505522cea1b8c50706e214aa2cdc3750c36191407c93390e66042c7fd80d922ba39cc2cd8aa799c612b422484c08b374b0453b44c787620eb41d58bba86eb514c2cd864701f2464407880d90e66131c224810d08a24b0422f8519096a0dd4553459b81f2192c8c880eb01e20f44263862d21ee116c22a845f009a146473d85cd261a166a54cc4f309ea2a645628ab726ca29ba93ac3990d3d497e27984f510a1338e5688ce3159e0eec9744b7b872e064a564c10d01f129e63c6878f0fb61c0c56492cd16f625d453c4ad18a0e142456851bd86ce0cc28c8c10b01f1441e1c79312a16b07148de506b984219e46334fffa732064a7bec57d28c9131e07c810d0a4a4dac2638f7d0c8e11442234f7d8c9610ec87b845496371954a23852a8cab141c2848505163503e632a80f90a4a46e42654e6f8a0e14244b34adf875e3402569cd9f12ea0de47ff4ac7875e42d24edd3ad0ba5226e28c84a48cab226c4be889b0caa19147978e331e7a10dc4d8489b8caa19142244657a0d6128a32ac0f908c5166e4b0859a89b7136c22a445d8ac6096c9c54375a8be394ca308e5e86e34a543c6425f86e20d9c17b40fd80ba1f2207cc0fd0746097c22e860f0c26186c322864301b24ce4a29934d288e03e444d915d1ff60f748ee837106e60dd41e0827b287e42740ef80731cde226c1d1919105f219549dc8657089e12ac22384cd096a276a10ec115026903e69a6845d01b20f641a6924f01f22c5c10e897d262908761d182c70a4a112410e84ad099611d4255867115bd03e61a9834d07460b1c29280f90d9a2b1c2688ad328aa42c42608f7c95a70094a348162958f03cc0c48449088e087426583f108021a640a994588977082c1108e46858f070ca3140fd81fa097c22e861b0c8a190c06c933928a60e747fd83dd249e0dc41ba83c1049e4e3c00793cb023a0b1ca238ac7095a112425d42c7a89e14046ee82f70b0e4eda10ec44707e20ffc2b140fd843a097c055860f0c26186c32286430c5a514c1ce83d9069a0d4c92784e124be39bc07e93a108b2377416340fd8a4a513c6ee83ff09a203f210ec0f901e6062412f80ab0c8a190c316852528a60e741ec834d06a6497c927946715a6134493a80fd81fa0872569c44707e210041ff9107265e2b4aa33c501289e4bc46ee94672162221a837c3b10df52a9e5538bc520de2c2aa35c4e508bd255627984f512a92a9e27984f5154d03f625a84c101fa42c2a2ac1df074603cc0c481c303ba0b7c176815922224c843459454a36306248d85379a1ee4bc26e0d379045608bc6e0546987e6157c2aa86890945519e97d819a857b0a2415e5465809a1012a2fd45f1f8210647e75463838e09eaa30c4171cad517e21284311f6d49d6915944f24ea11622f1d22b08b108761668f2f1c663cf46af8ef5086e0b9410e85e2a8bb179402b545b80be28e2563cce30a0e) (ReplayFast.packedGroup 6 0x7fa68ec2171a95344e18e87ca9a2301948d24cc78b4a51aa65ec64528d517062e08b729113436ca3545c18b822222657d1a11c212226444856287f71e943d1905321660fea655cd4b04363532654c48f1b61130e0b884c2863f1a6434b85af063e1a22653c04f24411c9e208922b0e4e355c474ccaf0832354246bc30909be115c86b84548f7742fc4748cc48e4f1c9c3d5c06d22111c9e02284110612026a348c4df08ad07ce39381f28be347b404143098612355a254c7ab22da17c2184c691195e12a418482371ac51df68c6808089530c24104869b0d32109425483f10b16436c69a9088895310942c98309046608242548db5197a381a254c05f041228e42548dd90f7605cc0b68d1d0efa34da3ddc4250b26017c104840b0ec21b9c04144a9841210942c9805f1a650f7e027922c8613352c1ef869109520c241048595198e1e8c3a48e03194e344c85987a50f76344466991371956330403591ff198201cc46b8cd10ca6159c180836f09be1a5c83d8ca9033634ec3c9867914ba2b0c09181250ccd34ee85f8cc49a2745846604d119a220c0419091291955344634c8697207233048f58cce998f12a4348830907be165410485890b6e159c46b8cd08b7733142198cc68b1318fc66244a987be16242dd842500ba12a2685c75f234916ee2c487490f460f7c2ca830904121a642dd8d0b246610dc91d4d0b9bbe10dc924458987be162421b88e9884a377a2c4c3090d3216ec1ef858911d2342c2c487a316123732685c3df0b1223a465ec7a520a600c46fa48e9a79608248b148d78d3216ea2c4c05d07be16541848241041244fc2c48dfb0c7e235c17682eb1c2a349c2b3802d0b72424497448d780ba44fc7018d110b2a46a4180869711d2385c6f68bb521be020c67b88971c2234f43d190b30f26051c6a0807311ad2ed636f90b322f21e4a474d17d0ce216c246bc05d112e029c70890771a7a044c3d38d270dca00b403f458987be380c8be82090b2a01748d483090d3216ac47490e521be2ed465e88d72152342c68988970b1233e2689c6990b12384a685c2ed1c26114467c4cbd87be0824184805d236e23a25dac05d21be0c046898dff19fa18fc03f8083005a34ac17588971ea634f43d190b30f2612240a38d4300e641ea474d17d0b56380c34c8d0b1be244dc69d88e90dca1e9c85485bb1bdd23a6039805d21be01fc675802d014e495c69048d78c7634f22ddc2ed0b110f7e18482411ac50c3e34c86970d0e1a2424483010b750c266ca8d6311ae35341b7837706fa0c242e185a70b8a1694197830f11ea0f7c51d88cf98420d0461f459fa5b630fa187c37d06ee0cbc18788e91be10c3e20f88f51c010c260e1857f11ae353418786910d361a641bb837d22fa158c1848dcd1b3a00c42cf8cbd119e0cbc9ff8df0919f1a6434b8dc88b3f082434c86970b3e1a1c2508dc71bc5167e6ce805d1be24c1c2cf4309861210646ed88cf06fa0ddc19793ff176a23d46d948cf841236c447885cd119e468470b4ddb8612106410486990d2e1a1c344848909420c042dd8da51b8f05e441345bba3921e4a184c2090d321a5c6cc85a10612376c3438689091212841808cbd22c2452c2dd43098612366246bcd951a9a0c3c34881c3199615fc6e3917d11ad371e65b838106ee0df42d385a5065e334c14e93d1199d235e6608cb70d361a6434b856311ae334c6e38cbd1b9312843434dc78b4201ac10486990d2e1a1c898868891af32dc184c37706fa19c4184832f11ad365634885b3049d34d6212805f236d34ce88191aa985f00ac0168cd6985300ac03f4bb58b9a23c2467c69b0d2e18ac1428cee881f42cc8d2430f86fa0ddc196869104120e0427284e9049e4da4467858d0b86169414e84ab061e37246d88d431c2e0c1c6e3430f9c460ddc1be832d061e103c474c38106ee0a746ce93d11bd9103e1c08377053a1a5c2078d331b5a0c2c24b8bb9185e181c614440f810a0c24392875f081e371c6a0430f87020ddc14e837d065a365469a8db91b8a0c3c24b8bb4919f070c1be8377065a1a44127857f26d21a6c34c917d0ac6093c1be8377065a23a44678e1b283e334c6f884191bb5507e46b8309061e34d270dccb71b3a10646cc48e986fa0ddc19682090822173447488f51b66386c9ffc30911ad23d61b783770d2e0f7435e48e99b2a34d46dc87891b91233e27284e909560df41bb832d0d2e233c47488f50cf237246d883071a8532f665e8cc71bc610646ea4cbda7fe32f42118dcca7ff10542178cc0a6d31a6434b9368976b0a245da4d5f9abe10cc6ad53d18612371e1448bb88d231a446e393d127e34fc420e84291b994fc66ef84171ba14f46208922aa467159c6fe4dc78486358a348c2430d22379c34882431b8e08d45848da88d2308d49e88dc724664fc49ff90b304121d2489f91a906021a6434b941f0d2216ac8708deca83f12242068d56a7ff371c11f93ff161236e29ffc2091b8e1d24859808521c237c29f8c2351a9548ce11a8d5700d6352a6e3c7a3047e08d412182091b8e358a8bec69b0d32070c1f8858b0ac5381e70391cc9b8f42246e393d124660a148be8cef1b9a473431f8ddea46748cc6dc8db50ad21ba46dd53d18b2616546ce52338d361a5c9e885ab246618aa9e8d17d27a2376c6f885690dd237fa9e8c30922c6)) (q (ReplayFast.packedGroup 6 0x219e7ed84131f891bce1ce8f0889a7235c1f884d31ca6395c2098e5a89a70fc4269841f08563eda269c3f11f7610647e4447f87964022216c4fd25e10fce28984ec85430fc423f842d09a60a841f986f31aaa104c65442a19aae105c20982a11ac50fce43384d307e623f4299853509d923f665c82a10ac9219e2698f2d199e10546548f4689a72dd41f88d511e3e3c446a7841b10ce3c52216c3f10f723c4c23f87b9054210b4241c4171e6110b623f87b905423c94216891909a61e3c24188fc85433c8479d8b75083210442aa854d0ba6173c7b682090c8e3cd47188f33048a090c11e856f1e0a3b7c779803d00d64c2c15047b988fe10442aa854d19c21ee42e94cb9884e104c79147b988fe338466783f119a618b432286470f7210ac2098f271c5e3ca42b7824504863c0c75c803d04d232e415047b9841233841f88f111e363c6420f85990bb238b411e8eef00d60a243dc913e99c30fc46708f11083a3c5a670c41308523c92669ccc708fd333e1f88f1f08263cb2663c411195f15542a685ce91af235c1f88cae997349448bd4caf995e393c20d8e50995f109c20a8e5491af10bc46b4b5b96b64e325b3c2c307464ac2293c1bf03821b3a23fcb671232149c23f8ca99ab2356c4338f3a88ff32a4293847f1e5d2d9e654852716ce134c23fc47f11f92d9e1f88b669953149c5ba4c2f87e24c225dac11d27192dd61f88f128a4f149c47848678a6a14cc81047758a42219a382c7050eea1212433c0ef08c1149e433852694e30e741f145278f1e29c429384ad09f6246429585030a1221cc23080ef10011fde3fb852a8a4f29c42934b6187620f5a293c527123129c627e8a7090cf0fc4433452787e2149c5b08b678f1e219e381900712ea433469c45278a06142428387f70a4e4ce497b946902b621f2293c5030fee149c28383f1088611142aa854d10ce024c2e8486787e6128c2af88090d0a4dac8798f468fef1414284850310ce118407787f696c313ec29588fd097a209a5add03d1a71120e3819007271a120c8084b3f8cba29ce08e92ea94e30fc497884570bca02bc4f4d32d1a7111fe23e847f25d5235e1f8843508463ed218cc5711fc10c5618c83149113049c0918a728f932cfc538812513d11e86038919c80b3016421b807e8b83016c2e0472780be00bc6c946278ad616e22e0c02f02da089404045b19dc2088471945af873217b427986a08acb159479e8f2f083a3c8a247c48f1d5a124c795448f8922123c75a4589819a37722b2c5651e62108479045658866106c7924309843e3e7a17cc56b04461ba2150c269043e074a060c0c11ab503f61cd902b1a71030646b858b07e21a6c34c888928d6235c2c580fd21760a8406083091bba0be47028da50bfe18fc10b8b7285f3139446b858b01fa42ec274917d0b56128c15080c1061237741bb869706fa0be42c48565194e0cbc31f8cab16e62da45a68b790bfe19e47a942f989ca235c2c580fd217613a48be85ab09460a8418483f10d32070c8b782f88b13139446b858b01fa42ec27484a3054203041848ddd0d32120433485888acb34846928d2b0aca34622c4cdef1c2638646d785658bfe18fc247821716cd0be631f8b6118e2085c6548d9c854303f446b82a1087e358a07ecd570d36235c1f886990b16222446b917d01fa0be42c486371996169466742f981fa030439383090c7e18dc2b28e111b5a0be486b8ce90b5d159646b917d0e4e0c242d28e091b52435c6748cf28897149435d40fd8e4e235c8be844b0aca03042c683090b6216942d58e091b52435c10a80fd218916c602f88d722fa163439385b11b5a102c818875a8b63030446b858b06123774393869b0d32070c10a91a11c22382c2e085ff16b515966638cca88971c9c2258565196e333c10b91a08acb16cc46b917d0b62030418487270d2e017c11785650c4e01fc01585af21ae32ba313c6df25e62ed22d7d1a119ed159606083091b5636b486b8cdf19c1112e2d980c111ae45f418487270b56112c02f822f0aca36ac86b80fd246d159646b805f22fa16ac06085af00be1c9c2b292e88b5f16cc46b858b0e4e0c2401680fd21ae3d4c69287c9194e370a2b2c72721c903f646b858b0e4e0c240158c2f194e03f2225c8d722fa16ac18489ad0e4e32dc669821700d61f2465c82ed19a2399485440c191ae45f42c6872709ca030422585af199618e42b28cc108be16b465b821723c916be18488d71bba17941c0836f04fe235c184805309ca118403684a182020252225c8d7198e45f207eccf319c233f407e8ce485f308546d640c1818201e446b917d198e112415040c1818218e446b8309045e0be46ee85e507020dbc13f80cd12ed030618488d705f245f4a3585ab0b5a0a8421d80c10e4e1a5c6f38da91c1e18f410a8b7516ce19e48ac42f991ae51ac2c583f10d32070c8b742a1a456235a060c8d724560c2446b8ddd09be179422d80c1019a45f402983f109ca13a40e182a128d616ac255815900e6189c07f42a191ae162c34c866908760c246ee84df0bca116c06a80c100f245f44d680530e4e0dbc272837706fa13a415084a10b5612ac84d82f90896355c6a5919f1a0512862d884a11d7e358c6b38d4b0aca1e82150c8d722fa162c1f883090d360e0434c84e506ee13a486d85af054212ac03b907702aa) (ReplayFast.packedGroup 6 0xaee11182670575201634b86bc8187005405e944a8173005406180b8900327c45a2834716a91f2644487c88f73411c3dc472b802a1cac3b547f7a30e000c86247ef802244b23dccc43189a12cc51747878f0e38d410a8ef68f0f08bc10b8e288ed303648eb4633867249822adc7412605005600a88008aab434c3c7454d87120d1c1eb428b8796499a0d0ccf105160dc2042c51d08fd005600a88f1002a21f404284cf03424daa1f8c38d16c1005643e801507e2153469d86c28a9b0054a2b83f1923215341f881a126d6209c32784411e8d15361f88093034215542a685d11eb23d3c48f86331e7514a626f84e50a710fc60d0936b07e211140d0853d0995005600a87071a6900961de802489070d3483f44538a0e4322150c3b9262906961df904081ff032413c4025869a4852010c3bb1a01006e7af821f0446082c7c24015914206841f8918f015e120c229841110fa24640d08025003600541f8802108be118c28180ff2582040407882a1088a38c47898f21095a00c42948cb1185e42d477940ff834243dc1f884550bca118c06c845f0a3e46b4229936b090621f448c801b002a008406b80ff07420efc48f88a3095a069443c84f3073234343fb41a5895a1da40d288310ab620b23b4c9111226156e2799450834b051425681a509e6249a150c1a108c603649b58025003646b40af90f707e2115422f851f015e104443e89192582040423784470ed242cc2ad82a1121221ac423908f09ea29da150c4110c8e21cc75b8f2d05421e1c838455b901a1ee441644838906349440044838c5a156c2298d59015e06841f8848312061112241c87d12320684256845f26d646b4231851f0a06036492f848316f6216c41944838e061e3c3fb445391e2114c65784828ab70fc42ad845888a706849bc88050fde23c404284ad10fa246499c81a111e6114c49988510eea13d4231887901b25142229c7ef0bca21f448c84f310721f5c39f88f100ae021425688a908a64084281852a9207040423148f383420fc48c748398d4234e41cc8838900b1fbc0d0801507e2008406b918e8fdf22a49d9850307e2513c2f28d2511e20214256887d12321fbc402839909e6239e36b86a0916b087c72647538ade1d4a42dc52b26221e341dd900310b620c2454c1a128d5228e92d864707c5225606082691dbd1d861c0876090fb068429e485b90fa423c48944bb89763b7a216c4f708e6049c3ea41a18342246427e892d085a190c892484d8c8a0f8a37dc0ed1a0d103e1ce8cfc86bb0e7c939940e83430684496862d07e20d7469e8501289e115c3218fbf1f9a3fa46ce85930ad2215476f840f21ad0d760d0892d267218141508507109a13d437d852d06ba1e3c38189030321103e10491cd23761e8c000840e90ab15a401e8223237506861f881a1289e34d2404c0d924f511fe076847e83430684479892d0bfe179499c860510aa3494404880510b61f7c80384f30d420e643f7485b8a0e24b430292cd0d4e0ee430d885a90ab21544288839106613cc1cc883da06a4b320d0c775125a17942ff88f3107a190c0d088a3100a13cc44a86a0914724b42f285ff11e620f432181a126721f3c3ed88a91146239c1549331116922a649686050a0e1a9c1d883b90c3622a244ac38f0732225241ec92d2672181442a88511072141c27983990c361a8441e87cf07724a52479c8f30f721dd440248f389ea24b43208643267218141f887b9126621e41dd8371095a4b9c92d88f28ab7156c2a68602925b24b469dcd350d2e34ea6d2c39f24e1353e06690548a53211c1cb84f50a5124b62aa855b0c56353c302892c8a5314a40c9492d900206d425683f101e2406c23084570a26032c48c892d10e621341dd84f506e11d86060827a83e707cc3b04d9d87e23efc7e684171fd136561cb826b03250a8649982a110a9364e060838106de09ea6acc55b0a9a0fc49f4860308b135561d083dc9a9f021447885550a9a0fc422284430ba2024c4004d4395be40149814ce1828a3ada241cce107e23c4c2418f209a830e349b24d3d87e21904a2740df839a037a69dc51f276534de84983d69a6b213415089268613088c184490f876e3e32379c34d0de5209e41384b7121d34ce06091de9a57090c2e94d2587e2140406584569a430d4c04f4d198a02032c0cf4cfd869a45220ccc501033133a620c8e34931f263c8254cd5a0520642669c38f2691240e1508903024a20b2663c3b906e132e611c916a96eb414c75448fd8f1e235e803877a90cf090c0f347218e0e180a2afc3c1247d134e2b893ba810b02142698415084e3c82269c3f1010a3c4c20d8f10810b134c1f88b7504123c8c46b823d010a3e2447e8fb90c5a235c322864710ce466c7e1408587e23c8c46b84110aaa15342e78f23082602147ec84d316ea0fc446b823d1f1601ac1218cb9007a15dc1228cd30412157c3208867227e1c84839921d03aa3f7416693f4810b3c8c2698b7507e2235c11e84131f1601ac1228cd3048632e410484110aaa157c66387150e9244fc8b080851fb60c047ef8caf0c2e1a22669cf9708263e72663c26919a923f647e8cc71e7923f679183f111f9333e12f8ffc96eb3c8c20885550a9a174c5ba4cb987e23dd476f4ca9873e46525bac3f111ad23f620b8f1491af235c7dd84171fad235e20e84131f81))) (q (q (ReplayFast.packedGroup 6 0xec448cc3892841244e1d793bd034d24461d88f628c3b188c30e82d88c5f10ac3174909863a48c2478c27104ea0e12473c215227d16d62c98569082e16d2451c03707f921e60538049002921ce80483670339219e6ee906308b11f56278852a8f3f143c3cf47cd8e021f3c3dd47ab89f62b243d580fc8f83100406884568f7725d469c87ab815e17947b7479f8776400c3ed8d490d4e036430290ca8deb11cc28284988d1f13f429c467f883e020a00ac0152015188600a91328c3f0054724445d802a1172308c015265d17de00a89868beb005459845f1802a4bea0abc01502ad170e00a86208b57005430f459f802a4a122c8c01522dd03d600a80f48b0f005488841b1802a06c22c0c0150cfd158e00a898c89d300542fb44df802a18420acc01502b1119e00a85f48277005409d4383802a4ab2141c01505050c3e00a90ec85b300542b14027802a009a16bc42b1d5102062ca805d0ad6089401782d723520b64040833d23aa458a16cc56b229d0b5e2ca856b044a46ca027c04f23c1093603b81ad064e4192124c63f0be106ee0228866836737ac8f440638b0e06cc2e181bb049232ac0608d5b1a96351c6a68d030ad6018c3cf8d711aae119c2d5830e849306ec2e181b3195616cc0608249049a2d7215dc4f30a0e239a124c1bb0b8606cc65582d90b66030434c836f09be0df40368249233a0bd459e82d7227219ac2c084548367161c2c880710b0e0aec6ba81bb0b860ddc1be859f09d208240d980c11aae351c6b38d5b1a5a15ac0348eba83670ddc272807105760e0c230868f020206ca347cd750d2e1a6c15d93930c861eaa2cfc69b09ca137c34b859f2726190c23087bb08b5167e03881c50b3e082434786f50c6a16f43d288a320e61eec1b784df205e339484f8cd70086067484d47bb8082482a37ac0c11bda363c6e2856b222e1e948399239213e33dc693804111e11a3e6b386350b7a355c3d190b322e2340a2cfc5b3066a010443c45878b0e170a15dc5c305761eec15d85918b8616cc0dd80c104a237045ae42bb9aea06ec2e188f50c5a03041b7837706fa01c42c383dd0d1e0aec8c582f500e2027404b820903ea011c020859f1b6a36e46dd8af519c90aee29282850182355c6a38d5b0576338c66c81011a05161e6ab841d1ab50c7e27b87d485b30c7c0dd80c10d320dbc1be858703760b62274c6f5066207fa16cc87301820df41b782f717e60b646a3431f90e6170c0dd80c1063e36146de8dd5044e13a43d2923b1be513a60608d85007a414c8538df2863f21cc18f85c30376228c6a88d4d0ad61a64272869709d2089c89d87cd12121f042c8803d20a6429c6ef490999823344993910c8f9b24246ab45918f4a16443e68df09213089c3aa913b0ad6164c8869117059a1e943d190b3229a24243368d28921334b4479c11300861fca478c01507060ddc0538101201606ca439cd5f0b850c7e2e18873063e170c2d981bb018221cc1268cab16b921ce2e18d5f06ee06ec06085c30b660924655837d10e63f1c1968b491a5a352c1838d4c90e706ec060836f06fa0bd459e866d05ad0b6616c8d4c8f8705e43e145c39ac623c46ba81bb0b8615f42bc89888b870054060869b0d3223cc2b185a90b86091c2ea45c38b8621ca479c55713b523c66b18e7d1aea06ec1bb836f07ba2014323898891530d049f142d985aa35a216bc0c105b235f46c882d71a2d0b6685e82d505b2346a44ac57911292286038823d2339225632386028b0f403c2c382f50cd518be0c2874f1851189e966862f1a7116ae2d58d668b771a642c38668863f16ec21b84391be506ee18f81bb008e4a8431348799146359c6b1902f19b11d86111820b1b51189e0dd84e521560c7c0dd8047012e139423081010f5506ee18f88791aea030444a876103763b7c8ba8d89114232ca0ddc8a90f76088c31387a50f4641cc85981bb000200bc8d28cc08c4f088c4788df91bbe18ec2c9862691e3088c91d48a99bee38246658de70ae20884393c41f0e4d1d863b0869b0b06180c321946a912b1d84060869b112a160c22886030c5a190c4548edf1b1232cc6c18cdd1b1e08bc66f48a984ce33cc652831719d52256060887f112a22a46c58e091bd223a631f83169153225406082690c7a3624450cd8300be41b244ac0c1196609a4666487f912a37e23d5c4df08b51d86060838106de09e422887608d23190ca08431f90f2358c4c48d750182228476f8dd104460c7c6fd858f0c6a4fc442a431f9ba2030476f869b0d2e190c3488cc508621eac131941127aa0a146fe8ea90e9a414c3a487a510fe0c7a3d5c431018233b476f431fa1520c7a348c6910f5644240209208914326246a888a1114703046a348a19aea10a431f8c6b0c7e10a43218d670b1e2152444c23905350c7e6ff831f1b4121e600a8d750d361a6426f8879038a16a411d856314f615f422a48799aea21e4439487d8416088465b4879997a09141048d570d36139434b845f1eda16942be862b11d20a146778d4a90e732f42ea486b8a8e1a1a42dc11520460d9c0cd485189fe032c41c8198893b062427f91c5093a1b32423c3471a8520e622d896308ad20ce12b8cc9078a0e146cb805700e61794418c72b04f520b600a83c504ae0b0c14b9019031a2cdc9f7802712de5022413c3c3279920361bc836b05e9) (ReplayFast.packedGroup 6 0x6e4353c8490d4e056e1d783b1075621d4497815b11b11a9e19c88290d1320dc47f426d8d12248c0dc884911260ce41c681c9038609b43428683101620741eb883b0e8619743818bb505f91a0e1d1891d056e227a136c33907a21af449483b10d060e8c174826d11ee0adc44c46898aae153c2b0929d0d1219a419c86ff069e1bfc0dc88490026008c35346ff9092224c39a88ff125e13e437f46a7826a223c35387410e861f6c381882f0d4a4bbc43746a790920fc45d882b311150e46288853684db13e41c681c310760f5c56480fd0e861c0c9c6811d0902223c7bf826d113d0bee1d186a6837321240dc892305f6220c48e82b10ffa49a445742fb85f621fc41184fb038e070c485886f115e2b7c487870d11861c0c4ba80af0552409444f42fb804600640af83d105f60e4419c88c705790e4627d838d10de208c1d78d43283222f217dc1c703860e449c68975023a02bc17d865d20221f6436e8813204a2162409c0230032057c0e2833928921a9c1d1881319a623521c8c0230032057c1e881c50e121f6469c889d0672512435383a30721227638487d91a7217940e381c31ff2216217dc1c305f6223c19c8859871a204c4858d4310d20adc42c4893998a1cd4975488f8392070c8c9481390260adc41047e7869e32aa353c1c903860bde17b8b3f05e91a0e1d8838d0392070c27d883b0d061bfa343c5170d9906e6424838d0aae06e42b08687111e24a41d887e71246242c2858893104620dc48f83f101fa20ec3a0856d0fb61a9c95c85d90cea19cc8f84893924607140e4833906660cbc09f8367078e4db443788c3286a069a447c849125222441f887410fb6223a448c8d50682208a447c90b1b0e2352446c4fd21dd220e3598b9490ff145496e48358e82400c3ed881e8f631ec43054391872220d41a08cc084d732f41358e68908b070c76c82690aba505478788951e1509ae1358844909b070c065884584d2399a16eccd506c20b72420c2bf05b920fe279934690774e741eb480b8312202a41bc38d27324e5a417c82f272e241240fcd4927ae4b320adc3c7038a07240ad9166903b0ebc1d5885c9037186414e47bba6061d0c3819007272e1eec47f41cd838a071c1e581cc902b141c3534811902a2cec41d47d5897a1f5204bc5570a9e071400980190386025c2e7824a90171a5c1e7902c8e6b1cd4405881e8e6b20fc42088ba857b207415e43919126204c1a08890857b22dc4668347103506ae0d5888d114e0adc45641ab8356224c158889c83570aa415588dc81af035c0d583bf07220d4c15e43918386035c1b3921b03550af64578887054e227a0d5c0d7077a235406b83bf115e0af4408850f12461a4c06b83a91186227c15f818307221c3439a882302860cf418882870355204606b83c312511d862799274857b035c1e0886e81af035c15e854f0ac219ac44f836f07c61a5c3b086bb0c5a332c03184110aba07140e18d911b5e099c1348cf91c2622542288e0d1bb2165442a476181ae0dbc1f1889f057a153c06b855d0d72180c4088761124218f443f48118a9e15843358ccb1c251d862f6891c857b3ff415e85570a9e174406b8887113e0dbc0e281c7054e22bc426829c857b1d8415e80d68ec30d4ca0a42bd910e08360e281c31a3a1d846c440d78a9e158406b820d1106227c452839d07420f6c335888f199620dc12282bd102120de2f2865119823a9c45f8123106e2112452c89f01ae071c0e48385038609a46a2488f8026008c0994883913e0f7406b839d074221244618013004604cc0e1888f104520d646c85ed11a5083606b820d1149204601180130266070c41a88831022223e091888e914b070c44f82691dd5223e1348e88841b035c0e381c9041a0e140e188ed1a8908361ed888f03860714106488f87b64eb444341cd81da0a6a06bc057205a0e7406b88c30aae08242a781c3038a42c42e881c7113e07347728641054e0a7445742bd838a070c77e820b1dcd035e15e888707420e74668855d038a004c0e385610386007ca0a809f111e4fd444a80d702023c2c7728ef91ea20a6c73a82d5050e2292668c3a1073a004c01183db21d6230c2a785610cd6070c88f42bd87420e742a781c50026008c2b081c3110e092c875866b10920f4441188c30aba153c0e281c3223a048c7458e9500ba180c320862d057a3a5a447c55d013e22542b081c31cd23c2c7728cbd27ea223c16a8f509033071c0e4839f058e51741c2480b903204b4405484182462102427ceeb1e1e0b4c6684837909e17b441b4cd98b7e4fe243dc3af076221ea66bc3b119ab1dec80a854c99a30b54975483f824a049c41f49138a1a051448948b98726506240ec8b9067a0cec40e48b990320d0445c48ed84d2227a463c557038a15840e4832d06660f2434348bf918e17b445f45658aca23b2665c923198b230c33288f8998320842f68828997b09ac1338ee4996f1a044934caf8c321ac2655c1f520fd329669781a6985f0b0c95d4c298d2613dc3964b7b828a12dc9034b618c0a4cca598c62921f12bd61df8ffc94ef12dc29549db81c200524b1c3a109fe38944b1819a931b14143ea49898d0219f416c4987896e347a4b1d0af10f2379236bc50709e21b5c3bd49338c52498a37fc38d19aa0fc20bfc17f0dfe0f5a496d0030a5d249e28d86aa923f)) (q (ReplayFast.packedGroup 6 0x3ce403d8e7700ca15f474d82d30b4a05d418c81cf1dfe00d46958ee8839f15f40e743199d3601ec73b806502ea0b4c2d28e3d021600b420f8cb11dfe0c642028f0d1156250a202c23b24250c6603d810b1c7a3a6c3938f4482eb35b4208843f087638f47a2802d196205d477f807d0dc21b7c83990b30816102429f848f00ee422c42e8f0d1dd2087c90142d380f6118a0e7c23d2421026620f90c480f73a6c03d807300da01d475a8e3d1e563bfc01a8ee9005a085466d81ce80f701ec7748099039f3d1421d922a81333cac03d8ee9013238f46b6885d1dfe085474d8175005a0174211915a813310fc915407b9e723a6c01a8eff007215f404c8f45087643a471e8221262e08ec78688ab05a610140268e6d04ce073c38c871b0dda1b9403d40999d3600d477f8571063222b471e823d008e0262456c4350e4f05d44a143199d3615c401c8411087e38f4795822102ea017c33f932506321b847ab8f5320e6457414c864104763c3449d8947055640da2b8d0e91c7a043411084511ea63cac2b882690e4d22ae0bc81731e8a457c74d4035806a3caa452c2670146202a450d23909a639b42288f528e9b10ac79c4035806a1d3471e841f1e711d3601a874d1e3a22062098f388e9b00d42088e7d0e9900d64408e3d006a3ce2440c02f19611d367a6874d1e9a107479c474d8ad6082c8824035841600d44408f4c8e2b399437440358416467c73b806d006a39b458481010e2a1d347548f1d087e11448e88f53048a15c426982691e1a00e40e88e9b05aa403c7ad4035841646847ab8cbf1e3a10fc8f380350b4a134c9138f531eb6190490f47ed8c7e1fb22dad0d910a50fee1fd85b4913f3a6c47987a4913b10ec2208f1d1c7a15bc018805f0f5d226617691fc9127004400681628fdb088c3f6489183160e0c59b488f967641444c3488b8762141ca0b4883935a1162184c3091dbd14be1c687410e86400c381852f02d606420f8c06703e11bd625786f490eb030447847c18a021f02423c389108d013e060804e90d3017486f4861867a39ea42ec0c12451216606090e290af03048f0485380ba239a41ac04323b120a61e68cae89070ef42414821888222823d0c2390f41207620e8d1083630dcc0d84819818247d20ddc57f037520462fc91e2901f03046bc48098182362a401c0c119651fe69bf8c2683e3086c0f847f1879a363222ec1eb15a10dee2c8845c858b0dec16247e9838a50f239ac0c1270508961128cba8b3715e42cd42e581820b920d8c38103611b6e28d89890d5916fe28c93de85f7454c4ed9012858f095c8e542a589e62dda136c31d0549056e69b852a826b033499d401b913e006c1cf81c7038609e406a8923038e070c1cf8279015e0b1c2f289e91091006e44f81c3003609f406687fc8037006c44f88df0bca17fc09a87f105621fe209ac1c3038e03fc40c8849070e0e8c4618135075a0ac449084fb2832208209ac1c3038e03fc09a8849116222ac69c87d70db62042099c33923b5006e00d88df050a227c0e381c30e6a0e7c6c9806304f21044228815b038a070c0998cef1af233b46cc41339b0633b46e6401b913e071c0e1826d02660ce400d85bf05f6200a2dfc8c3068e208a099c5bf003604cc1b383a9058e179407e8802826716fc00d81c5038e070c14e861b100613ec09985e51a721f5c36d8975015e09e41d188c30e621fa2099c1c7038a0a740c783d1026a004c01181c304fa3fe40578133118625d438487d92022197496f911e8b7f071c0e1826d90122122106d1070e85006e0e381c301fe21240e181c701fe0e34136801b101e4c0c3a087430e8e400c38185bf0e7e20a410684f50a1214bc298816b0a55203e0e68857071a070c0e381cd10ea336440e885c80370e340e681c30572006c43481b910ea21ec2df923484db0734136888700360d2c407426d8672070c0e380ff275a024c031826d067207241d18833112120261d393188037070c0e380ff2566006c0e1880910a64c0c3a185bf125d03fe1d380fe901307140e1833f0426087c1a288db1af235dc14b88c880370ae40e281c3101220bc1b383c506720cfc109821f058e006c46986471ed120be41a9302901307140e3829d05361814404481d878a420a40dcda31a9120660e381c31027033413c480b806a42940e947bb8aae153ca0a93ad0126173a0dcc1c5038e06e239ac3bf10311bfe26290a28d4f0ec41d688b28d1304d446f46838c0e4cca106c135123506e61e6881a82b70e7c10481c5034a0efc16388192286083209ac013004604d40ad87351996153c2b086691d31056e42486830372056c26383390a9e004c26284050d4e1a2441146a789f61a9c07e90cd15911a9e1d783ab10de4bbc46846898372131c19c8849106e0ebc1d883ab1252204c34288d48d0706e435384c682b7056c13684c78a9e004c0118561038604d497a426d9246224c424415b867206e4424826d1126056c414426d904609b433884c7037214442a78013004615840e481c3026a19a417e83670d5a1acc341415b82b61a22263c4c710f60ce42638849071a20dc3dd8860898f21240dc833910461ff49778b1d010a131c41b88f884db1bfc424889310921bfc40583b1075e09b4409c54f0026008c2b081c9038604d4334886f05fa1a0c49486b31959202e19c87aa8dff) (ReplayFast.packedGroup 6 0x3ad40408e3d0f421044795806908122dd43ac40819e72000478e803524463ba42bb803d21163ad402d842b04421eba028d1b50dc100d60008f1d1e1a00d471e805101023ce4215822b021625c2040c051006a38f47868d0f04563ce40008f1d08564ca2028cf2b1e1a00d471e822b082238f402f80011e3a00c48c6807e806b07140388043261a0a1401a8fc7022620d4208802701c63cac0508e7700ca014201ac071261a0a142d49357078a35b440c8ee900863c340e280011e3a3ad48fd83310592009c050803508223cac03480511cee029c736821f197d01468c28408806b010c0e280710b524d5c164802706f24c341e28d6d1ae23dac09d92aa8003020471e80511e9a00048748efe800300040288f4d22be3d140408e3d087e02647e3848f094e3ad401a8ee924463c34109845c813301447a680811c7a01ee12181fe80a33cac79c80511dd201ec3af87a705f101ee04c80511dd2020471e807b1e7210f47a284111e56164c000914d103a3ad473b8835020202c204cc0511dd2020471e807b1e7210f47a284111e56164c00080990f4642cc8a6881d1d6a39dc01a8eff038a21e4058c7ed1cd9026610480511dd215ac03d8411222e3caa028c00100a23d6c15182f30e0e04da028c07b08223cac2c980811c7a10f47a280511d6a45343af87a71e7218fc84340518b16020471e807b08223cac2c9800100a235b46b8811300de41dc05080991dfe08d40f281e705e20c3c1718385064e09349188e77050a461a04cc0811c7a01ec00081130e3a3d6c2b3806f08223cac38f82090436092478640819e5600040408f4d01323ba49118f0d1ada014406e8eb510b23bfc10c805d037a457c7a28179038604746b58d6f07d6108c0b58e7710f2005473680a10056020c36587c324ba1b8436f848b0dd61d248b083050606044405880b3072e09541b2416b81323ba40408f4d1ada000402880dd1d6a216477f915f1e8a108c9118f0d043205e43c592530e49037600080811e9a457c7a280991dd2488c7868179027e3cac253848f0f363bfc11b822b13d502667958221000202047a6915f1e8a108c02f802f01323ad4247816f0ef9026601a8eff038a00040408f4d22be3d14211805f005e0144089908b00ee3c340138bbb01421b8436f86e30dd641cc37887671e7205ac73b809901ba11bc29f82ab03a505ae0e28879244a39b2040c0811dfe3cac03d841100020ffc79c816b1dd208a40e8807500ee3c3473b8eb5103a43046bd416b91d23caa040c07b01021b8c3b3841120be3ce2040c1ff010201ec20880010b160bac43491211cd9020603d84111e1a08c42d98079000205ac73681cf1dfe093c2ca808110d23ba4372923d0421073e03d84111e56017c8878ee9045201dc75a816d039d05ae03d8411000205ac2d980791e1a3bfc12780811dd2070c91e90d71eb63d4c2b3863b03e24ee475a88791ced05ae7958f0d02d608a403b82d282d73cac786859304623ba4017816a845308bc7958593038a01ec20880010b1607447868229242e39b2114cf2b04520b4e75a816d045e164c03d841108a23ce47a987570cfd08a60008051022608a401342118f4e46ac7ad41d18466329a03dc001201e3d6c03d82110ace014491592a11dd23d4c31d826905aa074438c90730f5a1e942f985430b6d07fe01a8ee880f70b4c78682110002403c7ad856700a207fc03d80351dfe08e471e802f25423d4c269863b04d21c6483987ad0f4a17cc2a185b884532e6c84d407b83fe089c11c807a83ff08a471e81ff04222d72114c0010f42089e01a8efe8423000410482271e1a09247748229042238f43d08efe8493162c6534227844e0b4a0b5c0991e7101ee0ff8e3c8073207473b400180f63d3401c8ee904923cac2c98001091205ac7a284211e7218fc203875f0f4e421c7ad83e51db63c320b5c24900723ba42c590ba80a7082404d400180723ba42c5824921763cac12480391dd2014c0008e7700f63d347a284211e7218fc0b582090b7a0c643d1416b9e9a18fc7958f450842164c74d84811d6a123c3d4816b0ebe1e9c8438f5b07ca39c478644819e9a47647a284811e1a08b40bb89f089030f946898f5b1dfe120410b8b62880b438477f4319846a2c2477f42d3a4563ba2124cf2b1c7a092477f807b1e9a3a6c01684251961092601c8ee9000239dc03d8f4d1d360b4c7ab915d04663c340b9822f1e7210dc12442d380f63d3474d8f39045e00b421b8175a64a3caa01cc07b1d3600e40ba41ff886e3ce20bacf4d02ea41cc3d282230ad63ce43748f2a82eb088c450400180023ba403d8f4d04463a6c01c81751ea618ec26990730f4a01ec7a68f2b0ad6164c2db417580023ba403d8f4d044615ac22888a51cd9016631f8f38800301ec7a68e9b00b20004019802d1cda38f40ba858b00a603646b6823500e2435c6998f2b1ea616b47ab8de105a61edc2088d0a80b3162c02980d900f63d346b680591c7a07fc11a80711a663cac2d680651eae0b4c20891a51dba1d6c73687b321ae37847a942d3846a4edc2c4810883ff01ec7a681759dfe380c392875f02e9016603d8f4d1d3608bc0e7817302ce3c3475a81ff1dfe380c39286e500b23ce20ffc31d046601dc0ff916b1e560a142c684250fed073e117922b0822092479c41759e56207479c407b9e56))))) (q (q (q (q (ReplayFast.packedGroup 6 0x72400f82450036211401c82bd07920cb4197868502bd007e443805b006a026c04b4013838e070c04b80ff0d2e02042ab854f038a004c00c801f09fe14548cc81ab079a0a742fa829b0f760d54050824b0b9e14e437f8098814313fc009802302021ed204cc6a90fd1025e04c851509fe1a5c0c380230ac24b1c35980970dfe11ea04cc707014202042ae854f0c061b1404c40a1837250c49cf409b8196043204cc1c31eaa3bac134801a80fb1e343ea4035910e016c040807d124621bc01c834f11be208c46a8035125101f6443805b0a9e15843358923199602042ae81c31eba3b9c00d826704d2098c1cc8e6b1ea21a7444a87d900fa032ca0a86dd270a1fd2040c70701ad016e02d807b80f6035a02dc84911be1a2402d808100360aa435f81b9115d02060e1809880b7237c34481c30d8a3bac02d801b0102248204cc9231dd6006c040c26704d227a203ec07d076221ec35381cd100d01f63fa88e507760ee442f81cd114d01ee131801a80b70adc00d4059874a2562029c0cb0a0214840778872809f032c957403b8272065a01cc54f002600642b0801f0cd2187c26340378bca116a01ac38f1151002e94c82010d55001e0ee8610800b0184051800a8003001c7a680011e3a00142148f38800b0014000804f000e111a002cf39000a3bfc02980351e5500160038f4d000a164c7954005800e3d3402c800500a6000478e80071e9a15a48dd400580a6000478e80071e9a15a401b8e6d007a3ba411a90d71ea618ec2dc87a321661e94829803b1d3648f47ad800507d20fdc25485d91eae3cac79c915d0071014e03d8e3d000e3d3402d80531ea6020477f807d1eae08240038f4d1ada35c486b8585008a418c73681e70ff609c41168f0d1e561cd418a8edd24620a5473b4081800e085c7a6407d8412001c7a68d6d1ae208bc10b8223045a38f477f8ee91e1a01143fd820480a708240038f4d00023c741178217044608b431d8e3d1dfe3ba478680531cda41643a98e7722ba3d5a029cd6d1ae209cc1028f571e563ce40038f4d0b1e00041fd8f1c809f013c71e805300f7001c1178f4c80a73cac0008f1d009e38f4003945b1e99013e027805316b9013e02980071e9a3cac2c9804f1dfe000478e823504723ba4786807b275641d444f407b9d6a01a40038f4d000228e478e4053800e3d34029805b84463ba2029c04f1dfe01c4022805280a30b24968404f800e3d3410b8f2b1e7200d60038f4d00023c742b48714800f001c77f81ff009e014401a8e3d00023c742bf80451e56016c7a2844100f63a6c03e83e50136174c7ad806d0b4a307c73b875d1ead01f601a8e3d00b63d149008eb50882013c0038eff1e1a0ccc1838c2080f700d471e805b1e8a480475a8441009e01440038eff24463c34199830704262d2202dc0351c7a01447958dd70386013c0038eff00023c74256807d1d36488c91e805b1eb61224253857308fa1e4c0378113106a1d641c1905300f501f6795804f000e3bfc0008f1d21c21d6482983f880f7228c736405b9e1a001c77f80351c7a014479585a11bae06ec1d1804f00023c746b8923d1eb611f42618eb50fd639fc8df91b080a300d471e800700f63bfa027c0011e3a2204795403580023c743a680071dfe085401a8f0d00023c740038eff00a201f474d80811dd20904027805d036615bc02d408180ba15dc10781b280fb00d478680071dfe488c0ff405ba2863d4a027c0071dfe08547ab8051006a3c340038eff00ba013c77492231d3616d48d14051806a3c347a280071dfe3cac028804f1dd215fc120821510a63d5c2d291430ba622747a940519e56001c8c08efe806b00d479580071dfe086402e80011e3a00c486180070809013e0038226806b00043a68f1c800f000478e8007047a38f43a680011e3a001c11b8ee9006a2dd43704035806a3a6c0008f1d000e08f471e803104763c3411b8ee90412071491785c11cee3ad443c8cbf1cd900d60008f1d000e08f471e823b1e1a08dc7748f3908560892003c0071c7a000478e80351d3600ec79c842b00a23c34115804f22ba05d47ab404f9e72001c0288f0d1c7a08ac027810b126d01460038e3d21163ad402d80011e3a10ac02780351d3600ec03e86e120a6307c7ad80511cda3f4416b8ee880a3000478e81851dd20bb4336404f800e38f401a8e9b02e6059c786908b1d69001e0008f1d006a3a6c01d8d6d10323ba402780071cee39b479c80011e3a028c2bb8267215a042440586ed043e1d44786818505fe109c7a24007809e39b46b688191dd245747ab8f3904ce000478e8637000e3caa027c0710082128473b80411e72013c7958eb500c2000478e8d6d10323ba42bb85a926ae0c0403880351d36104c0288f450882026a028c48f05cd013e0008f1d1ada20647748071006a3a6c8458f0d1e56104c02080011e3a026c2208f45043e1d5201ac5a9038a35b46b880350912013c71e882100e24d5c0218f45261a0f142478113106a0c8c013828304ba0e1405681952135013e79c80011e3a00c4215804f1d6a016c0408ee9244648f47868f5b02da15cc028807c8103088479c804f1d6a016c0008f1d0aee10ac01887ae809f3cac6b68077009e3ba48458f0d0456044c0008f1d1e7210ac018805f0c5e39b4024807f0fe61b8201ac0011e3a00d49118ee92116) (ReplayFast.packedGroup 6 0x29ea247c66515dd122e19e88408903005c0068138863f0c7c526447d92c2322a203c40714910c164b0830482fb049c0be447b878a4b0a214c25708510a4e1c782932605064e1c9819288df152c8e344678d7a4d32232c40108b102fe05f904c88bb300c3328c72887f1ad496944298c521fc40d244278e062b4a209c3c11aa91026329860b0f660faa203c347180510161ff845487f715b433387bd07050fe60eb8ff882af19ec3b68382800b055c00243ef82ae12a21f6c1570da100260ab800887d7055c3b143e982ae15121c1c1570ec90dee1558ba486ef048c0928bf486cb0ecc0a18363824a3ffa19ac3c90d664c6a186c3a506190cc627d8730865b25842658f2e81434e04050432789ea2ada191c34124850c7e25e8c76863303548244315828630aa186c4ff1c4a066c02481c9878e07240538f78860f0ef41a88d5485ef0e8c0eb82c305ed0c162658f4686070e7c7c8834d0102077c94542fb89fa33ea0e9c1d305f318c4837410f80c2036c019c70302ae0e6c27d938d0326043c01986c685e70eec34a818320061f6c186873885e30b0c1a7933485cf13ec38087cf1b2a34e2171c67100490b661e4868504d10b5e96693af1a910b562e3865085a714840778464857b092480441f18d0a20a20abc15703e2245a134c51f04d10a6e28081870a3246e43e084ed01ca03ac23b801a85070f0428e82830abd083605981ae81a308342a640bf817e034400d41f1853607c20bcc3cf02f10a6e41284bd11f508d6302936a802b03cc00a41f1846a07c449284f30a0e1a541f783eb07da354c7b04235846a2492141c1750d9908d649581f1046a21c458e87fe84e70f0c35a905a84d31ab435886170d89093607891d6846b142411a424981ce038400d423583060fb41f7869309e63d82113c0e725d908461e391d2841f13cc29541f1922e055e9a681571096083c0f8824c841f08d41264157849a1adc0c784ff02ae3dec08e892b044e093410788fb124a13dc349821107d20fbc1f688ef10e212c40c18268844f089c48642358d6e24aa107c2270a16143c421815710c907c60c08695044e0844477890d104a09cc285820f10e242bc09f892509f607c2113c7ff0a221a3c15e8181049a0fbc1f686b70492089c48389010d2a08d41418862846b1ccc1264227857a43ec12682490d6e060425683ef07da089c14d89310ee21a5439e850f0e6621da113c18107de0fb434982350ee21cf43998226857b212c12692c10ffd0a8e3cf87cc853713e487d84ad07d20fbc24281251055089e1138870852b1adc29d424d849a23820f8c3ef07d607c2126c7ff07de43ec256824d0332256408e8925074a231418f88fa849b43ec256824c8507143c39e87cc84e7243425c882484631a8c180823084e31a2c000426989b21212126c24d1095099e093817e84c70d0441b424d91f620941f483ef047b13e40928705272d0846108892484631a2c33c80008423093425684c5047a084447d823107621314256869307d20fbc1f583ed09ee2434412884b0a16335427f88c522ae047424287711aa61cf2108c21111f621c448688251256212c28b83cf26fe10b405088c4847b12b447d823d10490936108888d10e1092627d84f9120107c60f88779093108f627d83e907de04943828d9a846308c4470823789fa465a11ac4fb07d20fbc2428125104908c64708925046a08dc28b88fb0a6e131449584fb031e060448688250a1608c211bc21110e108d6108887102ae212a118c69307de0fb439e87011b36212a114c0d903521c443f193c326d5089e287892a844b0e3c9814219a6d61aa48934211a1f60844412420f8a1a083c3bf8713004108462628211121a12b4286820f0efe1c4c56f8145043223ec277818307de0fb461488e3232e4f9c49842198a1a083c3bf8713030607c41b18d0084231314108850d121908463bc84ad121a083e1f783eb028a1262102c26f05c907d61e281f5053a20bc1bc8339266907fe3c2880083e7400c3ed881a83e30fb41f7872c83cf0f1496c41d387360dd20e8c4bd0ef60c7c3eb84d70e7e1f520e7c1cf067a0d045f541cf943a0cec51941cd981231e43328c9a8393145c05986cc802b14842808097038e0ddc1b786cd002a066a0e3c18710b613b20e2c5ff2091070e4498334837b0e9c0ce41b981da0a7a0d9c06b03e643820d5c65b09ba116a0cbc10126f5065611181d48027004c448418580261b6a0bcc01305f505d6009887882d7004c30e4159802626220abc01312c504ee009882c8173004c05c40c38026030a00ac01300290446009862081eb004c1bd40dd802642e206bc0130be102ce00981568163004c2e140a3802616aa050c0130b3d026e00985908133004c07a40978026161a040c0130b0101ee00984e880b7004c26f40398026056201ac01308cd009e00983828047004c16c401b804e004e03d8012803313fc8cc40138026006c15988de8027016c00987fd0102006200fc5cd25f9006600d81cd11be0aa44574013910e016c04080350026071c0e1809701fe15742a781c5003e092c00c860303560f3400d829b197a04044268e688033505404b8081003201641aa4019812e070c0e2824b012607241e48019066e1a14267856480330064011934302bd007e443805b010200d40e381c3012e03fc0e280190046)) (q (ReplayFast.packedGroup 6 0x1ab61ad8f0f0d5720041a48f068753050c1d983a8887f146c21f46a7869a439a34ec3db07091a261ce91948cff0e8406480ff149e4e3a33dc9ff097a2e7a335c0d9027e45122fec5fd249519a62d6930e8ccf1e0435d45558a322c6a0a7d287029d05a60b485548a5f13d429742dd868e0b72306c6b50c1916e631e85b88ad712bc4c641b38b4206ca0cac56b032907fe1e881fe846312241184649896610b22c8c3af0b21065e00789ba80db01b40cb464784ae3322320c239121118be1e287e687df15b41f74621871a20ea30ec3af19491276288849c8be70e6c989413b874604ea2ebc3ad075e2b922e1c3ad07620ebc573455f89e6157a2c2c1f30f19157e1c7815a895713d41c6815a89430d1c1c4815a87c31f7c38682d68753048c7ff414f829e28ea12fc2b1164908d6077939e842f0aa44c241c5855227f204cc4bd155d01ee25e86d6801f01ec007928900f6003c2928217073e095c2ff827b038a034c30d862f0132069432580fb0316215a10bc52500f6003c1df839f0d7624cc31485c2819f43f444d408b8f1e0156803808a801f01ec263800f281e0ef41e083a9019e130c02a8201846a0dc20a9c37101f34ebc988400f80f6130c06784c7039e003c737852b0f1a1f6c7fd8055046a080202ac05512cd003e0e7821700f6003c1cf81890a3a0f042af92ef0d9a4dfc1ee92bd02a625e412f86471b26483c25081dd01f24dec13e425f8c3a1e1a10bc07b001e0e7c0e7835303ae3ff47fd837304be09ec2a98647275108061b892cd07722572067c07b1952003a005c51b212e002a007c201001e01ec1cf8217269e0ef41f084ab069a033c2c24217801e25e42eb82011e02003c9b58549042e3d3a2ebc2010bad12ae9a78519235e0c74255424f954e3b7a100c00f0a4a093c35d807b0a3608049a286850b5a4c3c01281ce884f3bd410a8e3285ff3cc410b8ef2849f149435d807b07861464007839f098e25e41ee824f084e0bfc858944100da46e2213cef50b8e082c9b892471dc1093e03d83c3001e25e428c878726e229ec2e8857f0be615f42bd870726d6073c22a80d30d5249dc26e909b0955022e946842680eb181c6634055934225342a190ce801f01ec0078d21039d003e03d839f256a01d48dc807b073e149402a83d90116003a02ac39f049d003e03d91b900ea1c1c208820907b20d4c02a800f287e2c5c9b590eb249e451c320405580f60d4c383851d0d9a054c04b80d303b2100409b805480eb01ec03a856f873e4ad203ad1b900f60e7c292807500da15bc1ee83c30782188484e4075a37201d42b7c07b06a61c1c2b746418ad200047478e870f123a2a306c60d0c910c3e18782788c5717742d286410c5519261e181848baf50bc03d45c3834a204412b851903f21aec9a287f083f3095c2eb942903f2170c04c453f8a3214fa317d0f916624e1a311c4f3219d18862ff86ba8c3b51048584617897a30922fcc9f1097a2d8a2f9c579280517c61bc811b061d174e28d93448ae711d42b9424f9b6e0f720aac6351e690246927824e80eb14640aa80750122117a0aac5d308be16b4048405182aa01422e9d0690b13093c2c482468123093c123857f1ed9022e0458091047e174c87f90d104f1174e28c86cd02a6025a2b3c9d3097a2ab2109c5670456084a2e3cf3d042e3bd22e1ca99004517063858d3884373cc4782821b1de504f638690030e06401c3c6813c8b7b16e47f186351fd516e6318863b1fc916de0eb928b204d084e1098e4680f701ec4d345b587361f7c8e787e28b3f1f548288d9a8a8b110c023844885030e8c14044df89be1afa29fc5810131137e29293390d89100e036944080f7167c2019453095a1c1c4aa807b0a7e46e497780d909bd01ee9a1807b0a89100e2cf84ad0e0e255428c84030b6a4bbc737852b0f1a259458d89c28b6b100c38389550a7d100e2cf870712aa149420184ad12ca16ce8dc80d919e116ae15889908b3f14942cf86bf267242dc2cfc4c71e8d15161ac8f0f12da15144bc415982b2249a2cac5251a6116461d883ab15f9135e311816b09ae492a201d01301e6100c069803922a9100e809915501e600e41e786c504d24264340867d02d6135c20141f18a3607c2247c48f1651163e27a84f1153916262bf85ce8adf14942b745878c2e4daa2c2c1370ad23a72218c9b912ae2674a0d89c4882f1614218841719d110c679284311c5d16167888f17084a38b22c0c18b277d15ce22f8d5d02d515be268856e8ae31b1484b456f826e25f47498569929e25444a28123132d159e72682151f05073e4e089b5133207444a440f581ea073c60e4565941e158625e8bc8891f123c58840f5839e158203dc617224632dc33e807b01ea17243244561944a0d1c5ef455d83a2311a2abcbeb18be1994623454f87621e346bf87968a8b0cfc49f4543929a12f44dc453f898e270c283852b0f2e1b744d389c11292334c4cf44f9936a2704332899889d313447a344df9cde14ac3c6900312ca33c46a489aa898f131c4da44d985860cda26bc6010bf2008a263c4bd1291130e27984f1136d12c61d8854c867712c4514833b144112c61a0834717c5074609381d0895311d489341bd94ba12f464240cf874e137423b81bd0336033c09c44a7868e12f40ad44a186e64dfc1874201a53208044134499a6e2) (ReplayFast.packedGroup 6 0x4b34630420184be06e40508b190a462c141d6933d2672080459543a5874a013c34c936b0bf6026a01ac5190a02061c292933f267213b422f86bf08ea184c7a3809b006a101426845f589ea13c453445f385522b72193c4f3064d17be27984f118fd148e27984f116250e961d2875c88cb17b41cc875484fb033413e425f84be323c0dc825f0562314212fc1b904be148c02c85ef05622af42848ca118fa17cc1548ac7175a0ce423280cd0b6d17be97f81b9076e2a7c27a85c3a62215ce06c91b884bf02840dc825f160915962b282b105522b6a2b2cb0305562b522a7c51b237213b49d085728a4726ec0078982811718dc31e883c80c30e8c045820e80130ebc1c7850909e6083c6789207057624441b8878f0a9e01842f790070012197c41f41b983722eca290c5e90dd50e5e2f2804e837302841cb8a0f0aca26449608a8109ea2b94284839d219e14ac5dc81b90f1d13be1a98f08882713cc2788bca872f02841cb8bc1141e104c06585010aca2b942848bd9041e1e3c803803709a9109e3ea8bc888272b940b48a80879f0adc4fa439781420e5c1e7800f0a4a515c18243cf8aca149499f93390d7e0c147a38d7309a2256c4b485cd0c9e19445e085fb0b8646e428c809b01b211d498884ef09d90e5e2928983001e198a0dcc2c3069a367c5ec40a181421ccc0dc40a1814226420dcc0a103722f02079c0c302190286050873301e509be08b8135047f08fc94f40a181422662098ca910b3e2fea079c0a103722faa059c52107421e0c00a936281571e3c2b540a181422c7405086090156104c059800f073a065c07982c3069a0e5a079c413079e3ff48aa800f0f2a510c1e78ffd0a4a132c4b0842713e102ce80980f3079e3ff4291937f22aa003c1ce86970a4a04c406b937d099625842fa80b3271e1e541378e4113e1104e1ce8c991382065c4da919112a50e5e2828961288e14ac3c789d51b3e296a055c0a10c1225244e080ab26720e5c4c240aba02603cc1e7852326fe0e740ce80d708260d34055439792a60e5c4da89bf0efa4e52304c0a10c12003c99c85250cc71b141824609a672260a050c1b90de202843998059153d028637881b90142269a0bdc3b9096e13cc1b886091a0a19cc32e8663254e04740bd40a1878202844a942838cf2267a0cec5011ef60a0c0ce46f183721dfc37883b909ea1ccc169860525fe0dc23c0c4b7095e29123bfc9c30a0e27044da859f129105e606581990e2a05e22f1c0cd0bfe178c09a477da07a16ba077c0ef2371156615882ad13dd02ae29183cf26fe4554449861120260e942ac80ab12f50a1e1438f9288cb0ac41568b7281cf039c12480c308c91c9e066872683731dd40dc45418a4211820dcc99103722662020c041222506e62a0821726ce06e22a0c9c1075a085c0cb800f074614142a0820f0abe1e3c19c805512a512d629284b509911de62ff93528e3b14141d5838f09e60d0438e4117819a17fc441813481571a5c0c4811701560e1214ec0cb021106c60d8829c8eef1aec18947718a0239e23aec5010eb90a6e280829a884339749d184211ca91db60478089003512e625c8c8a830b0dcc12d818484b31db412c8bd1055a2daa3b6cbbf18aa0abc5a94767a60211f23b2c581018509ae22c8dcf04d5169e1e38227035e1d9408440b181e214640584483869a0b0c9e785d11b02169c24147638ec63272106c3c704191d960a880c28ec71a2c8f780008ea704343a980c28ebf024c083475d85363462058d1d709da11d405844b9897231a23adc51f01e24f6a14dc0cb053620e2358c0eb003519a61e4907f242a19a4358425985720ac459c41c184b24aaa0dfc1bf03821ce23abc67914491d56303883c838b1d540e28a308eab0ac415589f88ea703ac970474d86a244aa19fc33f14491d264f9833f144d16de0eb90270b6e2cfc40641f383e61c02097c3a522ae04bc05c819c8e6b4cdc95c472d81d218a4231472781de042237ac09322c91b6631b8f4a8c3f0d6c368835883ff07fc5194261a5962972055c0ab04c113562799436893712dc28383b50cf2126c26a8f628a5b141c38087030e121f6c3c787d9259a5004296449b9b0e051c24d44858dba12c21f4c7e10db2407a0bdc4b708e60cac3c78773090a1e4437e878d0eee34143388675242a0fa409f875f0dea374c0bd432b8a0a29da0dcc2b1137d06de29188290c3203b40dc832b036d02ae055861e860b1494182437786ee2a2c0938aa88e4b439c1a984288c3f1a3490243038d2e0a5c12b86a700264a5c362402587921a5c1d182c3030e0e1412c9321069a4d74181861f004a01dc83f471f8b86153238ec4b702b51c6e161834f03ae0bd49da904a810f03241a781d7204e203412c80d7010e07ec95443838c5e2b3a160c2c107051c661a58b4e893719e424d471580860432264c4c91e8d1c4e04481068db703ac36d470b87762dea382cd8715f51bc63998c608ddb0edc5bd46eb8ca60fbc3df46e9a12e07c43624171875e0c8a0b4c38d09ea14241d781710a56056c0b492068dcb413c2d7417d867a05f2371c09302191b6e044810a8da30f1486e453184ae03fa14fc0e301d2006a0fbc1f7053d14be1598b4282ef4bfc8678c1c82e30e340bb852f26061c040b8892c82ef14c41c6852f02ee4c0a365c35915c23c3a363c0f125c9))) (q (q (ReplayFast.packedGroup 6 0xfbc230844a8583165c80390110ca6401c349839b1a72404429387390ada176416044618a1213cc295878f0f1a0e7423082c30de60d349308d9f1585118628484f3219e11842cf8c2488c313cc8678a9688970fbc02a839d004a46545368b1114f2167a1f7c32d1ff60fba201c14509963b3a1f7cc8309e212f48678c3887bb352440f821901b20a448eb432d804a2ca212ec3ef0f61038e279839b07b902f616a8a4880ab01540a7832d00aa14942744055865a0154166800b259202f437a867b25fe0acc2fc40bd865a015479d84111e8e02f40498441087a3d3c7968f1f0c7e164c42a8eeb20c6219c26d8ce6817b0b34005916500a902b612e80e3017a02b21f3c961037b009499e81bd0776066a196c055059a002c3ad844a83df4d6408541b381e246e2033c16119c20b5202ac2cd001606cc82e82cd001606cc02a82a512c10156166800b0a4a015457a86c480ab0b3400581b30c520094292832d08224dac02a84cb1e8218dc1f384cb0f8e18a414286c51ff6118c0b093610d1a49548b48eb11e7a180c82b8ef50b8e3cfc7a180670ada07ba196c4d1013a17547a08e331e7a08bc19643e7859a002c29290e70d890a96314936a836714941bd86c3098e3d1c2688411059a002c1528301060a0a141f3936b1e5a0a640d98f0087cf14941f342a58a4a0dec36182cd00160a147a384d108220a94104846108ea100c78044758a4a0dec3618305059a002c14c936a880733bc79642a58a4a0dec36180250d960d64787846101b20a94115821f1c7e100c77542a5854a4c4467883bb16ad1186292837b07cf1b0c8dc830486f70b3400583bf073a112c1f1432d8c6a25da193d3f70f1d0b8e228810885c3107c7e742d589121a2c00080958eae2972038c07101290a1e1118f30840317142e5802280ab14941964025859a06d4005c0551ff60a1c0128055001606e405092c113ca0edc2448961288e08049034287804a002c05089e5050e400c3c6856b0a0a12244b0852b09e6290a143d1a7127d05360a68b12804b002c02a81b9014200920bdc6970a3e13b20a6cb0f0b5e2b5a012c02505c21bb2012c39d004a148c195878f200e053403083bd05860d345948d9f14da21b45888b2b02f649d49b38adc829b4e6c01241338912149426584b702c21f4c7674025804a12dc58884f102662c92030c061162a126c57b40618ad61e343ed8705165500961ce8b2909e60cac3c78773200e01840a682c3069a367c56e8a6d263a009408e865d090e2c420a6c4890a4a132c25b8161029a0a1c57b81471d610a1e8c88a6c829b13cc195878f200e01843838adc80c316bc59240558372002c02a8061075a1414244896114b613cc107855f0f1e0ce415682a9200e27fca1b93470bca19744c789f080c328cc02ac055001606e4050814d00c21bb415682a50dda0a1c3bc944680c305341d684b70a0a148c195878f0e061dcc15682d50e0e0b8c589806114d10b8e1d1939714de298438e871b14c90b562f9814d960a49ac37640558016141424481b901420b5402a8a33075a053415889d314ae4074030414d94660eb417182b10bde28fc2578947240e15640a68087186d0b8e15889e280ab0b8c3838055288e1bb202ac3ad0bea0cac1588a6b00aa2c9a171c7070b1e1bb45838a6723222bfa16ac00b037202842b281c5050f0edc68090030f1a1bb42b584f324d60aa45d0425f988a4d546254201829a289201acb1b0f19002e0dc80a1006a002c12f828716324e6c16a83b70a120c9c100852b0f1a1e3c381900705c625d469c80af0bca324c9918b1a85c7481c09f8a4b192a433c7b182e318590b560058ab5050f00d4005821884bf06e405080350016097c58c8219064e065c06683b704024b8c988425f8372002c1bd8c8e84334b044dd42018a4a11f2054d00707c1002e10080a9006a086496081b9076e002c0cd847480171ad428d825f07ce002c30685fb05aa0edc2929447029e13441434219837211841db8219033714240cd81bc843314649608219076e14240d493110e2213d427887e315664b3c5564461a5820edc2848461095612b48dc936b01b206a43869003200e137433d80cd09ae19f425444dd8b5e0b9c2b344aba58211d6a2385c288c30edc28491b901b206a4801878d0956320a1eec52d032102a601a81b9014202a2170c4f3045313c4641421981b21182054c4c301520edc2e185090a86066e11491b881530f0c007851b14e21a5c1ce8219030e1404826819b07ba0b84054845e84330edca23800f237211d406c8219095a4c42143c287262112ae3ea8a5a88eb1a5c26e84eb0a9d080601a81b9014211d410092c10d1227945958b2914da141c2cf8b1088eb02844b2425f873a13ba100c965164a080412f8b2915ba033423a82af159d11d61a985b684bf4b04536420185562c92099c075165501561d1838f0f1e1e5c099805480c312ac19c8060827b0e6c09e4035806a080412f81b908ea18241938961076e4c440d080d9273e324a304c2a926ce2e922d9c4f309e231d223ac03518a11016280804f01964a8a01ac20104be06e4202803508e915ce2b981a888eb149499c86bf288e16cc23a936b032e17fc066908d23ee184c32886f9021900d69b3803508eb0aa433d44058372080412f83b70b0e14248dc936b01b218140d487110fc6) (ReplayFast.packedGroup 6 0xc0a06bc02109120c1411a84f305aa12dc282852b0f2e1b744478021153e1c742a68a97075a06dc5404021846a0e5416a84f3096e1414295878f200e1a842f2804f046a13cc16a84b70a0a14ac3c69003111e035c53680211585035e399823509e60b5425b85050a561e5c36e888f0c924cc41398aa301ae1532139c4b1153908d617c823504e6317c16a82f9046a05e4191423585f20b5411a888f14de211c9cd8aa0860b1ad41824235846a0be616a888f05f20c7e9608ac085f30b3416a84890a4a0be406586bf063d0c8e4238b28863f12d437186ac85f30b5444782f8860729b44238a9e85f32b0c16a9447096e14142958797090a2a7a176c00903724d9c15489f685ab002416a8a1c826b509c09a42e5a6ce0aa450142d594b6065c520429d81da0a72137c0cd0bfe09bc8ee42c1895e01d214bc197147d02562928c310d860d5407a80951f650a460dc8bcd28362f6a140c5550e01099658e8b0a84bb0ac460641e38c7e3d3a0e9d0a1059504d62ff8135022e03348fc41c181761ac2045c38f09e6142404582f906e906861e292d6833b0e74241414f92d61d9a08bc11703c504ae0a784be82430e840ce40e381d646e2005c2cd001502ee05d81c0816f0eb40d040b589ea074a001c0b7000602d2002c5090b6a04f41cd84f101c643242968d4927ce0484095800512e9083e1c984f1025a07da0fec10b02ea04320fbc509064e14aa0fac3bb2622124c83841778a0e05da0f8c33927f906fe054877a837b176c30586d50f6d022e279808a8337400c2b9419791fa15aa0bbc3b102b505a6966860503e9009634a83bb037e00920a0c141170a0ae45974141856e14ba099c3c9066d041699880a081d3085c4c840d7875a0ec4542406780ce2b0a063c0c7011e0412033c679152d0186319878c804b4f9c0028d4880130024166800b004a149403086a700ce0c0c35f40678d4e4cfc90c4061804a00241d182cd0016095c9418009059a002c01292b300c214943628009059a002c012800f0746095c06680e9204e09fc2f283591e1e28cc3a483d514ba135498f8a2480c30024166800b004a0e8c12b928300120094166800b25660dea02dc0011d5e125c790402580120b340058525004a4cfc02d829709be35ca02dc009032e003c16a9339001e00240cb82d5059a002c82e90b7004b00240cb800f059a002c87386a706a610a416a400f801e4ce400482cd0016003c34b8525004a0a5c353932a804b0b34005800f0a4a34c4004800f059a1c94005400f80120e8c166800b04ae00942928061250617fc0cb800f07f20a044d78ff91b26016c35f8d730da2019c365405b8c2a095c1df90e70d4e406417282ed05be1a2c2b184eb0cb6016a030c00907460b340058257004a149435d928900c2035c0cb800f267e019c6b986d081af0024166800b019a2cdc1d1825704f2030436880610a4a1aec944813302d205040a780d7013105060128009059a002c0668b370746095c13c80c10da2149435d928900c204cc2c890270a120504279855f219e0d2c5a6414180c21494166800b00121aec94483a304ae033459b827901821b440998169204e187c5608c8301ae13c426890cf0e323ea2099d26b02ed018629282cd0016009400486bb25120e8c12b80e9032e4cfc6b986d100c103a6166800b004a002494483a304ae033459b902704f2030436886ca80ab1e0418f400980aa4ce41f3800881af02b48e080cb01ae03a43894009826601543168025059a002c14280092672066c4f28655030614ac52e878f0d2a0eec80383711ec6165c52d89ff07320aec34f85270bd215b4204400980aa4ce42448133004a279452e81411466290452d800913fd0506099802513ca29740cd82cd0282002a0cdc4f309e2290a0a0c5090a561e343ed9003077e405c40f8291051e475a099c0250266050402a82cd00164cf44b0867b0a120ebc1c583230c2e07c40cd413382664adc0a0c055059a002c0de81830a1205040b483af04ba1a4c279838f041e157c8678cf116f6481c3c783390696036409f90070a4e135441f815703fa47049ec80d7185e30ec5a6861903ed055e2b6891106e2165c32985d902ad07f654b81fd05e229d212ec1bd028205a4166800b1582470411481691582433c67880d927b2035c28483af240e04fc61c82c325760ce40ad838b175d07f654b8ac303e22ad20a0c13300aa050499c8c60828306f4284826509e614ac3c790070f1a400c86781830266015431682cd00160eec38583711ec64f9c6a486710b2e04fc0a080d904ba47049ec80d703fa2e344658c1907321d8429082ba84bb401c38182cd153e09745c942658266317a12ec2c112ea099469c41fd878a07f426c41bd80aa4ce40128b2b065a04cc27985070a561e5c36e8025059a002c5828add1222334c159867107062bea099c055059a002c1d98133096e086421f81bc82673fec1f7813307660154166800b004a097427990cf0a4a30ec35a843f04320584201425d89e61424295878d0fb6400c1df870b07ba405a099cffb07660154166800b004a097459586b5087e04cc10c425d87de13cc02a82cd001618b401282850a0e14ac3c7900716222b744368afb073249d41da82bb06e23d8c2f4859704b90ece7fd846108960154166800b12c2185c21f83b303351186166800b00aa)) (q (ReplayFast.packedGroup 6 0xa949608a1280070e54001819b037f27340df89ce833713cc960804f0bca1a84803897307c207b2001c003052d059603e800b02ca07e4284859f032f0444642416580f6059403e83b70016066c088823502224b049b3804f0bca065c5f782a91715066e08889d902224b041728a3682cb01f4005816503f214242cf84f30dda0edc08881f517fe2cec0cd870083f30444510941b1489059603e83b700f6002c0b2811103f208d654981d1156507e6960804f0bca065c0888bef056230420cbc4f3022207440688c4a82cb04444ec8a5925820ac451b407d80f601f40b2819703f2002c11a80210a12097c602803517f9097e27a83931676048c0fb870307c23aaa11ac02104bd07e627a800b03f2097c11a83e10e061cc45fe8075181d097e5258a43143e50741f0423589ea0ddc11a8bf500ea300211ac4f507262cec0fb8701097a1f6c9678c7083f313d437681f914360b0450a41f989ea1bb40e58a40832f05940058111032e305c64384bd041d07d60888c0718ee0154107416580fa01ec0b281f50042275c2848ab1006a2ada0fac16500fa275c558944700ea2afa0b2c07d0297044456140b78712129a03ec509076e052c03d80b7001601f40fa816502224d9c28c8b1b0e820aa438f8b8882cb01ec010800b26ce059463a85b3094e30120fac0b700fa4d9c1548a0080fb008496081f518a6142428c8c49163601f205bd2c10a12002c05b81f9046a097c1348c0f0016114c3f1873f0faa2ff2134c3b70a120e241a393d3275e4a3a12fc509056216143ea8c70846b0ac452b41f9a58207d462e8c4924d601d625e807483db14946278c410f7207b20fad2c1146902de0fa80b70e16211c0a284f12666181c5fc40b7856228fc27884af016d07d624481110a4a1ee40fa870b157213c438887e304bd07d65188a2b03db13c403a414b80f6002c088814b032e305c28481110e3e1d1c39f87d5190d065e0888a5e82974b040888c6280f701ec4b241499676223c38183e1179d036e0888a5c810704441488a84806b1f5428c803480f7036c04181b9131624ec03d899281070eec04189bb0776130c2638152810700242618b7b046a020c4a240db822226e44e2800b129a07444ce4083832e252a01fc111165500ce0dc8a05178607445de400389e61c2c0cb83950d2a0edc28481832192181c23282a100ea1f7c3f087e30fb64ccc41e84690926124424690070a4e052c0a481f50bd6179c31c873b0d3e036c22686f70cc200cc37386ef07da1d441f5800307ee168c14681ed0d9e020c16882cf007d05e64e18111801205e408893dd014104460bc8aef0a120b5408881f9004205e416d838f04d205c4601934317bd0b6e0bc8c12846b08d449e41f982f22662088c1f90222165216ac11102f22faa0fcc179037207e4005825c854b0ac450d426982f228720fcc1790222002c5f541cb895e083a06ac4f30a0a0e241a384b706564c7406a855f0f1e04741b0872f200e0b6c35081cb285906a649c81d11301069e4d4894103a2268a055c703015505f608a813882f306a40fc8179034e0c8c0be4229872e03420fcc1a702fa07441148269068e0b340fc4229834e05f40e88395035209a41a382290eb626ec4238964845313cc2eb911907ae17943a3873f0656013c4dd417d854a2ca416a81a70222317c1c48347054a2ca411483ad07ae1d1437e915525de320c09f8c39097a05f2114c22905ab4f745ec42298222317c64884b70a0a0eb4114815a854b069c0888c5f07121494284884702e2324416c8c3883f3044429282d903f106a616a8b1d05aa1d6c0d381a9054a074427985d711722aba16ac1a7064606a2152c1d104d3044462341a9834e044429281a9288e2b0444788b919220eb41d58bd90dd230e20fcc3551e1e161c36241a7834e1c1c16a8a5a8353044462f41a7822225244ff875b14660aa450741a5810209a2088c1a70eb604440da81a68223069408881a6834b06a44a481a7034a0a944dd41a5938213cc19586e51309044612b839f07861a5c28f8b310f8e18a407d81a5102207e43f88111064a180441841a78606002c19692c1034e02845488c1315de2fec284859e834f069c18f8303065a4b04199c1d1155d069e181831f065a1ccc59d87030f1e1c04801941b072a13cc2928333029e15840d38b108667048c0fb8b10863f0c0c196831f0e662cec381878f165214243ea8c82865b0cb40058998865b0c0c193c9c1064707444da4305a7f62902181c2f92582252217cca5b0016287416ac9d50507506c52041a9a73626fa0d3c509076e14ac0d481a7095a19aa11ac95f133613cc37641e18b520cca0cfd11b03c2067a0dbc7030325057e14189c2826301bc0af410581e216fa06bc369237902d60298037001202d43998a12816b00dc05080091396287c0108a1b0a0a1d6c1698a210c0a0ec405a88150c7a1f7c80384d4806f2c741668733006d025607685a6806f0084244809480430b54010803701ae041496084b70a0a13cc295878d2006003c5f5800f15be2bba082c2d50042141406b800f0261035e16a8021001e304a01bc1050043008428080cb046a0e5427982d5096e1414295878f200e00dc3504021804208d41ca84f305aa12dc282888f0a561e3c80386a10bca035c0db86b50c9a186453686ed150106de06b82d5111e) (ReplayFast.packedGroup 6 0x14c01a4061800a000c4e38037010a273a01ac0350005014e002800b00a600fe55a9447007d014e00289d5288e1c2a01fc3bb02a500d604a800514d9002e019839309ea0084001800b006a048c0fb809500a900d60888a45149a083c37d89e6806700140a54021806a141c0108005006a2abc0028032806b0014088843080671b5c5604021800a13d4295878f0e0615a468a400f800a2752005c111111e002c5224005806600d4002800f0006008425b84bd03662fd2010c03f000a00cc9608035001e000c03d870717060184010829d00ea0ec46b081770f1e0d04803805305764d1c460815680a7001401f800f006a01ec01992c10e0e2e0c001829d00ea05dc1a0850715e22ff40298be080eb00cc9608005001e00d45c1803f000604445c58af30a120ebc67892070566056c03a80d9027e07c45a3406180664b04002800f006a1c1c5c1807b007e000c03083b112220dc40bb86710c0a0ce41a0814103ce2e0415b8bdc80c31c1c01f8035000a003c030407b89e213cc5fe4075807e00d4002800f02222bcc60b833b0a12157a030c11118220adc5c5403f80664b0401a8005001e2fb40888bef17ca12f43b88b83015100ce019803e80a70eec00184f1097a1f54030815a807f00fc2798035000a003c088899d12be265c1dd870b097a0dc407c89ba807f00d4002800f133500d6001803f2662014c01a8389000a0d1c2918055267a05da02ac11100a900fe01a8389000a0d1c0018075007e141c9e98605049a00d401f8507000a0d1c1c493d30c0a01d41e8800f0222000c29286c100f60f2c07681af12b20664787811306d61204136816280f7001401f8507006a12c43a3873f0faa1d0c803805316262c3406a814c807f01d402980050222000c01f808500ab2c540e88b2c807f00d4088803f19021c1c15b8ba2807f0444002805500ea014c01a8389068e0f4427881d1192a2cb4282803f02b60eac61e4075800a05e4283803507620f4405540538006001403d82c70a1200d41a3838926061d1c39f87d50e821f6c1d7928f01b205c4423800f00a6032c083807500fa0e246118b9d02d2045c06f8b5e80a700d4002800300f6211c02989ba80fb00d42848005068e0e249e98605075e1da4947407b800a142401a834707124c0c3a087db075e4a3c06c861d027e0f44007811100061494361807527a64ae430286710d5a3c3c3ee835480eb00d40028509068e0e2498187470e7e1f540cb403580fa020c01a800500f6074403a8c25093608640908b1080fb020c03d800503a201d4001807d058e0e8496080050a02003c00185251622048418380f712c2132c0cf85b116c5020e03d8035000a13cc03a800300fa1c2c029821880fb01d403e92c1098d01f603a92c1006a0014001807b03a20e544d982bb0bca17b418c81a880f701d496089c080eb317c2ae8004807f001425b84890222000c29280ad01da083436080c7099100d601a803f0009014e30d936a806706d400140059292000c0da92c101b6001400189e51466292452d808b020a2952002c0b5004229544f28a330116296a001c0530006028400280750106141c0198b3b0e061e3c2134075800a0be2019c075000b000c03d80b300a60284209803307120d1c002856102ed001602980030142044400240759502014e001807d00a61ccc19380a080a701f403a83b90a0e000c050805301320b4c30288150fbe1f8c3f287030e7e1b7459d87d504e50266029807d00ea0ee42838003014225540d380b71172026205bc1a709861282029c07d00ea0ee428380030142014c055c9b509e202dc4d3407d80fa000c39980aa80fb01ec03a83b90006028403e80ab05a6181440a87df200e1dec515888b139902ae00180a100f601f449a941b128901f603d80750772000c050894b05a6181440a87df0e060c144eb407b8006014c4a440758006028401a80db007f07440cb40358222328a005c0ab27f5000e0018ae5007e00d4283800300f6002c03a807d01a22bac2cf8a6281a30744588407da58201f45758ae9097a0e3c054c397057501f696084f3077207441148afe80eb00fc01a8003001601d45378af10a0e2cec381878f0faa2c4a03ac03f006a000c03d800b15e24b041dc85070a462c1c05b8b12807f000c4f24035807e000e03d8003006a01f427983bb00ea2dec0dc81d1072a2f1c1f08703200e1cc4350839714fd01d60548075139102a69608a05011628340108a0903720f8446b8a0680fb00d400181b900fa052403d8003006a01f420983bb0a122a0c0dc92c1178602dc5e5407d8006283a03ac1b9140e072c9fd8281141100d600181b902222844002cbdb03a22f32001c07b001601f40b28003000a14242cf8bfb09e61c2c59d81230e064bac1f0845c800b1424005800500420a0c50a8a170b6a04f416b400580160a0c50d8a15102e0012001c16500fa01ec005800300ea13cc385850901520ccc5448035151502a627983b72582013c9b385e501522e0c15d86a1097a25cc5f240a989e61c2c1ca81d101a21a840548c4080eb01f40b2807b0006002c0df84f303362a3c03a8a88833713cc38592c103360e3c5f4807517c906fe0e8839509e61c2c0cd8aae8007002c0018021037e002c4e592c105da284a0dfc395037e13cc960804f0bca1a84803897307c228b2001c0031396)))) (q (q (q (ReplayFast.packedGroup 6 0x1dd44cc408d9332155c1d78bfb039a28749cb88370e020ce407a808d053a21fc9308c14811b07340469269091e025443f81351829025613c8a1c811b155c5d9825d0aae2ecc1d68bfb039a0234181848e811b145c1e38687201228741138151106e092404a808d0d550c0e60983350546305214ecbb30aae0aa45c3427997f6155c9cb87090fb21c0c3a18701200604941c68c13039a303415c82b10e962d6c9a4832517662e1c2f28bdf0c8e504c6c9827908ba2b7c577829d133109e60e684fd0a7d004e6068ca10cca31f2003c013000d06c6287861c81df0e3c1cc816280eb03bc03a40a3879a028c0d8423f90c2071a0f7c39f04ae470c0f780cd047e09e20f7c25703dd0bb612285d485c30bb418182e1060a395a1a2c08d24890d0e5ad8c6c864b0c945bb42a1877e028415083bf07c60dac04f80f11112459219dcead02ce3a3a0f7c0a1077e03c40f743378a9621aa199c0550bda03da196c03f02ee0d240334327901e085440140a1864e028400441e383c63cea195cf0104163baa192cb630cca2d12050c325064e3fec050803e864b0c94193c0f121a90c9696080aa86470464111c4fd07e5087e111821f045a3e02111cfab04463dc2168c3c52525060e0d493330305048e606812305a10c7e4d38341133d06f60c9819f037a122c0e34197824a065a077c0ef00410c6639981b50e4e07c2189c34f16cd055e0cd834502ad043e30392cf266649ec08787de860b0c0c20e8e5e86070bb4170843308363962170c437086a0b8217cc081065d0bd6776840485db10849d1843908463f2a172c43b0ba90b6e7598e3702ce3a5216bc6c51e1d0b4e1698b5485ab0d2c1a18c1c85a70d2c1a08b4c85a330340938aac859f0ec439a413988ee04e2160c1a1056207b208bc11705720ad40b141f18582058c15881f083cf067c15881e6858f1aec53842c185560adc07c42bb855e0aac0a442a5853a020a150ca71148d0a763998290852f29f49488b7c85232c743168466851b142c1f492b8850b151c9e240fb81f609ee395837f06da015c2f2827b09c1083e1be80c105e908367858e3702e63a520ebc177041a083c19c8005068e00fc01081d7000a00841068285041e015436382a900490a2e012805505520012142c0f7000a0d1c01f820d041e0ce401081d7056e01520ebc0090586412c1d181d7010e197475e8a7301550a0e15b80f684e7055c0a28140822f04f40a482b7022d031634586bf00663b52003c3a3070a17dc00380c504e50a062dc85bd0c6e18fc7f9427386d24dba138c0cd08b248ac13e426d88563d92038c23900e109a628a853684bf14340a283628007000c4ef425980062aaa129c003097109360018258839b000c0e642358006288a114c003164508660018c34841f000c571420d80064d020fcc00319c507de00189e083eb000c4fd41f180062dfa0f6c0031415079e0018bd483a3000c23641cf800624520e5c003176d071e0018c1a837f000c51e41bd8006310a0dcc00318f506de0018c4c8367000c64641af80062be20d4c00315d9069e0018b008343000c517419f800631620cdc0031431065e0018bf68327000c5f341838006302a0c0c00313a105e60018a5282ef000c528417180062e3a0b4c003175105960018ad882c7000c5c8415b800622120abc00313d9054e0018b64829b000c5a0414b80062ce20a4c003166505060018acc827b000c5a9412980062dba090c0031519047e0018b70822f000c5b54111800611aa07cc003177d03de0018c9681db000c59040df8006316a06dc003175500ee28783af0682050c454909506be4a6a00bc7c91d1900360068017007501be037844681ab3d0c7708f150da63a4a068c6810c49031e2628390802b471426687c1002a150204bc1c723720d9c3c1809680471a6434d8022816f15fc68440b58b121752055c003157502962858695030213ec17390030fb64f9c6a486a5259a19d424a873d014a06f2054c5a503410286001942a813303347b74095804e0432045c0031816327c3bd8c7a8107000c634407d80061dda03dc6bd258d01d6001876280cf000c5b64061800630ca02ac003174d014e0018b1e807f000c60440378c0a14f201ac5ab137d00ce00193ec804b000c5e94021800626f2007c0030625002e0018c9c8013000c64d400598ae000e00481cf000600140768540800b0014005800f0a0e00840128af10b3e2baa012c025039e06cc0014025800a13d4010800f0e16002c601402180162872002c00500162a42007c111182a002e00784c70015003e005800303662582005c02509ea00cc283852b0f1e1c0c59d878d0726060434a800f001600840018111006a0ed415f83710e721814129828b13c900d64ee808501790096010800b0066003c030811100060014012849b156a0214536402594ca02140128a948067003c0108003006613d401a8b3b0e061e3c295850308fe015201ac021001e000c08889e7006e0214526402580ce09c2007c035001e14240c18003050a13d41c981f70a5604a408f878d0f1e00940db400f806a002c0078005007e218454b40358016001401a84f5072607dc09180da806b04444ec8a9b0c462b12005c02100060a140058507006a060427a83930a561e343c7870303263454094811f004a2cec04a89e4804b400c01240358042) (ReplayFast.packedGroup 6 0x2524399804100c60714098818b0645071627e810b021a01cc0618513031650ca020c0370e66058427e934d214609e436d90d5019a030c020818b0232088c1b788f5256a0c744f8887d064d06460e28191140909e622b8d5d21760432138c0630b0100c631e803084db166431b8110802f04dc00b426b826a0d649f041ef9c5e07bc7164269969a19e45bc4111847e431c088426780fe1b2436f42658712099a04cc5ff013109869329231019d05260eb8f0e827b052415b813c84bb019c00282ad004901fe208807e83a310440e8425988220ff2129c411081908fe208840a822310440884039885e00e211cc425007108ce21180388463107c01c4225883a00e2107c419007107be20a803883d710dc01c40a5856e02920e1c3c905f100361d3800c806300c41364041820201020dfc291063102de2d480b6837b0dbc10740dd804603720cdc1bd0341065e05580530016143c03083a9007d02ce9608231137500de0cb826101661c1c52d89ff13ca290427b83990bda00dc41e4197a4fe29520c8c1c5079d057e4d38347133105560aa815e804f009c1874187871a350a0c0c44105d9055631f815482ff3ccc31f8f4882bf1b64798415d8b0642ea0abc3af02fd05366428665182904ee0af89ba827301840bb833d007d04ae09584d10cda04dc0e680711d4904d609a82d5067e28ca09ac2d313e104b618f8948824302140ab81a0821f1124170803881ab094c0bb40d1832606dc11f80de819f111c20b8038817f14441de83a10f0649b42808187044616048dc8139017e0d344b7403b80c600ea04bc63b1e9d020e1a782f68073020c5cc89b1007231bc06a8c3f056e31ac06780d0810726c406a8c3f01062f1415885e318d5020e636803918de035461f89b1021e2c2c0419291154a048412b903b06ce0e8c80b809682431f7c3868743259a1a946a493e707e2181406c830b20c20f14610410f8eea26c204bc74105262fca01dc51309fe00ec04b801481ab00e463789b101aa0a945858c6d021e2f141df81ef01422e646328c21073217b427b93c12761043e63689b101aa0a94585803918de23ac04a92c115490356041803918de31ac35c80d51616143c08783bd1842097495f8a3b18ca13fc63683651549043e06a8b0b007231bc0418c6b0d720a845e283b920b629c45528c6d17e613ec0678c671f1a28ea06acc6b05f6020a01cc08318da26c44288039154900ee24e8014807300ec01c8264807700ec06a8c6a8077020c28a803b187e1adc34740398106369461f80d518d6033c633803904e2469c2f285c081ab020c28a86b30d1e020a067c0830a2228ec0678c3f25821a3c55286b918d631b4632812516b603542f68b98819f28ec3ba8b0b01aa2e640678c6f056e161c63540d598ca020c9488271154a17940928342819f033c1598b5c819f0e2c1548bc51476033c4549085105d03462f18b990eea2c2c633838b147603446a180cf16b903461a58c6d071e350c63340cf87a228ec1a388cf17e60bc41548bc4813b05140a18b4a810b02141a583490325021609e8347029901c60388181033604b40df407184b2065c090403998420a9401c403b856e2e6201ccb0b00c60ebc01c803b147601c41588225056e153414b833917324a4409d8a8680e31d048018adf18cd00ee4dd894300c60e3c3168d43108e0ce44bf90450276265201cca3b075e0adc48c80390e1a1d0c56f822505722e5c5f8833905ee2d6201cc3af0f5613ec1c7870303220d2c19c811d075e246415b8b9924f22cf41898bf2803b00e484584490072422c1708071063a01dc83481b5027e07ac18e801d00ee01c48b58c6f067233fc610803b16164f9c387873706220afc5f9403b86a62c2c61f803b147501c608785ad26d500e6087831d00ee08e4320866f0072195c27284e70a3a4dd4833906506ae0d642a38239077e0e7480c838524b2154c9bb4039863a01dc11c810f0c8204640ae8085063a01dc08c815d021e19048458545007202b40384085810a027200ec10f063a01dc28d80cf01a232e400e40cf8a3601dc3ca80cf0232057200ec1c3021e09a400e813510fe13f4952401d8d2e0f340e1831d00ee06d40ae811903160074832912f021e146c068916b04660824845828f0bee0ba4170844904d6043429b917302560352135c537004109a628d831d07860d4c92680d10cdd070e087851b063a070c1e1924d052a09a423f802084d30c741e1924d0d2e01dc833815d031604d4927828f0d3a1aba0e1c31d06a904d60858020821f070c84581350892043c18e825d8d1600048358c6e8387422c09a8449021e09a40414135a1160c7403b823926b619040b093f30bc2070c3e5926908860c6407b82e30c95043e845831d08220b8411c81c281eb194c2ec867707f5025627d8465021d023607a81cd011a49fc54881cd01ea023435c8bfb026a2872046c0950aae03d46098bfb09ee0734247808d1522266400c8c1504d6097450e426ba522144c963804f0d22117a12ed291170e304c1c788a917be0f1494880cb12b209ac1b585e5202e1f3ca1b40f59332097496081cd04ba03d42478c0d17f6304c548839b143a04dc0928e91272a1c0438487db0fb213f48cb8627182909762ab8c0d039a097415b8b872522266212eca1d04f22a4209ac137287103d63998998812b)) (q (ReplayFast.packedGroup 6 0x58426780d51d9218c476540af800a1aec04f804e814b00140ac88270d89028e6aa807080ab001407b8067056a0152029c011000a014c04a8117000a03dc01080a101450256002802100f6091404981e080a7004400280750042014c35d86c50792029403d824501263db40fb882701290296010800500a61b1405080f701470aec01240538146029402980a980220014010807b048a024c2e781f70151029614580a3800a103c0074095865e01861648130807f000c00480ab000a03dc03a813d023e00fc800814080a7001408b403f800a03dc03a814102b6052c04a811e8023008405792c1014a019c0558011015e00241cd86930146009419c800501ee01d4010835106a6014c01f817700c20a3c15f833103461c0205ac025000a03dc1558054815f028c00280f703e24a7c01040a3a2ca0082008c021002215e405782470182038c07280a304ee09d40ec80b50206013c14f82c91065028e0028285014502d60728021015e091c008800504ee372c37180b4814700149d293c908de177c051847b009d039601080af048e00440728277021903be7d882891f0d039614580e3804202bc1238011000a031414280d1016a225c37140bd800a4e22057c011004202bc86b810c815f00442bc80a5000a03dc05e813d02521794002802101c602ac4f480af196a0932071c00500421c8412d80fe817b031405e80118022091c05280668023008494f80210022001405880d10d8a001407b8f550c7a3cea06dc0050d8a0522068c0050cce027a01cc0391c663c8c1078f14802315fc0108e4503d200443a940c5800a39cc81940bd800a4f1a058c10d019a49f2052c209000a03dc0528e290416389c2bf87d11c7218dc71840a58412001407b8221042a3b5c2bf87d11df618dc779405780ea015a028c38f0361010672182151ecd0016002939b001604ec0bb804100a202ac01092c1009d01462878041001201d40c78197059a073c030935102860d9438687112666401c3f190111a7203d43524041800a3fec0528041014a0084071812b026e46e402880e501e50296002802101420094052830700ce0a9c02a40a5814a3fec00240a5800a09bc010408ba5820082002c00501164ce4005408b87a200241c783b103ae0f5c3a090030fb604ec6a492cd01b21814231405783520b74588404f84d61afc00480750042015c066804f015641f4371810d0bc603dc0f18f3b058209141218637051e213c2db8182809f0084066804f26ce4c7407b808b05360e0406080fe811701d4010823502c23b1c31b863f1da63b443158531048632d202bc08b02c6015c08280f904aa01d40d380df038e002407780a501560bcc17340a580ae022c0628021074a066a02bc08b02c606840e3800901de03dc2f68057016202940f840b181ee002403a80ab017a1d2a052c02101e2068428080cb0ebe357403182f501620342045c00901de01d40b8808b020a03dc15b81f502ca22a406d408b811607c407b408b818a05c400480ef011607d415481ec81170084052800900ea022c0d78b110156122c1d281a881170d040108075115202f40dc808b106e0e94055417182e205e415481ca82f30a0c082c021020a031209dc07500a5029603a80a4818b01d411a8161018901d60e0817900e9011e023813a807713f428980e30dfe09c4061401589fa00ec37f8014843311cc259823c837f26440df8bd683c307dc0f085ce83ef175403d903e8277013408640e18d1604ec00040bd8fb21b743e790032692037c9a881a6814b086411481a68133131452492c5098a252405e80e103ee0264262803714ba279452d8a3313aa27fc15480a481c30f1c11385a70d0e03840a880f38eda03ca0fbc0cb021a10f482a41af962206bc13181f680830734265804103df053c0bb41c1963a0082083c16b0c8a410c0668d4f0802088c08384790381079e878807b1ed906de18b8fac8367113c3b24169805e088403f4117822e03da01cc1ef007208cc78840b38c623cd203dc57d0b9201ec0b480f680f715fc2be85790b9202cc0d98459260a09f4057807b01560ccc4f441b380f600820b4c57908e102ce2be8579016611c401040b38166172c2bf857d0af215ec238930502560d4c66740b38afe15e403d802118be09f415b816880f715e42be847080b3373c96a80ce803300649608c5080330f4400c862d00b201ea00ccc8f00b200646288c930d720e841f183bd016630aa00ccc9118e6323c00c8a4919ae06ca0abc09327d5016658e92cb0a2a2564065819900b214dc1c3810d023a12b403c8c51080e2c640ab8a488033006464941b380b2300a097c4ff025d069676f8b35007a3942073c0e70a2e133429b419f84d22da20c9c2391c61039e28b83c71ef21b340a880e6830f000c35f40fd881e02ac0f3808303e1000e00180ed8eb60082001c1d7001205dc0bc80ab01da03f400184fb117200fa07ec4fb034e0b6407e41799862008207ec1a101f2064c48781b681db02ac01080fd01ee15c418c81a5033e05e407681870365069607b81f10106093207ec28b000a009400480ab09f60eb41d183c901fa2b242f280af04fe17f412d81a4851f0a3c18c8052851f050c030407180e2073409b866d1d3101063368071026e3a9201bc177269a1adc52e86b9008242bc01b8a5b13aa0a8c4f2404182ee) (ReplayFast.packedGroup 6 0x373a03dc039010213043f782da80cb00247854039888210f407a866d00f60224049808f010200e47e98e8300ca03dc31680f281ef3f8c1928d6500260444328858d0b3a168403a80671ea63e541ad83371a66087a01cc66d00f60c94116803900261944033835b1f423e640fc8e80807318b401c40f582021162079c0390cda01ee7f68fd51fea07e4742403982fe004a011c66d0022020471b87331ea2123c01c820d05b60f6c01181611e924ad41178324807304346b2803f010a012409b91010032051469f800a80471ccc71b810b021a19b40088061004600e40778fed1faa3fdc02f826c8073042c0868023280e0c941ab80a11a1e00e2011cd65010200fc042807b0b8a0d44011816105b6012400540ef81e21522076c099002103ae038824b04a2081c83440e789da127c08c80e58e46092409840439cfe1fac02180e3878e054415e40418026048c7514039808208841058e4a802b111401c4003802a000a06fc0e70005006600c800281b704bc00140998132000a06ac1c5000502fe05f8002818f031c00140d188e2000a064c237000503161118002817b0c3400140bb8e9a000a05bc2a3000502d60e48002815f14f400140ad8dfe000a055d34d000502a63478002814b14a400140a3a332000a04fd0d50005025e8e28002812b43bc001408ba0aa000a043c51100050216299800281031314001407d8a26000a03ac6b3000501c628b800280cf1ae400140618d6e000a02bc53b0005014e29c8002807f14d4001403789fe000a019c4fd0005008629b80028023295400180211ede00cc00180211ede042c0788037002100860108053021900860108451007e033a02ad3e50e9e05a201bc03b006d013e23c816a8077000c01d804e80a7000c01390fa809f000c27e86ff20aa116c02392a0808b0c947d1403f800613f422b803382024352013c00309fa4354080827880430084012810d004e15f485d402780064154010c00309fa428c010810b0c5a03c4001810b09fa03ac9a6803b018600dc0c58805099a10ec22a853d0af2041c3154025a1f6000a010c0031206144c29b868f0882079a008c62d019a0642007c047019d00361a986bc801705f427640098d5607fa003d125000500169638003800e0024001800500f9002600780070016037c004804f00ea069c01383a712b20082005c00501ee002c158802480170024001817700ae001c004838f02ee002c0278003001e509c64480850ab5001e003800300e1001e00383c90006003c01080c9002202841838d55271e009433f800d25020de401986850ba63ddc0998715220100ce00181cd02ee001407b80752216132c0a78ecd055e09cc0a94011800e000c0bb80050d8a15c433681cd0996053c7f740078006001409c800706aa0b5a003c003011601c2001c00f00420334003902706e63ff40038033001e001407b80210006013c360808701f9000e0078021019a001c81381db0006003c008800501ee01d43628185046a0584768863f1d8d000e0078021010e000a003c033000a0934008800501ee001c35d81e2800f003c062800f285e0084022800f000a014c03383c30d2e00cc9a580cd166e00fc0089147021203ac00383792162077c0ee8875113206ac0b54053802200140aa80f6808b008400780cd166e00cc1d18011000a03dc207834d05860ef435d93210a3e19a435480810c020a0201fc00f01760082019c021015a00cc00780212566095c02783c505a24cfc0034033801e0084959803e801f00cc05a802101e2042401080050d76032c022804f2592003a022c011000a03dc01080a1030e078a01fc3bf000a0b1a019c0ed0169009e05584fb0736004400280f7030e3d3c04b863510790046019803f0022009c11d80bc8067004401f8033004e08ec1e180a2806700cc01fc011004e08ec06d40338022009c11d80d0804f001401f86bb004200442d4802724ca1cb48b54027802216a401980210142080c00286db004d00fe00885a9000a44d405b803306ba00442d48033000a02dc8409135007e03dc15d8045033a0e749379264808b00841ab80a1004900fe00280f7222a0cb47d7863d1f4d00ce0028033007e048416b403f806600442d480050ba2166c08b403384ba0d6c00280110b5202dc89a9189022d009e2ea807b0b9d004602a80530022001403a8021004e03040dd80450afe0e8c01f8ffb00660f0c81987290baa1f442e8937305be488c413808922ee138c0b085f1070900ce0088027037600fc7fd857f00aa00142ea935f0fa211049b580050d7600cc0f78ff0807f001402a80270afe018402987d1284a0932013c05500a61c1c0138095000a000c360832b007d025601380530e0e3fec0384027800a0184013807d004e014c030839f000a008416383731025009e0298061073e0154008800500ea00841e1942f20660bb40c08357011e022401380950a3611dc24c84a5094641948c19276812b01d401b823502c2053c758406180a6015402780212566097202ac0110042024c122807b000a173c2d280550d7602bc054802501de027c0eb405580f6001401080110126173c2d2855103ee09140298075014a133c06a8055012a01840e1405580ea08d40b08ec1018a075a029c011000a03dc03a802100a6015403d82450126173c0fb85510b4a0a1405780a5046a))) (q (q (ReplayFast.packedGroup 6 0x23c0448017059a036c9d3821d1e0a3c4c79880712899005e004809306b619b402240119ff6012400892c1026d00468a080091ff601fc049802b002d003e004800f003602040558085008601fc04480930022005200dc07f03fa007a008c00f000a00240088edf0612110445a4011801e001400d80111e6208b47824019836a01b41304011841200240408441042601dc42c930d036a1fba007c0090102001400d8f21001e110484580110046006400e84ba8033002404080110046110400d8019003b0434043940680330024220908b1c8e01ac2d0843b1ca23b7c0d2810d003203b2008c0090882043400485cd04820824220908b1c8e004400484410876069476f806b0b42394400cc10b02ea388400c8759047d00662bb905320e6369c12c400f801200740048f21003203b476f8081004600a4047843d01ca044c67a816106020c74127802b06b63c4c7798f31059a00f4007916080570d348a087c9064a19b47514029800a38c200cc0090032007604980cf021a114402c401980120304002801b00320434055808f010a00fc0734019801202040118018803700240c6818b0eda330a00cc00921ae001c07683df040a37740378049002b01ec74840059e42002403c803900ba0054085810d00360074067805508a206240d6800500b200641028ddc803b01e40858073021a422c00e8241009647cca03872b040a0f64906401d80f23bcc2d0805f00122cd425d82668037006c757401580363abc01c8079021e00547908057003a00240198095015a058200ec01d00f20c0418d8321009200a459a802b005a09049118e1d1a46021c4d6402980523e2c1948f8e80bb006c02e402980be00a40044087840a49f202ec079014a3aba02ac00908a2001404080190b16017201cc0390022021c04680551f4d023601c80790119021e01c8079010e023603f810e810f00e400880090b9a08ac4f8403980363abc03c810b021a05d401c401b8036015c0b68f0480af01fc02b801100f2043c02ac645015d00a69209160803701e401482211dbe491402a802904423b7c03c807f02ce006a02ac02904423b7c10480790162043a014c05500522cd4016807900373a44175801a80ff03b4004405580f2002402a80ed0012004408785cd13e101560b78f2f00f204340b38f211d22002402f807f0dc241cc043800708a2225c78980551dbd021e00482cd05de0bac76f819503aa15dc2ba8fe708763ef203dcb63024e04945a280db14e901c616f82eb02350026004802480db01c401740238636008c1ac4049841202bc02480d1228601ea024c209015602bc01280490c8a0b92024c025013e082403680490f0d01b6019806d02ba116a03dc09f0066115c03680ce80930824024407583161dac061827a8093012404f40658156027c05786590d521e7407d80c4809b02ac8aa86bc809345740574019809202047be808100310126032804d031201c408580a700e605d41248611009204648b9406582c20b0c3f780cb21360354024c36f0091017608687ef019e016406681e480b300640408007009a00cc065909b00b205841a781bd01a9016603880df058a042c0d687f906de0304024c5bb05f900662668019019d011e04c802080831f4c18a8b188077086c0cf4031877613e44e0862112a5004e01880131e62064c79040318156079c0574013802608c40f58f24805f0f1c07186cc80470f040b0401f807238c200cc0870216018c03981b2802738d41128e2e801f40340ca400b96a20514565400980761332003c005087a0342002c10d0016003c0038009000a00640cc8b7300220884336801f002626b47734019800e001400c863d00910066002863d000e042c00480050166006431d8f3080330324077400f801200440028019005e003a003c10d001600140048007004600be31e8e3080470044007c1990246387a003c0090022001400783450036001c21d824125aa00e43b8863d003d001e0078007019d007e091866d0082004c0188e9e803704dc3b880588033002c086400f801e0824086800b0012004400280190cda3b9c017805f1d41006600c81990245006631e863b00463b7c79b8f31005e269402e805f1de1003e1048009000a004c31e8edf20f200ba005c0cb026d00260028081095a18b4007810d021603b405380d10876011c328864b010a00fc033866d001208240038157003e4e2c19c835503f60c7414c80eb0036062c032811d026e002c00c8d690aae244c24740658676017c0178edf0222164c771402f805e134c38b8168801319b44d6915d06b600249c883251f3606dc7b9404986b6002478240399d22008e0b98f04801f03d400780ed0cda38ec2ab8e2b068e0232007c10b01b203b408684ad06720d6c1aa85cd281a192c03a86050cda003c05a8e3b0aae123c93d83af029a305c1328c86800f4a7c6e7400580f604dc01b800700f6001424081370072043405c8115006e3594042802301f1001609b8039021a0124002806701e6192c2e6835b00c903ce042862d026e00dc6b28645001633346f48e09062e202203dc0ed0072043403d80f701e600e46b2810b05b6029c039801b02323d5401f808501f3201427640f781e600e401182db014b029406a40f381e603d6033865108760342079c039041a0b6c1ad8355063a173400f80cf019a) (ReplayFast.packedGroup 5 0x514341940b1321003e0028001137e06d415589908017002c00c80010192270a005c001134e00044a4800f001625945b080ae801f000435181892876038406380630066127c01240058002003c4cf8001000a02ec4d380011292000400880050176004c00d9343002a005c003801d02be26d44a982f11b3607cc4c8401d8002143c1c79303059e014401887430ce204fc1a782c301ae367c4a9401b80fa0084000807d000a4ce44dd8013002e00442668015008e00041d8895312ca246468089992006020c1738984803300044d340178002001405d89a7000200440028013006e028c00a894912ca26d427b82dd13320d3c17882c3132225cc9a3865d2096085a00ac0011385004e00093391386000400280bb134e01f400092ef078e1b3409f89bb0022005400083b1000a25244da8953051a19c4009401580fa000497789bb0022025c05e84ad099a011c4da842d1331004e00084fb11722664041862f01d1004600089c0801f01f400780670151003e00089a713820e3c1d58949060204b40078953006e028c4e188a900062592007c001136a20dc4d3400d8102004a005c001133e050c4b240098002269c4a98d411369001e0008964800b01244bc800180fa00240108027021603c436d803304f2030c06680a900ea02bc00283ff0002184c307809b01ba074a000c0090db601d403e8021006609e406180af01520334013810b01e200141ff800b08a210ec3ba8055000207443b786e70092001c7bb8ddd1c462dcc004863f0c7a45d40b48e60801700cc027817a800f01f40048021006609e405480cd0db6030c013810b01e202bc0028451000e10ec35e800d1ff60242002c03308aa111c321913d1b7e17748a182cb0401000601280051c62003c00480ab0126002c0008015002201fc00480810d16067c7d28ec506b20274a1d8ace802b003c0058001001202ac03f843d0882023c049808100221a2c7828eaf00b60bfc00b801902862c62008c06106b23c12000c009015610f4220809301020ce409a80610d160044873826100760002008c009012604d4a1d833900fe110404080070cda50140208309064a3b0a005c0090156021403f8441011e0224049800f010200bc008833900163fec1de8067014245fc8198007050a43d2005c6ab01b63abc798822d00160f4c5b18acf16d22ddc12f8a7480230024007809300fe006c0448f210022005200dc00f00123c141808441002f3c840048eaf050e3cc417f80691dbe164c3cc83e500b6000479b82530f8a4542008c0110012110404980170036001c1ad94050611006e782800908820bac1438ede802f0044004843d0882)) (q (ReplayFast.packedGroup 3 0x44da800500160f44019800300c613340038189093e0132003c003000e000426691b925f2398c006400780160f4403e800500661af402940038002252400080811376000c004800700162b7c38887e3015e4f0c00a400980121f1c0028001006a002a004c00500021a5c0408064800700044a48001010226ec001813f028e08444cf4003800202044dd800f0002000c256800b07a2254c0048219025a0fd405a808a801f000400281b500160f44200808b01a6261415481be8017000400589a7019200040248979004a270c4e0800f13764bbc040896500c602fc05b8952801f0014000856f130a25244df800f12ca) (ReplayFast.packedGroup 0 0x4a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27409 : (runProg 6 (evenMask 217) (s27409,get4 s27409 0) p27409).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1.H1 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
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
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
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
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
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
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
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
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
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
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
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
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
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
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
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
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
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
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2600 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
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
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3329 := (m.bitC 1 0 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4069 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4241 := (m.poolC true [14, 59] [16] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4457 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4697 := (m.poolC true [47, 59] [16] 0 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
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
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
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
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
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
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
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
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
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
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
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
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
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
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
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
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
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
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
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
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  intro h8 h16 h24 h60 h64 h76 h80 h88 h99 h102 h103 h104 h106 h124 h126
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u38 := (R u102 Z1924 102)
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u101 := (R u109 (R u103 (R u102 Z1899 102) 103) 109)
  have good : Claims4 f s27409 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R (R Z4040 u8 8) u60 60) u124 124),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z984,(R (R Z4964 u76 76) u126 126),Z984,Z984⟩,⟨(R u102 Z1751 102),Z5639,(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R u102 Z2779 102),(R (R Z6628 u64 64) u104 104),(R u102 Z2779 102),(R u102 Z2779 102)⟩⟩,⟨⟨Z165,Z4256,Z165,Z165⟩,⟨Z1146,(R (R Z5112 u60 60) u124 124),Z1146,Z1146⟩,⟨Z2152,(R Z5849 u106 106),Z2152,Z2152⟩,⟨Z3042,Z7123,Z3042,Z3042⟩⟩,⟨⟨Z380,(R (R Z4667 u106 106) u126 126),Z380,Z380⟩,⟨Z1360,Z5263,Z1360,Z1360⟩,⟨(R u109 (R u102 Z2364 102) 109),Z6106,(R u109 (R u102 Z2364 102) 109),(R u109 (R u102 Z2364 102) 109)⟩,⟨Z3451,(R (R (R Z7422 u16 16) u64 64) u80 80),Z3451,Z3451⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z4806 u8 8) u106 106),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1497 93),Z5431,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2553 113),(R Z6366 u99 99),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3725,Z7552,Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4106 u76 76),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u24 Z1001 24),(R Z4990 u76 76),(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨Z1826,(R (R Z5669 u60 60) u124 124),Z1826,Z1826⟩,⟨(R u103 Z2829 103),(R Z6756 u104 104),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z194,(R (R Z4360 u60 60) u124 124),Z194,Z194⟩,⟨(R Z1198 u88 88),(R Z5146 u126 126),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2225,(R (R (R Z5869 u60 60) u124 124) u126 126),Z2225,Z2225⟩,⟨(R Z3182 u64 64),(R Z7262 u99 99),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z466,(R Z4714 u126 126),Z466,Z466⟩,⟨Z1396,(R Z5305 u126 126),Z1396,Z1396⟩,⟨(R u109 (R u103 Z2423 103) 109),(R Z6200 u99 99),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3500,(R (R (R (R Z7453 u16 16) u80 80) u99 99) u104 104),Z3500,Z3500⟩⟩,⟨⟨Z724,(R Z4848 u8 8),Z724,Z724⟩,⟨(R u93 Z1529 93),(R (R Z5492 u106 106) u126 126),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u49 Z2591 49),(R Z6420 u104 104),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3787,(R Z7707 u104 104),Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4162 u106 106),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1030,(R (R (R (R Z5039 u60 60) u76 76) u106 106) u124 124),Z1030,Z1030⟩,⟨Z1864,(R Z5732 u106 106),Z1864,Z1864⟩,⟨Z2867,Z6799,Z2867,Z2867⟩⟩,⟨⟨(R u102 Z283 102),(R (R Z4457 u60 60) u124 124),(R u102 Z283 102),(R u102 Z283 102)⟩,⟨Z1278,(R (R (R Z5190 u60 60) u124 124) u126 126),Z1278,Z1278⟩,⟨Z2260,(R Z5996 u99 99),Z2260,Z2260⟩,⟨(R Z3314 u126 126),Z7346,(R Z3314 u126 126),(R Z3314 u126 126)⟩⟩,⟨⟨Z513,(R (R Z4740 u8 8) u76 76),Z513,Z513⟩,⟨Z1419,Z5347,Z1419,Z1419⟩,⟨(R u49 Z2492 49),Z6280,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3614,(R (R Z7470 u16 16) u80 80),Z3614,Z3614⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R (R (R Z4901 u8 8) u60 60) u124 124) u126 126),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1582 93),(R (R Z5539 u60 60) u124 124),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2660,Z6512,Z2660,Z2660⟩,⟨Z3854,Z7748,Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4226 u106 106),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1091,Z5057,Z1091,Z1091⟩,⟨(R (R u103 (R (R Z2025 u99 99) u101 101) 103) u104 104),(R (R Z5751 u60 60) u124 124),(R (R u103 (R (R Z2025 u99 99) u101 101) 103) u104 104),(R (R u103 (R (R Z2025 u99 99) u101 101) 103) u104 104)⟩,⟨Z2953,Z6869,Z2953,Z2953⟩⟩,⟨⟨Z328,(R (R Z4543 u60 60) u124 124),Z328,Z328⟩,⟨Z1336,Z5224,Z1336,Z1336⟩,⟨(R u109 Z2317 109),Z6052,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3352,(R (R Z7404 u16 16) u80 80),Z3352,Z3352⟩⟩,⟨⟨(R Z561 u76 76),(R Z4773 u8 8),(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u29 Z1473 29),(R Z5399 u106 106),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u113 Z2519 113),(R (R Z6326 u16 16) u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3651,(R Z7492 u99 99),Z3651,Z3651⟩⟩,⟨⟨Z930,(R Z4932 u76 76),Z930,Z930⟩,⟨(R Z1655 u80 80),(R Z5596 u126 126),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2720 113),(R Z6574 u99 99),(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3883,(R (R Z7802 u64 64) u104 104),Z3883,Z3883⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4048 u8 8),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z989,(R Z4973 u76 76),Z989,Z989⟩,⟨(R Z1787 u39 39),(R (R Z5644 u60 60) u124 124),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2802,Z6656,Z2802,Z2802⟩⟩,⟨⟨Z174,(R (R Z4304 u60 60) u124 124),Z174,Z174⟩,⟨(R u24 Z1155 24),(R Z5120 u106 106),(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z2189,Z5853,Z2189,Z2189⟩,⟨(R Z3047 u124 124),(R (R Z7188 u16 16) u80 80),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),Z4680,(R (R (R Z403 u80 80) u88 88) u104 104),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨Z1369,Z5271,Z1369,Z1369⟩,⟨(R u45 Z2386 45),(R Z6134 u99 99),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3458,(R (R Z7438 u16 16) u80 80),Z3458,Z3458⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4816 u8 8),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1501 29),(R Z5441 u126 126),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2557 113),Z6380,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3739,Z7590,Z3739,Z3739⟩⟩⟩,⟨⟨⟨Z35,(R (R Z4114 u76 76) u126 126),Z35,Z35⟩,⟨Z1005,(R Z5001 u76 76),Z1005,Z1005⟩,⟨Z1830,Z5694,Z1830,Z1830⟩,⟨(R u103 Z2833 103),(R (R Z6780 u16 16) u80 80),(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨(R u65 Z226 65),Z4380,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u24 Z1203 24),(R Z5172 u106 106),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R Z2240 u99 99),Z5964,(R Z2240 u99 99),(R Z2240 u99 99)⟩,⟨Z3242,(R (R Z7293 u16 16) u80 80),Z3242,Z3242⟩⟩,⟨⟨Z476,(R (R Z4726 u60 60) u124 124),Z476,Z476⟩,⟨Z1404,(R (R (R Z5310 u60 60) u124 124) u126 126),Z1404,Z1404⟩,⟨(R Z2457 u16 16),Z6224,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3545,(R (R (R Z7457 u16 16) u80 80) u99 99),Z3545,Z3545⟩⟩,⟨⟨(R Z748 u16 16),(R (R Z4857 u8 8) u126 126),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1553,(R Z5501 u126 126),Z1553,Z1553⟩,⟨(R u113 Z2605 113),Z6428,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3800,(R Z7717 u64 64),Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4178 u60 60) u124 124),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1037 u88 88),(R (R (R Z5044 u60 60) u76 76) u124 124),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R (R Z1869 u99 99) u104 104),(R (R Z5736 u106 106) u126 126),(R (R Z1869 u99 99) u104 104),(R (R Z1869 u99 99) u104 104)⟩,⟨(R Z2888 u88 88),Z6811,(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨Z287,Z4466,Z287,Z287⟩,⟨(R u93 Z1292 93),Z5194,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R (R Z2290 u76 76) u106 106),Z6006,(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,⟨Z3318,Z7378,Z3318,Z3318⟩⟩,⟨⟨Z525,(R (R (R (R Z4748 u8 8) u60 60) u76 76) u124 124),Z525,Z525⟩,⟨Z1427,Z5353,Z1427,Z1427⟩,⟨(R u113 Z2507 113),(R (R Z6298 u16 16) u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3619,(R (R Z7474 u16 16) u80 80),Z3619,Z3619⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4907 u76 76),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1592 93),(R (R (R Z5569 u60 60) u106 106) u124 124),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨Z2667,Z6528,Z2667,Z2667⟩,⟨Z3861,(R (R Z7769 u99 99) u104 104),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4238,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u24 Z1108 24),(R Z5066 u106 106),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z2047,(R (R Z5780 u60 60) u124 124),Z2047,Z2047⟩,⟨(R (R (R Z2993 u106 106) u124 124) u126 126),(R (R Z6941 u16 16) u80 80),(R (R (R Z2993 u106 106) u124 124) u126 126),(R (R (R Z2993 u106 106) u124 124) u126 126)⟩⟩,⟨⟨Z332,Z4568,Z332,Z332⟩,⟨Z1346,Z5236,Z1346,Z1346⟩,⟨(R u109 Z2323 109),(R Z6066 u99 99),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3372,(R (R Z7409 u16 16) u80 80),Z3372,Z3372⟩⟩,⟨⟨Z568,(R Z4784 u8 8),Z568,Z568⟩,⟨(R u93 Z1485 93),(R (R Z5405 u60 60) u124 124),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u49 Z2525 49),(R (R Z6340 u16 16) u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3689,(R Z7500 u64 64),Z3689,Z3689⟩⟩,⟨⟨Z934,(R Z4939 u76 76),Z934,Z934⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5604,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2743,(R Z6584 u99 99),Z2743,Z2743⟩,⟨(R (R Z3974 u8 8) u76 76),(R (R Z7807 u64 64) u104 104),(R (R Z3974 u8 8) u76 76),(R (R Z3974 u8 8) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4058 u76 76),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z993,(R Z4978 u76 76),Z993,Z993⟩,⟨Z1818,Z5649,Z1818,Z1818⟩,⟨Z2817,Z6676,Z2817,Z2817⟩⟩,⟨⟨Z183,Z4322,Z183,Z183⟩,⟨Z1187,(R (R Z5124 u60 60) u124 124),Z1187,Z1187⟩,⟨Z2198,(R (R (R Z5860 u60 60) u124 124) u126 126),Z2198,Z2198⟩,⟨Z3051,(R (R (R Z7194 u16 16) u80 80) u104 104),Z3051,Z3051⟩⟩,⟨⟨Z429,(R Z4688 u126 126),Z429,Z429⟩,⟨Z1381,(R (R (R Z5295 u60 60) u106 106) u124 124),Z1381,Z1381⟩,⟨(R u109 Z2409 109),Z6156,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3465,(R (R (R Z7444 u16 16) u80 80) u99 99),Z3465,Z3465⟩⟩,⟨⟨(R Z694 u16 16),(R (R (R Z4823 u8 8) u60 60) u124 124),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u29 Z1505 29),Z5459,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2577 49),Z6392,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3760,Z7612,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4120 u76 76),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1009,(R Z5008 u76 76),Z1009,Z1009⟩,⟨Z1834,Z5698,Z1834,Z1834⟩,⟨(R u24 Z2844 24),(R (R (R Z6785 u16 16) u80 80) u104 104),(R u24 Z2844 24),(R u24 Z2844 24)⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),(R Z4414 u126 126),(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨(R u24 Z1210 24),(R (R Z5176 u106 106) u126 126),(R u24 Z1210 24),(R u24 Z1210 24)⟩,⟨Z2244,Z5974,Z2244,Z2244⟩,⟨Z3263,(R (R Z7300 u16 16) u80 80),Z3263,Z3263⟩⟩,⟨⟨Z502,(R Z4731 u126 126),Z502,Z502⟩,⟨Z1409,Z5316,Z1409,Z1409⟩,⟨(R (R Z2461 u16 16) u64 64),Z6242,(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,⟨Z3566,(R (R (R Z7462 u16 16) u80 80) u104 104),Z3566,Z3566⟩⟩,⟨⟨(R Z772 u80 80),(R (R (R Z4865 u8 8) u60 60) u124 124),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u29 Z1557 29),(R (R Z5507 u60 60) u124 124),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R Z2626 u99 99),Z6444,(R Z2626 u99 99),(R Z2626 u99 99)⟩,⟨Z3820,(R Z7729 u64 64),Z3820,Z3820⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4184 u126 126),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1041 u88 88),(R (R (R Z5048 u60 60) u76 76) u124 124),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R u102 Z1969 102),(R (R Z5740 u60 60) u124 124),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R (R Z2892 u88 88) u104 104),(R Z6840 u104 104),(R (R Z2892 u88 88) u104 104),(R (R Z2892 u88 88) u104 104)⟩⟩,⟨⟨(R u102 Z291 102),(R Z4486 u106 106),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1317,Z5207,Z1317,Z1317⟩,⟨(R (R (R Z2294 u76 76) u106 106) u124 124),Z6020,(R (R (R Z2294 u76 76) u106 106) u124 124),(R (R (R Z2294 u76 76) u106 106) u124 124)⟩,⟨Z3327,(R Z7387 u64 64),Z3327,Z3327⟩⟩,⟨⟨Z550,(R (R Z4761 u8 8) u106 106),Z550,Z550⟩,⟨Z1444,Z5367,Z1444,Z1444⟩,⟨(R u113 Z2511 113),(R (R Z6312 u16 16) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3635,(R (R Z7480 u16 16) u80 80),Z3635,Z3635⟩⟩,⟨⟨Z905,(R Z4916 u76 76),Z905,Z905⟩,⟨Z1606,Z5577,Z1606,Z1606⟩,⟨(R Z2676 u124 124),(R Z6540 u104 104),(R Z2676 u124 124),(R Z2676 u124 124)⟩,⟨Z3874,(R (R Z7781 u64 64) u99 99),Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4243 u60 60) u124 124),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1128,Z5075,Z1128,Z1128⟩,⟨(R (R Z2055 u8 8) u39 39),(R Z5839 u106 106),(R (R Z2055 u8 8) u39 39),(R (R Z2055 u8 8) u39 39)⟩,⟨Z2999,(R (R Z7068 u16 16) u80 80),Z2999,Z2999⟩⟩,⟨⟨(R u103 Z336 103),(R (R Z4580 u60 60) u124 124),(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1350,(R Z5245 u126 126),Z1350,Z1350⟩,⟨(R u45 Z2330 45),Z6078,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3382,(R (R (R Z7414 u16 16) u80 80) u99 99),Z3382,Z3382⟩⟩,⟨⟨Z575,(R Z4789 u8 8),Z575,Z575⟩,⟨(R u93 Z1489 93),Z5411,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u49 Z2529 49),(R (R Z6344 u16 16) u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3707,Z7517,Z3707,Z3707⟩⟩,⟨⟨Z960,(R (R (R Z4949 u60 60) u76 76) u124 124),Z960,Z960⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5611,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R Z2755 u38 38),(R Z6596 u99 99),(R Z2755 u38 38),(R Z2755 u38 38)⟩,⟨(R Z3994 u8 8),(R Z7832 u64 64),(R Z3994 u8 8),(R Z3994 u8 8)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4070 u76 76),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z997,(R Z4986 u76 76),Z997,Z997⟩,⟨Z1822,(R Z5656 u106 106),Z1822,Z1822⟩,⟨Z2822,Z6704,Z2822,Z2822⟩⟩,⟨⟨Z190,(R Z4342 u106 106),Z190,Z190⟩,⟨Z1193,(R Z5136 u126 126),Z1193,Z1193⟩,⟨Z2211,(R Z5864 u126 126),Z2211,Z2211⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z7199 u16 16) u80 80),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4700 u60 60) u124 124),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1391,(R (R Z5300 u60 60) u124 124),Z1391,Z1391⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6184,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3491,(R (R Z7448 u16 16) u80 80),Z3491,Z3491⟩⟩,⟨⟨(R Z719 u80 80),(R (R (R Z4835 u8 8) u60 60) u124 124),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u29 Z1509 29),(R (R Z5470 u60 60) u124 124),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u49 Z2587 49),Z6412,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3767,(R Z7700 u99 99),Z3767,Z3767⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4132,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1023,(R Z5015 u76 76),Z1023,Z1023⟩,⟨Z1838,(R (R (R Z5705 u60 60) u124 124) u126 126),Z1838,Z1838⟩,⟨Z2852,(R (R Z6789 u16 16) u80 80),Z2852,Z2852⟩⟩,⟨⟨Z275,Z4426,Z275,Z275⟩,⟨(R u24 Z1219 24),Z5183,(R u24 Z1219 24),(R u24 Z1219 24)⟩,⟨Z2251,Z5988,Z2251,Z2251⟩,⟨Z3310,Z7310,Z3310,Z3310⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R (R Z4736 u8 8) u76 76),(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨Z1413,Z5335,Z1413,Z1413⟩,⟨(R (R Z2485 u80 80) u104 104),(R Z6258 u99 99),(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,⟨Z3589,(R (R (R Z7466 u16 16) u80 80) u104 104),Z3589,Z3589⟩⟩,⟨⟨Z830,(R (R Z4888 u8 8) u106 106),Z830,Z830⟩,⟨(R u29 Z1568 29),(R (R Z5529 u60 60) u124 124),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨Z2651,(R Z6500 u99 99),Z2651,Z2651⟩,⟨Z3825,(R (R Z7740 u64 64) u99 99),Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4194,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u93 Z1076 93),(R Z5053 u76 76),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R (R u102 (R Z1973 u101 101) 102) u104 104),(R Z5745 u126 126),(R (R u102 (R Z1973 u101 101) 102) u104 104),(R (R u102 (R Z1973 u101 101) 102) u104 104)⟩,⟨(R u113 Z2933 113),(R Z6850 u99 99),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z300,(R Z4506 u126 126),Z300,Z300⟩,⟨Z1327,Z5217,Z1327,Z1327⟩,⟨(R u45 Z2312 45),(R (R Z6044 u16 16) u80 80),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3333,(R (R Z7400 u16 16) u80 80),Z3333,Z3333⟩⟩,⟨⟨Z556,(R Z4768 u8 8),Z556,Z556⟩,⟨(R (R Z1464 u76 76) u124 124),Z5376,(R (R Z1464 u76 76) u124 124),(R (R Z1464 u76 76) u124 124)⟩,⟨(R u113 Z2515 113),(R (R (R Z6318 u16 16) u80 80) u104 104),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3644,(R (R (R Z7485 u16 16) u64 64) u80 80),Z3644,Z3644⟩⟩,⟨⟨Z921,(R Z4920 u76 76),Z921,Z921⟩,⟨Z1639,(R (R (R Z5584 u60 60) u124 124) u126 126),Z1639,Z1639⟩,⟨(R u49 Z2682 49),Z6560,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3879,(R Z7798 u104 104),Z3879,Z3879⟩⟩⟩,⟨⟨⟨Z141,(R Z4248 u126 126),Z141,Z141⟩,⟨(R Z1142 u88 88),Z5087,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u109 Z2128 109),(R (R (R Z5844 u60 60) u106 106) u124 124),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z3018,Z7082,Z3018,Z3018⟩⟩,⟨⟨(R u103 Z344 103),(R (R (R Z4662 u60 60) u106 106) u124 124),(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1356,Z5253,Z1356,Z1356⟩,⟨(R u45 Z2336 45),Z6092,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3422,(R (R Z7418 u16 16) u80 80),Z3422,Z3422⟩⟩,⟨⟨Z585,(R (R (R Z4796 u8 8) u60 60) u124 124),Z585,Z585⟩,⟨(R u93 Z1493 93),(R (R Z5416 u60 60) u124 124),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2549 113),Z6352,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3718,(R Z7532 u99 99),Z3718,Z3718⟩⟩,⟨⟨Z969,(R Z4955 u76 76),Z969,Z969⟩,⟨(R Z1734 u38 38),(R Z5634 u106 106),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u102 Z2770 102),(R Z6612 u104 104),(R u102 Z2770 102),(R u102 Z2770 102)⟩,(R Z4034 u8 8)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4042 u8 8) u126 126),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z985,(R Z4965 u76 76),Z985,Z985⟩,⟨(R u102 Z1757 102),(R (R Z5640 u60 60) u124 124),(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R Z2782 u126 126),Z6630,(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨(R Z166 u8 8),Z4262,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R Z1147 u88 88),(R Z5113 u126 126),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2156,(R (R (R (R Z5850 u60 60) u106 106) u124 124) u126 126),Z2156,Z2156⟩,⟨Z3043,Z7158,Z3043,Z3043⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),(R (R Z4668 u106 106) u126 126),(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1362,Z5264,Z1362,Z1362⟩,⟨Z2382,(R (R Z6112 u16 16) u80 80),Z2382,Z2382⟩,⟨Z3452,(R (R (R Z7435 u16 16) u80 80) u99 99),Z3452,Z3452⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4809 u8 8),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1498 93),Z5432,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u113 Z2554 113),(R Z6368 u99 99),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3733,(R Z7580 u104 104),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z4110 u60 60) u76 76) u124 124),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u24 Z1002 24),(R Z4997 u76 76),(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨Z1827,(R Z5687 u106 106),Z1827,Z1827⟩,⟨(R u103 Z2830 103),Z6766,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨(R u1 Z195 1),Z4368,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1199 u88 88),Z5147,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R Z2236 u99 99),(R (R (R Z5872 u60 60) u124 124) u126 126),(R Z2236 u99 99),(R Z2236 u99 99)⟩,⟨Z3211,(R Z7269 u104 104),Z3211,Z3211⟩⟩,⟨⟨Z471,(R (R (R Z4722 u60 60) u124 124) u126 126),Z471,Z471⟩,⟨Z1400,Z5306,Z1400,Z1400⟩,⟨(R u109 Z2424 109),(R Z6202 u104 104),(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3501,(R (R (R Z7454 u16 16) u80 80) u99 99),Z3501,Z3501⟩⟩,⟨⟨(R Z745 u16 16),(R (R Z4852 u8 8) u106 106),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u93 Z1531 93),(R Z5493 u106 106),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨Z2600,Z6422,Z2600,Z2600⟩,⟨Z3793,(R Z7709 u104 104),Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4167,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1031,(R (R (R Z5040 u76 76) u106 106) u126 126),Z1031,Z1031⟩,⟨(R (R Z1865 u99 99) u104 104),(R Z5733 u106 106),(R (R Z1865 u99 99) u104 104),(R (R Z1865 u99 99) u104 104)⟩,⟨Z2868,Z6801,Z2868,Z2868⟩⟩,⟨⟨Z284,(R (R Z4458 u60 60) u124 124),Z284,Z284⟩,⟨(R u93 Z1281 93),(R (R Z5191 u60 60) u124 124),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R Z2266 u60 60),(R Z5998 u104 104),(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨(R Z3315 u124 124),(R Z7374 u104 104),(R Z3315 u124 124),(R Z3315 u124 124)⟩⟩,⟨⟨Z518,(R (R Z4741 u8 8) u76 76),Z518,Z518⟩,⟨Z1421,Z5348,Z1421,Z1421⟩,⟨(R u49 Z2495 49),Z6288,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3615,(R (R Z7471 u16 16) u80 80),Z3615,Z3615⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R (R Z4902 u8 8) u60 60) u124 124),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1583 93),(R Z5540 u126 126),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨Z2661,Z6516,Z2661,Z2661⟩,⟨Z3855,Z7749,Z3855,Z3855⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4227 u106 106),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1095,Z5060,Z1095,Z1095⟩,⟨(R (R u103 (R (R Z2026 u99 99) u101 101) 103) u104 104),(R Z5752 u126 126),(R (R u103 (R (R Z2026 u99 99) u101 101) 103) u104 104),(R (R u103 (R (R Z2026 u99 99) u101 101) 103) u104 104)⟩,⟨Z2963,(R Z6909 u104 104),Z2963,Z2963⟩⟩,⟨⟨Z329,(R Z4547 u126 126),Z329,Z329⟩,⟨Z1341,Z5230,Z1341,Z1341⟩,⟨(R u109 Z2318 109),Z6058,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3353,(R (R Z7405 u16 16) u80 80),Z3353,Z3353⟩⟩,⟨⟨(R Z562 u76 76),(R Z4774 u8 8),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u29 Z1476 29),(R (R (R Z5400 u60 60) u106 106) u124 124),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u113 Z2521 113),(R (R Z6328 u16 16) u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3665,Z7494,Z3665,Z3665⟩⟩,⟨⟨Z931,(R Z4933 u76 76),Z931,Z931⟩,⟨(R (R Z1656 u80 80) u88 88),Z5597,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R Z2731 u101 101),(R Z6576 u99 99),(R Z2731 u101 101),(R Z2731 u101 101)⟩,⟨Z3885,(R Z7803 u104 104),Z3885,Z3885⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4050 u76 76),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u24 Z990 24),(R Z4974 u76 76),(R u24 Z990 24),(R u24 Z990 24)⟩,⟨(R Z1788 u39 39),Z5646,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R Z2810 u39 39),Z6660,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z177,Z4310,Z177,Z177⟩,⟨(R u24 Z1158 24),Z5121,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z2191,(R (R Z5854 u60 60) u124 124),Z2191,Z2191⟩,⟨(R Z3048 u124 124),(R (R Z7189 u16 16) u80 80),(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨(R (R (R Z404 u80 80) u88 88) u104 104),(R (R Z4682 u60 60) u124 124),(R (R (R Z404 u80 80) u88 88) u104 104),(R (R (R Z404 u80 80) u88 88) u104 104)⟩,⟨Z1370,(R (R Z5274 u60 60) u124 124),Z1370,Z1370⟩,⟨(R u45 Z2394 45),(R Z6136 u99 99),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3460,(R (R Z7439 u16 16) u80 80),Z3460,Z3460⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4819 u8 8) u106 106),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1502 29),Z5442,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2558 113),Z6384,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3756,(R Z7605 u104 104),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4115 u76 76) u126 126),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u24 Z1006 24),(R (R Z5005 u76 76) u106 106),(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨Z1831,(R (R Z5695 u60 60) u124 124),Z1831,Z1831⟩,⟨Z2835,(R (R Z6782 u16 16) u80 80),Z2835,Z2835⟩⟩,⟨⟨(R u65 Z232 65),Z4402,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u24 Z1205 24),(R Z5173 u106 106),(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨(R Z2241 u99 99),Z5968,(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨Z3258,(R (R Z7296 u16 16) u80 80),Z3258,Z3258⟩⟩,⟨⟨Z477,(R (R Z4727 u60 60) u124 124),Z477,Z477⟩,⟨Z1406,(R (R Z5311 u60 60) u124 124),Z1406,Z1406⟩,⟨(R (R Z2458 u16 16) u64 64),Z6228,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3546,(R (R (R Z7459 u16 16) u80 80) u99 99),Z3546,Z3546⟩⟩,⟨⟨Z750,(R Z4858 u8 8),Z750,Z750⟩,⟨(R u29 Z1554 29),Z5502,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2612 113),Z6432,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3811,Z7718,Z3811,Z3811⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4179 u60 60) u124 124),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1038 u88 88),(R (R Z5045 u76 76) u126 126),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R Z1870 u104 104),(R Z5737 u106 106),(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨(R (R Z2889 u88 88) u104 104),Z6813,(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨(R u102 Z288 102),Z4469,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨(R u93 Z1299 93),Z5197,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R (R (R Z2291 u76 76) u106 106) u124 124),Z6008,(R (R (R Z2291 u76 76) u106 106) u124 124),(R (R (R Z2291 u76 76) u106 106) u124 124)⟩,⟨Z3319,Z7379,Z3319,Z3319⟩⟩,⟨⟨Z530,(R (R (R Z4749 u8 8) u76 76) u126 126),Z530,Z530⟩,⟨Z1430,Z5357,Z1430,Z1430⟩,⟨(R u113 Z2508 113),(R (R Z6300 u16 16) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3620,(R (R Z7475 u16 16) u80 80),Z3620,Z3620⟩⟩,⟨⟨Z883,(R Z4908 u76 76),Z883,Z883⟩,⟨(R u93 Z1593 93),(R (R Z5570 u106 106) u126 126),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨Z2670,(R Z6534 u99 99),Z2670,Z2670⟩,⟨Z3866,(R (R Z7770 u99 99) u104 104),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4240,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u24 Z1111 24),Z5069,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R (R Z2051 u38 38) u39 39),(R (R Z5783 u60 60) u124 124),(R (R Z2051 u38 38) u39 39),(R (R Z2051 u38 38) u39 39)⟩,⟨(R (R Z2994 u124 124) u126 126),(R (R Z6943 u16 16) u80 80),(R (R Z2994 u124 124) u126 126),(R (R Z2994 u124 124) u126 126)⟩⟩,⟨⟨(R u103 Z333 103),(R (R Z4577 u60 60) u124 124),(R u103 Z333 103),(R u103 Z333 103)⟩,⟨Z1347,(R Z5240 u106 106),Z1347,Z1347⟩,⟨(R u109 Z2324 109),(R Z6068 u99 99),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3373,(R (R (R Z7410 u16 16) u64 64) u80 80),Z3373,Z3373⟩⟩,⟨⟨Z569,(R Z4785 u8 8),Z569,Z569⟩,⟨(R u93 Z1486 93),Z5408,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u49 Z2526 49),(R (R Z6341 u16 16) u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3690,(R Z7513 u99 99),Z3690,Z3690⟩⟩,⟨⟨Z936,(R Z4946 u76 76),Z936,Z936⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5605 u60 60) u124 124),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2745,(R Z6586 u99 99),Z2745,Z2745⟩,⟨(R Z3988 u8 8),(R Z7808 u104 104),(R Z3988 u8 8),(R Z3988 u8 8)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4062 u76 76),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u24 Z994 24),(R Z4980 u76 76),(R u24 Z994 24),(R u24 Z994 24)⟩,⟨Z1819,(R (R (R Z5650 u60 60) u124 124) u126 126),Z1819,Z1819⟩,⟨(R u103 Z2819 103),Z6680,(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨Z186,Z4326,Z186,Z186⟩,⟨Z1190,Z5126,Z1190,Z1190⟩,⟨Z2199,(R (R Z5861 u60 60) u124 124),Z2199,Z2199⟩,⟨(R u45 (R u29 Z3115 29) 45),(R (R Z7195 u16 16) u80 80),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u65 Z434 65),Z4692,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1383,(R (R Z5296 u106 106) u126 126),Z1383,Z1383⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6164,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3467,(R (R (R Z7445 u16 16) u80 80) u104 104),Z3467,Z3467⟩⟩,⟨⟨(R Z695 u16 16),(R (R Z4824 u8 8) u126 126),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u29 Z1506 29),(R (R Z5461 u60 60) u124 124),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u49 Z2578 49),Z6394,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3762,(R Z7617 u64 64),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4124,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1017,(R (R (R Z5009 u60 60) u76 76) u124 124),Z1017,Z1017⟩,⟨Z1835,(R (R Z5699 u60 60) u124 124),Z1835,Z1835⟩,⟨Z2846,(R (R Z6786 u16 16) u80 80),Z2846,Z2846⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z4418,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨(R u24 Z1212 24),(R Z5177 u106 106),(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨Z2246,Z5976,Z2246,Z2246⟩,⟨Z3298,(R (R Z7302 u16 16) u80 80),Z3298,Z3298⟩⟩,⟨⟨(R Z506 u76 76),(R Z4732 u126 126),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1410,Z5322,Z1410,Z1410⟩,⟨Z2467,Z6244,Z2467,Z2467⟩,⟨Z3572,(R (R (R Z7463 u16 16) u80 80) u104 104),Z3572,Z3572⟩⟩,⟨⟨(R Z773 u80 80),(R (R Z4885 u8 8) u106 106),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u29 Z1565 29),(R (R Z5518 u60 60) u124 124),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨Z2628,(R Z6448 u64 64),Z2628,Z2628⟩,⟨Z3821,(R Z7732 u64 64),Z3821,Z3821⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4186,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1042,(R (R Z5049 u76 76) u126 126),Z1042,Z1042⟩,⟨(R u102 Z1970 102),(R Z5741 u126 126),(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R u49 Z2895 49),Z6841,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u102 Z292 102),Z4498,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1321,Z5208,Z1321,Z1321⟩,⟨(R u45 Z2297 45),Z6024,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3328,(R Z7394 u64 64),Z3328,Z3328⟩⟩,⟨⟨Z551,(R (R (R Z4765 u8 8) u60 60) u124 124),Z551,Z551⟩,⟨Z1450,Z5368,Z1450,Z1450⟩,⟨(R u113 Z2512 113),(R (R (R Z6313 u16 16) u80 80) u99 99),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3639,(R (R Z7481 u16 16) u80 80),Z3639,Z3639⟩⟩,⟨⟨Z906,(R Z4917 u76 76),Z906,Z906⟩,⟨(R u24 Z1611 24),(R (R Z5578 u60 60) u124 124),(R u24 Z1611 24),(R u24 Z1611 24)⟩,⟨(R Z2678 u124 124),Z6542,(R Z2678 u124 124),(R Z2678 u124 124)⟩,⟨Z3875,(R Z7782 u99 99),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4244 u60 60) u124 124),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1138,(R Z5081 u106 106),Z1138,Z1138⟩,⟨(R u45 Z2084 45),(R (R (R Z5840 u60 60) u106 106) u124 124),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z3011,(R (R Z7071 u16 16) u80 80),Z3011,Z3011⟩⟩,⟨⟨(R u103 Z341 103),(R Z4584 u126 126),(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1353,Z5246,Z1353,Z1353⟩,⟨(R u45 Z2332 45),Z6080,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3384,(R (R (R Z7415 u16 16) u80 80) u104 104),Z3384,Z3384⟩⟩,⟨⟨Z579,(R (R Z4792 u8 8) u106 106),Z579,Z579⟩,⟨(R u93 Z1490 93),(R (R Z5412 u60 60) u124 124),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u49 Z2530 49),(R (R (R Z6346 u16 16) u64 64) u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3708,Z7519,Z3708,Z3708⟩⟩,⟨⟨Z962,(R (R Z4950 u76 76) u126 126),Z962,Z962⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5614 u60 60) u124 124),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2757 u38 38),(R Z6604 u104 104),(R Z2757 u38 38),(R Z2757 u38 38)⟩,⟨(R Z3996 u8 8),Z7833,(R Z3996 u8 8),(R Z3996 u8 8)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4074 u76 76),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z998,(R Z4987 u76 76),Z998,Z998⟩,⟨Z1823,Z5658,Z1823,Z1823⟩,⟨(R u103 Z2823 103),(R Z6712 u64 64),(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨(R Z191 u76 76),Z4348,(R Z191 u76 76),(R Z191 u76 76)⟩,⟨(R Z1195 u88 88),Z5137,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2212,(R (R (R Z5866 u60 60) u124 124) u126 126),Z2212,Z2212⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z7200 u16 16) u80 80),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z455,(R Z4702 u126 126),Z455,Z455⟩,⟨Z1392,Z5302,Z1392,Z1392⟩,⟨(R u109 Z2420 109),Z6192,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3495,(R (R Z7449 u16 16) u80 80),Z3495,Z3495⟩⟩,⟨⟨(R Z720 u80 80),(R (R Z4836 u8 8) u126 126),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u29 Z1510 29),(R Z5471 u126 126),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u49 Z2588 49),(R Z6414 u99 99),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3769,(R Z7702 u99 99),Z3769,Z3769⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4134,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1024,(R (R (R Z5018 u60 60) u76 76) u124 124),Z1024,Z1024⟩,⟨Z1858,(R (R Z5706 u60 60) u124 124),Z1858,Z1858⟩,⟨(R u24 Z2853 24),(R (R Z6790 u16 16) u80 80),(R u24 Z2853 24),(R u24 Z2853 24)⟩⟩,⟨⟨Z276,(R Z4442 u106 106),Z276,Z276⟩,⟨(R u24 (R Z1224 u8 8) 24),(R (R Z5184 u60 60) u124 124),(R u24 (R Z1224 u8 8) 24),(R u24 (R Z1224 u8 8) 24)⟩,⟨Z2253,Z5990,Z2253,Z2253⟩,⟨(R (R Z3311 u124 124) u126 126),(R Z7311 u99 99),(R (R Z3311 u124 124) u126 126),(R (R Z3311 u124 124) u126 126)⟩⟩,⟨⟨(R Z510 u106 106),(R (R Z4737 u8 8) u76 76),(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1414,Z5339,Z1414,Z1414⟩,⟨(R (R Z2486 u80 80) u104 104),(R Z6260 u99 99),(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩,⟨Z3591,(R (R (R (R Z7467 u16 16) u64 64) u80 80) u104 104),Z3591,Z3591⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R (R Z4891 u8 8) u60 60) u124 124),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1569 29),Z5531,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R Z2652 u60 60),(R Z6504 u104 104),(R Z2652 u60 60),(R Z2652 u60 60)⟩,⟨Z3843,(R Z7741 u104 104),Z3843,Z3843⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4200,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u93 Z1077 93),(R (R (R (R Z5054 u60 60) u76 76) u124 124) u126 126),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R (R u102 (R Z1974 u101 101) 102) u104 104),Z5746,(R (R u102 (R Z1974 u101 101) 102) u104 104),(R (R u102 (R Z1974 u101 101) 102) u104 104)⟩,⟨Z2942,(R Z6856 u104 104),Z2942,Z2942⟩⟩,⟨⟨Z314,Z4510,Z314,Z314⟩,⟨Z1328,Z5218,Z1328,Z1328⟩,⟨(R u109 Z2313 109),Z6046,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3337,(R (R Z7401 u16 16) u80 80),Z3337,Z3337⟩⟩,⟨⟨Z557,(R Z4769 u8 8),Z557,Z557⟩,⟨(R (R Z1465 u76 76) u124 124),Z5378,(R (R Z1465 u76 76) u124 124),(R (R Z1465 u76 76) u124 124)⟩,⟨(R u113 Z2516 113),(R (R (R Z6320 u16 16) u80 80) u104 104),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3645,(R (R Z7486 u16 16) u80 80),Z3645,Z3645⟩⟩,⟨⟨Z922,(R Z4921 u76 76),Z922,Z922⟩,⟨Z1645,(R Z5586 u126 126),Z1645,Z1645⟩,⟨(R u49 Z2693 49),Z6564,(R u49 Z2693 49),(R u49 Z2693 49)⟩,⟨Z3880,(R Z7799 u104 104),Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z4250,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R Z1143 u88 88),Z5092,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R Z2133 u106 106),(R Z5846 u106 106),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R Z3023 u60 60),Z7084,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R u103 Z345 103),(R (R (R Z4663 u60 60) u106 106) u124 124),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1357,(R (R Z5255 u60 60) u124 124),Z1357,Z1357⟩,⟨(R u45 Z2339 45),Z6094,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3430,(R (R Z7419 u16 16) u80 80),Z3430,Z3430⟩⟩,⟨⟨(R Z587 u16 16),(R Z4799 u8 8),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u93 Z1494 93),(R Z5417 u126 126),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u113 Z2550 113),Z6358,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3719,(R Z7533 u99 99),Z3719,Z3719⟩⟩,⟨⟨Z970,(R Z4961 u76 76),Z970,Z970⟩,⟨(R Z1735 u38 38),(R (R (R Z5635 u60 60) u106 106) u124 124),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u102 Z2772 102),(R Z6616 u104 104),(R u102 Z2772 102),(R u102 Z2772 102)⟩,(R Z4036 u8 8)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4044 u8 8) u126 126),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z986,(R Z4968 u76 76),Z986,Z986⟩,⟨(R Z1762 u106 106),(R Z5641 u126 126),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2787,Z6636,Z2787,Z2787⟩⟩,⟨⟨(R Z167 u8 8),Z4293,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z1148,Z5114,Z1148,Z1148⟩,⟨Z2158,(R (R (R Z5851 u60 60) u106 106) u124 124),Z2158,Z2158⟩,⟨Z3044,Z7164,Z3044,Z3044⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),(R Z4670 u106 106),(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨Z1365,(R (R Z5265 u60 60) u124 124),Z1365,Z1365⟩,⟨(R u45 Z2383 45),Z6114,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3454,(R (R (R Z7436 u16 16) u80 80) u104 104),Z3454,Z3454⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R (R (R Z4810 u8 8) u60 60) u124 124),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u93 Z1499 93),Z5439,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u113 Z2555 113),Z6376,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3735,Z7582,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z4111 u60 60) u76 76) u124 124),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1003,(R (R (R Z4999 u60 60) u76 76) u124 124),Z1003,Z1003⟩,⟨Z1828,(R (R (R Z5690 u60 60) u106 106) u124 124),Z1828,Z1828⟩,⟨Z2831,(R Z6770 u99 99),Z2831,Z2831⟩⟩,⟨⟨(R u1 Z207 1),Z4370,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1200,(R (R Z5154 u60 60) u124 124),Z1200,Z1200⟩,⟨(R Z2237 u99 99),Z5956,(R Z2237 u99 99),(R Z2237 u99 99)⟩,⟨(R Z3234 u64 64),Z7275,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z472,(R (R (R Z4723 u60 60) u124 124) u126 126),Z472,Z472⟩,⟨Z1401,(R (R Z5307 u60 60) u124 124),Z1401,Z1401⟩,⟨Z2435,Z6216,Z2435,Z2435⟩,⟨Z3505,(R (R (R Z7455 u16 16) u80 80) u99 99),Z3505,Z3505⟩⟩,⟨⟨(R Z746 u16 16),(R Z4855 u8 8),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u93 Z1532 93),(R (R Z5496 u60 60) u124 124),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2602 113),Z6424,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3794,(R Z7710 u104 104),Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4174,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1035,(R (R Z5041 u76 76) u106 106),Z1035,Z1035⟩,⟨(R (R Z1866 u99 99) u104 104),(R Z5734 u106 106),(R (R Z1866 u99 99) u104 104),(R (R Z1866 u99 99) u104 104)⟩,⟨Z2871,(R Z6809 u99 99),Z2871,Z2871⟩⟩,⟨⟨Z285,(R (R Z4459 u60 60) u124 124),Z285,Z285⟩,⟨(R u93 Z1286 93),(R Z5192 u126 126),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2273,(R Z6000 u104 104),Z2273,Z2273⟩,⟨(R (R Z3316 u124 124) u126 126),(R Z7375 u104 104),(R (R Z3316 u124 124) u126 126),(R (R Z3316 u124 124) u126 126)⟩⟩,⟨⟨Z519,(R (R (R Z4744 u8 8) u76 76) u106 106),Z519,Z519⟩,⟨Z1424,(R (R Z5349 u60 60) u124 124),Z1424,Z1424⟩,⟨(R u49 Z2505 49),(R (R Z6294 u16 16) u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3616,(R (R Z7472 u16 16) u80 80),Z3616,Z3616⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4903 u8 8) u126 126),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1590 93),(R (R Z5548 u60 60) u124 124),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2664,Z6520,Z2664,Z2664⟩,⟨Z3856,Z7750,Z3856,Z3856⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4231,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1105,Z5061,Z1105,Z1105⟩,⟨(R (R u103 (R Z2027 u101 101) 103) u104 104),(R (R (R Z5771 u60 60) u106 106) u124 124),(R (R u103 (R Z2027 u101 101) 103) u104 104),(R (R u103 (R Z2027 u101 101) 103) u104 104)⟩,⟨Z2965,Z6918,Z2965,Z2965⟩⟩,⟨⟨(R u103 Z330 103),Z4550,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1344,(R (R Z5232 u60 60) u124 124),Z1344,Z1344⟩,⟨(R u109 Z2320 109),Z6060,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3357,(R (R Z7406 u16 16) u80 80),Z3357,Z3357⟩⟩,⟨⟨(R Z563 u76 76),(R (R (R Z4781 u8 8) u60 60) u124 124),(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u29 Z1483 29),Z5403,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u49 Z2523 49),(R (R Z6330 u16 16) u80 80),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3668,Z7495,Z3668,Z3668⟩⟩,⟨⟨Z932,(R (R (R Z4934 u60 60) u76 76) u124 124),Z932,Z932⟩,⟨(R (R Z1657 u80 80) u88 88),(R Z5601 u106 106),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨Z2734,(R Z6578 u99 99),Z2734,Z2734⟩,⟨Z3886,(R Z7804 u104 104),Z3886,Z3886⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4052 u76 76),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z991,(R Z4975 u76 76),Z991,Z991⟩,⟨Z1789,(R (R Z5647 u60 60) u124 124),Z1789,Z1789⟩,⟨Z2815,Z6664,Z2815,Z2815⟩⟩,⟨⟨Z179,Z4314,Z179,Z179⟩,⟨Z1160,Z5122,Z1160,Z1160⟩,⟨Z2193,(R Z5855 u126 126),Z2193,Z2193⟩,⟨(R Z3049 u124 124),(R (R Z7191 u16 16) u80 80),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),(R (R Z4683 u60 60) u124 124),(R (R (R Z405 u80 80) u88 88) u104 104),(R (R (R Z405 u80 80) u88 88) u104 104)⟩,⟨Z1376,(R Z5292 u106 106),Z1376,Z1376⟩,⟨(R u45 Z2395 45),(R Z6138 u104 104),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3462,(R (R Z7442 u16 16) u80 80),Z3462,Z3462⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4820 u8 8),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1503 29),Z5443,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨Z2575,Z6386,Z2575,Z2575⟩,⟨Z3758,(R Z7606 u104 104),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4116 u76 76) u126 126),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u24 Z1007 24),(R Z5006 u76 76),(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨Z1832,(R Z5696 u126 126),Z1832,Z1832⟩,⟨Z2840,(R (R Z6783 u16 16) u80 80),Z2840,Z2840⟩⟩,⟨⟨(R Z244 u101 101),Z4406,(R Z244 u101 101),(R Z244 u101 101)⟩,⟨(R u24 Z1206 24),(R Z5174 u106 106),(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨Z2242,(R (R Z5970 u16 16) u80 80),Z2242,Z2242⟩,⟨Z3260,(R (R (R Z7298 u16 16) u80 80) u99 99),Z3260,Z3260⟩⟩,⟨⟨Z478,(R (R Z4728 u60 60) u124 124),Z478,Z478⟩,⟨Z1407,(R Z5312 u126 126),Z1407,Z1407⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z6236 u16 16) u80 80),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3559,(R (R (R (R Z7460 u16 16) u64 64) u80 80) u99 99),Z3559,Z3559⟩⟩,⟨⟨Z767,(R Z4862 u8 8),Z767,Z767⟩,⟨(R u29 Z1555 29),(R (R Z5503 u60 60) u124 124),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2614 113),Z6436,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3813,Z7720,Z3813,Z3813⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4180 u60 60) u124 124),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1039,(R Z5046 u76 76),Z1039,Z1039⟩,⟨(R (R Z1894 u38 38) u39 39),Z5738,(R (R Z1894 u38 38) u39 39),(R (R Z1894 u38 38) u39 39)⟩,⟨(R (R Z2890 u88 88) u104 104),(R Z6831 u104 104),(R (R Z2890 u88 88) u104 104),(R (R Z2890 u88 88) u104 104)⟩⟩,⟨⟨(R u102 Z289 102),Z4470,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨Z1307,Z5203,Z1307,Z1307⟩,⟨(R (R (R Z2292 u76 76) u106 106) u124 124),Z6012,(R (R (R Z2292 u76 76) u106 106) u124 124),(R (R (R Z2292 u76 76) u106 106) u124 124)⟩,⟨Z3320,Z7380,Z3320,Z3320⟩⟩,⟨⟨Z531,(R (R Z4750 u8 8) u76 76),Z531,Z531⟩,⟨Z1440,(R (R Z5360 u60 60) u124 124),Z1440,Z1440⟩,⟨(R u113 Z2509 113),(R (R Z6308 u16 16) u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3632,(R (R Z7477 u16 16) u80 80),Z3632,Z3632⟩⟩,⟨⟨Z894,(R (R Z4914 u76 76) u106 106),Z894,Z894⟩,⟨(R u93 Z1594 93),(R Z5571 u106 106),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨Z2673,(R Z6536 u99 99),Z2673,Z2673⟩,⟨Z3868,(R (R (R Z7775 u64 64) u99 99) u104 104),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4241 u60 60) u124 124),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1114,(R (R Z5070 u60 60) u124 124),Z1114,Z1114⟩,⟨(R (R (R Z2052 u8 8) u38 38) u39 39),(R (R (R Z5786 u60 60) u124 124) u126 126),(R (R (R Z2052 u8 8) u38 38) u39 39),(R (R (R Z2052 u8 8) u38 38) u39 39)⟩,⟨(R (R (R Z2995 u106 106) u124 124) u126 126),(R (R Z6944 u16 16) u80 80),(R (R (R Z2995 u106 106) u124 124) u126 126),(R (R (R Z2995 u106 106) u124 124) u126 126)⟩⟩,⟨⟨Z334,(R (R Z4578 u60 60) u124 124),Z334,Z334⟩,⟨Z1348,Z5242,Z1348,Z1348⟩,⟨(R u109 (R Z2328 u101 101) 109),(R Z6070 u104 104),(R u109 (R Z2328 u101 101) 109),(R u109 (R Z2328 u101 101) 109)⟩,⟨Z3375,(R (R Z7412 u16 16) u80 80),Z3375,Z3375⟩⟩,⟨⟨Z573,(R Z4787 u8 8),Z573,Z573⟩,⟨(R u93 Z1487 93),(R (R Z5409 u60 60) u124 124),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u49 Z2527 49),(R (R Z6342 u16 16) u80 80),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3691,Z7515,Z3691,Z3691⟩⟩,⟨⟨Z943,(R Z4947 u76 76),Z943,Z943⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5606 u126 126),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2749,(R Z6588 u99 99),Z2749,Z2749⟩,⟨(R Z3990 u8 8),(R Z7809 u104 104),(R Z3990 u8 8),(R Z3990 u8 8)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4066 u76 76),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u24 Z995 24),(R (R Z4984 u76 76) u106 106),(R u24 Z995 24),(R u24 Z995 24)⟩,⟨Z1820,(R (R Z5651 u60 60) u124 124),Z1820,Z1820⟩,⟨Z2820,Z6692,Z2820,Z2820⟩⟩,⟨⟨(R Z188 u76 76),Z4328,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z1191,Z5132,Z1191,Z1191⟩,⟨Z2205,(R Z5862 u126 126),Z2205,Z2205⟩,⟨(R u45 (R u29 Z3121 29) 45),(R (R Z7197 u16 16) u80 80),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4697 u60 60) u124 124),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1388,(R Z5297 u106 106),Z1388,Z1388⟩,⟨(R u109 Z2411 109),Z6178,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3488,(R (R Z7446 u16 16) u80 80),Z3488,Z3488⟩⟩,⟨⟨Z714,(R Z4828 u8 8),Z714,Z714⟩,⟨(R u29 Z1507 29),(R Z5466 u106 106),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u49 Z2579 49),Z6408,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3763,Z7618,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4126,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1018,(R (R Z5010 u76 76) u126 126),Z1018,Z1018⟩,⟨Z1836,Z5701,Z1836,Z1836⟩,⟨(R u24 Z2847 24),(R (R Z6787 u16 16) u80 80),(R u24 Z2847 24),(R u24 Z2847 24)⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z4420,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨(R u24 Z1214 24),(R (R Z5180 u60 60) u124 124),(R u24 Z1214 24),(R u24 Z1214 24)⟩,⟨Z2247,Z5978,Z2247,Z2247⟩,⟨Z3299,(R (R Z7305 u16 16) u80 80),Z3299,Z3299⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R (R Z4733 u8 8) u76 76),(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨Z1411,Z5326,Z1411,Z1411⟩,⟨Z2473,Z6252,Z2473,Z2473⟩,⟨Z3574,(R (R (R Z7464 u16 16) u80 80) u104 104),Z3574,Z3574⟩⟩,⟨⟨(R Z774 u80 80),(R (R (R (R Z4886 u8 8) u60 60) u106 106) u124 124),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u29 Z1566 29),Z5526,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R Z2649 u60 60),Z6496,(R Z2649 u60 60),(R Z2649 u60 60)⟩,⟨Z3823,(R (R Z7733 u99 99) u104 104),Z3823,Z3823⟩⟩⟩,⟨⟨⟨Z87,Z4188,Z87,Z87⟩,⟨(R u29 Z1044 29),(R (R (R Z5051 u60 60) u76 76) u124 124),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R (R u102 (R Z1971 u101 101) 102) u104 104),Z5743,(R (R u102 (R Z1971 u101 101) 102) u104 104),(R (R u102 (R Z1971 u101 101) 102) u104 104)⟩,⟨(R u113 Z2921 113),(R (R Z6848 u99 99) u104 104),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u102 Z293 102),(R (R Z4502 u60 60) u124 124),(R u102 Z293 102),(R u102 Z293 102)⟩,⟨Z1322,Z5211,Z1322,Z1322⟩,⟨(R u45 Z2298 45),Z6034,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3329,(R Z7397 u64 64),Z3329,Z3329⟩⟩,⟨⟨Z554,(R (R Z4766 u8 8) u126 126),Z554,Z554⟩,⟨(R (R Z1462 u76 76) u124 124),(R (R Z5370 u60 60) u124 124),(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,⟨(R u113 Z2513 113),(R (R (R Z6314 u16 16) u80 80) u99 99),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3641,(R (R (R Z7482 u16 16) u64 64) u80 80),Z3641,Z3641⟩⟩,⟨⟨Z907,(R (R (R Z4918 u60 60) u76 76) u124 124),Z907,Z907⟩,⟨(R u24 Z1617 24),(R Z5579 u126 126),(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R Z2679 u124 124),Z6544,(R Z2679 u124 124),(R Z2679 u124 124)⟩,⟨Z3876,(R Z7788 u99 99),Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4246 u126 126),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1139,(R (R Z5085 u60 60) u124 124),Z1139,Z1139⟩,⟨(R u109 Z2121 109),(R (R Z5841 u106 106) u126 126),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z3016,(R (R Z7077 u16 16) u80 80),Z3016,Z3016⟩⟩,⟨⟨(R u103 Z342 103),Z4588,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1354,Z5248,Z1354,Z1354⟩,⟨(R u45 Z2333 45),Z6086,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3385,(R (R Z7416 u16 16) u80 80),Z3385,Z3385⟩⟩,⟨⟨Z580,(R Z4793 u8 8),Z580,Z580⟩,⟨(R u93 Z1491 93),Z5414,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u49 Z2531 49),(R (R (R Z6348 u16 16) u64 64) u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3710,(R Z7522 u99 99),Z3710,Z3710⟩⟩,⟨⟨Z967,(R Z4952 u76 76),Z967,Z967⟩,⟨Z1712,(R Z5632 u106 106),Z1712,Z1712⟩,⟨(R u102 Z2763 102),(R Z6606 u104 104),(R u102 Z2763 102),(R u102 Z2763 102)⟩,⟨(R Z4006 u8 8),Z7834,(R Z4006 u8 8),(R Z4006 u8 8)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4078 u76 76),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z999,(R (R (R Z4988 u60 60) u76 76) u124 124),Z999,Z999⟩,⟨Z1824,(R (R Z5660 u60 60) u124 124),Z1824,Z1824⟩,⟨(R u103 Z2827 103),(R Z6723 u104 104),(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R Z192 u76 76),Z4354,(R Z192 u76 76),(R Z192 u76 76)⟩,⟨(R Z1196 u88 88),(R Z5141 u106 106),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2219,(R (R Z5867 u60 60) u124 124),Z2219,Z2219⟩,⟨(R Z3180 u64 64),(R (R (R Z7201 u16 16) u64 64) u80 80),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z459,(R (R Z4710 u60 60) u124 124),Z459,Z459⟩,⟨Z1394,Z5303,Z1394,Z1394⟩,⟨(R u109 Z2421 109),Z6196,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3496,(R (R Z7451 u16 16) u80 80),Z3496,Z3496⟩⟩,⟨⟨(R Z721 u80 80),(R Z4837 u8 8),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u93 Z1527 93),(R Z5488 u106 106),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2589 49),(R Z6416 u99 99),(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3771,(R Z7705 u104 104),Z3771,Z3771⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4136,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1025,(R (R Z5037 u76 76) u106 106),Z1025,Z1025⟩,⟨Z1859,(R Z5707 u126 126),Z1859,Z1859⟩,⟨(R u24 Z2856 24),(R (R Z6791 u16 16) u80 80),(R u24 Z2856 24),(R u24 Z2856 24)⟩⟩,⟨⟨(R u102 Z277 102),Z4446,(R u102 Z277 102),(R u102 Z277 102)⟩,⟨(R u24 (R Z1226 u8 8) 24),(R (R Z5187 u60 60) u124 124),(R u24 (R Z1226 u8 8) 24),(R u24 (R Z1226 u8 8) 24)⟩,⟨Z2255,Z5992,Z2255,Z2255⟩,⟨(R (R Z3312 u124 124) u126 126),Z7314,(R (R Z3312 u124 124) u126 126),(R (R Z3312 u124 124) u126 126)⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),(R (R Z4738 u8 8) u76 76),(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨Z1416,Z5342,Z1416,Z1416⟩,⟨(R (R Z2487 u80 80) u104 104),Z6266,(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩,⟨Z3595,(R (R Z7468 u16 16) u80 80),Z3595,Z3595⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R (R Z4895 u8 8) u60 60) u124 124),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1580 93),(R Z5535 u106 106),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R Z2653 u60 60),Z6508,(R Z2653 u60 60),(R Z2653 u60 60)⟩,⟨Z3847,(R Z7745 u104 104),Z3847,Z3847⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4206,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u93 Z1082 93),(R (R (R Z5055 u60 60) u76 76) u124 124),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u103 Z2023 103),(R Z5748 u126 126),(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨Z2946,(R Z6857 u104 104),Z2946,Z2946⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),Z4538,(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,⟨Z1330,(R (R Z5219 u60 60) u124 124),Z1330,Z1330⟩,⟨(R u109 Z2314 109),Z6048,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3339,(R (R (R Z7402 u16 16) u80 80) u99 99),Z3339,Z3339⟩⟩,⟨⟨(R Z559 u76 76),(R Z4770 u8 8),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u29 Z1468 29),(R (R Z5379 u60 60) u124 124),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u113 Z2517 113),(R (R Z6322 u16 16) u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3647,(R (R (R Z7487 u16 16) u64 64) u80 80),Z3647,Z3647⟩⟩,⟨⟨Z926,(R Z4925 u76 76),Z926,Z926⟩,⟨(R (R Z1653 u80 80) u88 88),Z5594,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u113 Z2708 113),(R (R Z6570 u99 99) u104 104),(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3881,(R Z7800 u104 104),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z4252,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R Z1144 u88 88),Z5105,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2150,(R (R (R Z5847 u60 60) u106 106) u124 124),Z2150,Z2150⟩,⟨Z3037,(R Z7086 u99 99),Z3037,Z3037⟩⟩,⟨⟨(R u103 Z346 103),(R (R (R Z4664 u60 60) u106 106) u124 124),(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1358,Z5257,Z1358,Z1358⟩,⟨(R u109 (R u102 Z2357 102) 109),Z6096,(R u109 (R u102 Z2357 102) 109),(R u109 (R u102 Z2357 102) 109)⟩,⟨Z3434,(R (R Z7420 u16 16) u80 80),Z3434,Z3434⟩⟩,⟨⟨(R Z588 u16 16),(R Z4802 u8 8),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u93 Z1495 93),Z5421,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2551 113),Z6360,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3722,Z7546,Z3722,Z3722⟩⟩,⟨⟨Z979,(R Z4962 u76 76),Z979,Z979⟩,⟨Z1736,(R (R Z5636 u106 106) u126 126),Z1736,Z1736⟩,⟨Z2773,(R Z6620 u104 104),Z2773,Z2773⟩,(R (R (R Z4038 u8 8) u60 60) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4046 u8 8),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z988,(R (R Z4972 u76 76) u106 106),Z988,Z988⟩,⟨(R Z1786 u39 39),Z5642,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨Z2796,Z6648,Z2796,Z2796⟩⟩,⟨⟨Z173,(R (R Z4302 u60 60) u124 124),Z173,Z173⟩,⟨(R u24 Z1154 24),Z5117,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z2159,(R (R Z5852 u106 106) u126 126),Z2159,Z2159⟩,⟨(R Z3046 u124 124),(R (R Z7173 u16 16) u80 80),(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R Z4671 u106 106),(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨Z1368,(R Z5266 u126 126),Z1368,Z1368⟩,⟨(R u45 Z2385 45),Z6130,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3456,(R (R Z7437 u16 16) u80 80),Z3456,Z3456⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z4815 u8 8),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1500,(R (R Z5440 u60 60) u124 124),Z1500,Z1500⟩,⟨(R u113 Z2556 113),Z6378,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3737,(R Z7587 u64 64),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z4112 u60 60) u76 76) u124 124),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1004,(R (R Z5000 u76 76) u126 126),Z1004,Z1004⟩,⟨Z1829,Z5693,Z1829,Z1829⟩,⟨(R u103 Z2832 103),(R (R Z6779 u16 16) u80 80),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R u65 Z221 65),Z4378,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u24 Z1202 24),(R Z5155 u126 126),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R Z2239 u99 99),Z5960,(R Z2239 u99 99),(R Z2239 u99 99)⟩,⟨(R Z3235 u64 64),(R Z7291 u64 64),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z475,(R (R (R Z4724 u60 60) u124 124) u126 126),Z475,Z475⟩,⟨Z1403,(R Z5308 u126 126),Z1403,Z1403⟩,⟨Z2440,Z6220,Z2440,Z2440⟩,⟨Z3506,(R (R (R Z7456 u16 16) u80 80) u99 99),Z3506,Z3506⟩⟩,⟨⟨(R Z747 u16 16),(R (R (R Z4856 u8 8) u60 60) u124 124),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1534 93),(R (R Z5500 u60 60) u124 124),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2603 113),Z6426,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3799,(R (R Z7711 u64 64) u104 104),Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4176,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1036 u88 88),(R Z5042 u76 76),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R (R Z1867 u99 99) u104 104),(R (R (R Z5735 u60 60) u106 106) u124 124),(R (R Z1867 u99 99) u104 104),(R (R Z1867 u99 99) u104 104)⟩,⟨Z2877,(R Z6810 u104 104),Z2877,Z2877⟩⟩,⟨⟨(R u102 Z286 102),(R Z4462 u126 126),(R u102 Z286 102),(R u102 Z286 102)⟩,⟨(R u93 Z1287 93),Z5193,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R (R Z2289 u106 106) u124 124),Z6004,(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,⟨Z3317,(R (R Z7376 u64 64) u104 104),Z3317,Z3317⟩⟩,⟨⟨Z522,(R (R Z4747 u8 8) u76 76),Z522,Z522⟩,⟨Z1425,Z5351,Z1425,Z1425⟩,⟨(R u113 Z2506 113),(R (R Z6296 u16 16) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3618,(R (R (R Z7473 u16 16) u64 64) u80 80),Z3618,Z3618⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4904 u76 76),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1591 93),(R Z5566 u106 106),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2666,Z6524,Z2666,Z2666⟩,⟨Z3857,(R Z7753 u64 64),Z3857,Z3857⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4232,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u24 Z1107 24),Z5062,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R u103 (R (R Z2029 u99 99) u101 101) 103),(R (R Z5776 u60 60) u124 124),(R u103 (R (R Z2029 u99 99) u101 101) 103),(R u103 (R (R Z2029 u99 99) u101 101) 103)⟩,⟨(R Z2970 u60 60),(R (R Z6932 u16 16) u80 80),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z331,Z4552,Z331,Z331⟩,⟨Z1345,Z5234,Z1345,Z1345⟩,⟨(R u109 Z2321 109),Z6062,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3359,(R (R Z7408 u16 16) u80 80),Z3359,Z3359⟩⟩,⟨⟨Z567,(R Z4783 u8 8),Z567,Z567⟩,⟨(R u93 Z1484 93),Z5404,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u49 Z2524 49),(R (R Z6336 u16 16) u80 80),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3670,Z7496,Z3670,Z3670⟩⟩,⟨⟨Z933,(R Z4936 u76 76),Z933,Z933⟩,⟨(R (R Z1658 u80 80) u88 88),Z5603,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨Z2736,(R Z6580 u99 99),Z2736,Z2736⟩,⟨(R (R Z3963 u60 60) u124 124),(R Z7805 u104 104),(R (R Z3963 u60 60) u124 124),(R (R Z3963 u60 60) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4054 u76 76),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z992,(R (R (R Z4976 u60 60) u76 76) u124 124),Z992,Z992⟩,⟨(R Z1791 u39 39),(R Z5648 u126 126),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u103 Z2816 103),Z6668,(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨Z180,Z4318,Z180,Z180⟩,⟨Z1186,Z5123,Z1186,Z1186⟩,⟨Z2197,(R (R Z5857 u60 60) u124 124),Z2197,Z2197⟩,⟨(R Z3050 u124 124),(R (R (R Z7193 u16 16) u80 80) u99 99),(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4684 u60 60) u124 124),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1380,(R Z5294 u106 106),Z1380,Z1380⟩,⟨(R u45 Z2398 45),Z6146,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3463,(R (R (R Z7443 u16 16) u64 64) u80 80),Z3463,Z3463⟩⟩,⟨⟨Z671,(R Z4822 u8 8),Z671,Z671⟩,⟨(R u29 Z1504 29),Z5449,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u49 Z2576 49),Z6388,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3759,(R Z7610 u104 104),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4118 u76 76),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u24 Z1008 24),(R Z5007 u76 76),(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨Z1833,Z5697,Z1833,Z1833⟩,⟨Z2843,(R (R (R Z6784 u16 16) u80 80) u99 99),Z2843,Z2843⟩⟩,⟨⟨Z247,(R (R Z4410 u60 60) u124 124),Z247,Z247⟩,⟨(R u24 Z1208 24),(R (R (R Z5175 u60 60) u106 106) u124 124),(R u24 Z1208 24),(R u24 Z1208 24)⟩,⟨Z2243,(R (R Z5972 u16 16) u80 80),Z2243,Z2243⟩,⟨Z3261,(R (R (R Z7299 u16 16) u80 80) u104 104),Z3261,Z3261⟩⟩,⟨⟨Z491,(R Z4730 u126 126),Z491,Z491⟩,⟨Z1408,Z5314,Z1408,Z1408⟩,⟨(R (R Z2460 u16 16) u64 64),Z6238,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3564,(R (R (R Z7461 u16 16) u80 80) u104 104),Z3564,Z3564⟩⟩,⟨⟨(R Z771 u80 80),(R Z4864 u8 8),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u29 Z1556 29),(R (R (R Z5506 u60 60) u124 124) u126 126),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2616 113),Z6440,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3816,(R Z7726 u64 64),Z3816,Z3816⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4182 u126 126),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1040 u88 88),(R Z5047 u76 76),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R u102 Z1968 102),Z5739,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R (R Z2891 u88 88) u104 104),(R Z6839 u99 99),(R (R Z2891 u88 88) u104 104),(R (R Z2891 u88 88) u104 104)⟩⟩,⟨⟨Z290,Z4476,Z290,Z290⟩,⟨Z1316,(R (R Z5205 u60 60) u124 124),Z1316,Z1316⟩,⟨(R (R Z2293 u76 76) u124 124),Z6016,(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,⟨Z3321,(R Z7382 u64 64),Z3321,Z3321⟩⟩,⟨⟨Z536,(R Z4755 u8 8),Z536,Z536⟩,⟨Z1441,(R Z5361 u126 126),Z1441,Z1441⟩,⟨(R u113 Z2510 113),(R (R Z6310 u16 16) u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3633,(R (R (R Z7478 u16 16) u64 64) u80 80),Z3633,Z3633⟩⟩,⟨⟨Z904,(R Z4915 u76 76),Z904,Z904⟩,⟨(R u93 Z1595 93),(R (R Z5574 u60 60) u124 124),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R Z2675 u124 124),(R Z6538 u104 104),(R Z2675 u124 124),(R Z2675 u124 124)⟩,⟨Z3873,(R Z7776 u99 99),Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4242 u60 60) u124 124),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1127,(R Z5071 u126 126),Z1127,Z1127⟩,⟨(R (R (R Z2053 u8 8) u38 38) u39 39),(R (R Z5787 u60 60) u124 124),(R (R (R Z2053 u8 8) u38 38) u39 39),(R (R (R Z2053 u8 8) u38 38) u39 39)⟩,⟨(R (R (R Z2998 u106 106) u124 124) u126 126),(R Z7009 u104 104),(R (R (R Z2998 u106 106) u124 124) u126 126),(R (R (R Z2998 u106 106) u124 124) u126 126)⟩⟩,⟨⟨(R u103 Z335 103),(R (R Z4579 u60 60) u124 124),(R u103 Z335 103),(R u103 Z335 103)⟩,⟨Z1349,(R (R Z5244 u60 60) u124 124),Z1349,Z1349⟩,⟨Z2329,Z6074,Z2329,Z2329⟩,⟨Z3380,(R (R Z7413 u16 16) u80 80),Z3380,Z3380⟩⟩,⟨⟨Z574,(R Z4788 u8 8),Z574,Z574⟩,⟨(R u93 Z1488 93),(R Z5410 u126 126),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u49 Z2528 49),(R (R Z6343 u16 16) u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3696,Z7516,Z3696,Z3696⟩⟩,⟨⟨Z959,(R Z4948 u76 76),Z959,Z959⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5607,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2752,(R Z6592 u99 99),Z2752,Z2752⟩,⟨(R Z3992 u8 8),(R Z7831 u64 64),(R Z3992 u8 8),(R Z3992 u8 8)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4069 u76 76),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u24 Z996 24),(R Z4985 u76 76),(R u24 Z996 24),(R u24 Z996 24)⟩,⟨Z1821,(R Z5652 u126 126),Z1821,Z1821⟩,⟨(R u103 Z2821 103),Z6696,(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨(R Z189 u76 76),Z4330,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1192,(R (R Z5135 u60 60) u124 124),Z1192,Z1192⟩,⟨Z2209,(R (R Z5863 u60 60) u124 124),Z2209,Z2209⟩,⟨(R u109 (R u93 Z3147 93) 109),(R (R Z7198 u16 16) u80 80),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4699 u60 60) u124 124),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1389,Z5298,Z1389,Z1389⟩,⟨(R u109 Z2412 109),Z6180,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3489,(R (R Z7447 u16 16) u80 80),Z3489,Z3489⟩⟩,⟨⟨(R Z718 u80 80),(R (R Z4831 u8 8) u106 106),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u29 Z1508 29),Z5467,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u49 Z2586 49),Z6410,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3764,Z7690,Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4130,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1019,(R Z5011 u76 76),Z1019,Z1019⟩,⟨Z1837,(R (R Z5702 u60 60) u124 124),Z1837,Z1837⟩,⟨(R u24 Z2850 24),(R (R Z6788 u16 16) u80 80),(R u24 Z2850 24),(R u24 Z2850 24)⟩⟩,⟨⟨(R (R Z273 u8 8) u38 38),Z4422,(R (R Z273 u8 8) u38 38),(R (R Z273 u8 8) u38 38)⟩,⟨(R u24 Z1216 24),(R Z5181 u126 126),(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨Z2249,Z5980,Z2249,Z2249⟩,⟨Z3300,(R (R (R Z7306 u16 16) u64 64) u80 80),Z3300,Z3300⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),(R (R Z4735 u8 8) u76 76),(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨Z1412,Z5329,Z1412,Z1412⟩,⟨(R (R Z2483 u80 80) u104 104),Z6256,(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩,⟨Z3575,(R (R (R Z7465 u16 16) u80 80) u104 104),Z3575,Z3575⟩⟩,⟨⟨Z776,(R (R (R Z4887 u8 8) u106 106) u126 126),Z776,Z776⟩,⟨(R u29 Z1567 29),Z5527,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R Z2650 u60 60),(R Z6498 u99 99),(R Z2650 u60 60),(R Z2650 u60 60)⟩,⟨Z3824,(R Z7734 u99 99),Z3824,Z3824⟩⟩⟩,⟨⟨⟨Z88,Z4190,Z88,Z88⟩,⟨(R u93 Z1070 93),(R (R Z5052 u76 76) u126 126),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R (R u102 (R Z1972 u101 101) 102) u104 104),(R (R Z5744 u60 60) u124 124),(R (R u102 (R Z1972 u101 101) 102) u104 104),(R (R u102 (R Z1972 u101 101) 102) u104 104)⟩,⟨(R u113 Z2927 113),(R Z6849 u99 99),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z294,(R (R Z4504 u60 60) u124 124),Z294,Z294⟩,⟨Z1323,(R Z5215 u106 106),Z1323,Z1323⟩,⟨(R u45 Z2302 45),Z6036,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3331,(R (R Z7398 u16 16) u80 80),Z3331,Z3331⟩⟩,⟨⟨Z555,(R Z4767 u8 8),Z555,Z555⟩,⟨(R (R Z1463 u76 76) u124 124),Z5372,(R (R Z1463 u76 76) u124 124),(R (R Z1463 u76 76) u124 124)⟩,⟨(R u113 Z2514 113),(R (R (R Z6316 u16 16) u80 80) u99 99),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3642,(R (R Z7484 u16 16) u80 80),Z3642,Z3642⟩⟩,⟨⟨Z920,(R (R Z4919 u76 76) u126 126),Z920,Z920⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R Z5581 u60 60) u124 124),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R Z2680 u124 124),Z6546,(R Z2680 u124 124),(R Z2680 u124 124)⟩,⟨Z3878,(R Z7797 u104 104),Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4247 u126 126),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1140,(R Z5086 u126 126),Z1140,Z1140⟩,⟨(R u109 Z2122 109),(R Z5842 u106 106),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z3017,(R (R Z7080 u16 16) u80 80),Z3017,Z3017⟩⟩,⟨⟨Z343,(R Z4658 u106 106),Z343,Z343⟩,⟨Z1355,(R Z5251 u106 106),Z1355,Z1355⟩,⟨(R u45 Z2335 45),Z6088,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3408,(R (R Z7417 u16 16) u80 80),Z3408,Z3408⟩⟩,⟨⟨Z581,(R Z4795 u8 8),Z581,Z581⟩,⟨(R u93 Z1492 93),(R (R (R Z5415 u60 60) u124 124) u126 126),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u49 Z2532 49),Z6350,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3716,Z7524,Z3716,Z3716⟩⟩,⟨⟨Z968,(R Z4953 u76 76),Z968,Z968⟩,⟨(R Z1733 u38 38),(R Z5633 u106 106),(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨Z2764,(R Z6608 u104 104),Z2764,Z2764⟩,⟨(R Z4028 u8 8),Z7843,(R Z4028 u8 8),(R Z4028 u8 8)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4094 u76 76) u106 106),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u24 Z1000 24),(R (R Z4989 u76 76) u126 126),(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨Z1825,Z5666,Z1825,Z1825⟩,⟨Z2828,(R (R Z6749 u16 16) u80 80),Z2828,Z2828⟩⟩,⟨⟨(R Z193 u76 76),(R (R Z4358 u60 60) u124 124),(R Z193 u76 76),(R Z193 u76 76)⟩,⟨(R Z1197 u88 88),(R (R Z5145 u60 60) u124 124),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2222,(R Z5868 u126 126),Z2222,Z2222⟩,⟨(R Z3181 u64 64),Z7254,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z465,(R (R Z4712 u60 60) u124 124),Z465,Z465⟩,⟨Z1395,(R (R Z5304 u60 60) u124 124),Z1395,Z1395⟩,⟨(R u109 (R u103 Z2422 103) 109),(R Z6198 u99 99),(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨Z3498,(R (R (R Z7452 u16 16) u64 64) u80 80),Z3498,Z3498⟩⟩,⟨⟨Z722,(R (R (R Z4846 u8 8) u60 60) u124 124),Z722,Z722⟩,⟨(R u93 Z1528 93),(R (R (R Z5491 u60 60) u106 106) u124 124),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2590 49),(R Z6418 u104 104),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3773,(R Z7706 u104 104),Z3773,Z3773⟩⟩⟩,⟨⟨⟨Z61,Z4138,Z61,Z61⟩,⟨Z1029,(R (R Z5038 u76 76) u106 106),Z1029,Z1029⟩,⟨Z1860,(R (R Z5714 u60 60) u124 124),Z1860,Z1860⟩,⟨(R u24 Z2859 24),(R (R (R Z6792 u16 16) u64 64) u80 80),(R u24 Z2859 24),(R u24 Z2859 24)⟩⟩,⟨⟨(R u102 Z282 102),Z4454,(R u102 Z282 102),(R u102 Z282 102)⟩,⟨(R u29 Z1255 29),(R Z5188 u126 126),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2257,(R Z5994 u99 99),Z2257,Z2257⟩,⟨(R (R Z3313 u124 124) u126 126),(R Z7323 u99 99),(R (R Z3313 u124 124) u126 126),(R (R Z3313 u124 124) u126 126)⟩⟩,⟨⟨Z512,(R (R Z4739 u8 8) u76 76),Z512,Z512⟩,⟨Z1418,(R Z5345 u106 106),Z1418,Z1418⟩,⟨(R u49 Z2490 49),Z6276,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3613,(R (R Z7469 u16 16) u80 80),Z3613,Z3613⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R (R Z4898 u8 8) u60 60) u124 124),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1581 93),Z5537,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R Z2654 u60 60),Z6510,(R Z2654 u60 60),(R Z2654 u60 60)⟩,⟨Z3852,(R (R Z7747 u64 64) u104 104),Z3852,Z3852⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4210,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u93 Z1083 93),(R (R Z5056 u76 76) u126 126),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R (R u103 (R (R Z2024 u99 99) u101 101) 103) u104 104),(R (R (R Z5750 u60 60) u124 124) u126 126),(R (R u103 (R (R Z2024 u99 99) u101 101) 103) u104 104),(R (R u103 (R (R Z2024 u99 99) u101 101) 103) u104 104)⟩,⟨Z2952,Z6863,Z2952,Z2952⟩⟩,⟨⟨(R (R Z325 u8 8) u39 39),(R (R Z4542 u60 60) u124 124),(R (R Z325 u8 8) u39 39),(R (R Z325 u8 8) u39 39)⟩,⟨Z1335,Z5223,Z1335,Z1335⟩,⟨(R u109 Z2316 109),Z6050,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3351,(R (R (R Z7403 u16 16) u80 80) u104 104),Z3351,Z3351⟩⟩,⟨⟨(R Z560 u76 76),(R Z4771 u8 8),(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u29 Z1469 29),(R Z5397 u106 106),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u113 Z2518 113),(R (R Z6324 u16 16) u80 80),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3649,Z7490,Z3649,Z3649⟩⟩,⟨⟨Z927,(R Z4927 u76 76),Z927,Z927⟩,⟨(R Z1654 u88 88),(R (R Z5595 u60 60) u124 124),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2714 113),(R (R Z6572 u99 99) u104 104),(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3882,(R Z7801 u104 104),Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z4254,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R Z1145 u88 88),(R Z5108 u106 106),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2151,(R (R Z5848 u106 106) u126 126),Z2151,Z2151⟩,⟨Z3038,Z7089,Z3038,Z3038⟩⟩,⟨⟨Z347,(R (R Z4666 u106 106) u126 126),Z347,Z347⟩,⟨Z1359,(R Z5261 u106 106),Z1359,Z1359⟩,⟨(R u109 Z2359 109),(R Z6098 u64 64),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3437,(R (R Z7421 u16 16) u80 80),Z3437,Z3437⟩⟩,⟨⟨(R Z591 u16 16),(R Z4803 u8 8),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u93 Z1496 93),Z5426,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2552 113),Z6362,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3724,(R Z7551 u64 64),Z3724,Z3724⟩⟩,⟨⟨Z983,(R (R (R Z4963 u60 60) u76 76) u124 124),Z983,Z983⟩,⟨(R u102 Z1750 102),(R Z5637 u106 106),(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R u102 Z2776 102),(R Z6624 u104 104),(R u102 Z2776 102),(R u102 Z2776 102)⟩,(R (R (R Z4039 u8 8) u60 60) u124 124)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27409 ok27409)
