import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1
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
private def s30491 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3440961) (lf 9076897081329353392216) (lf 57349)) (node (lf 972861642219094152) (lf 112163273179212) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 101717040857240) (lf 6715398556030482104350) (lf 101717040857240) (lf 101717040857240)) (node (lf 1585320401457348696) (lf 972867689868099620) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 1122313) (lf 3219847) (lf 1122313) (lf 1122313)) (node (lf 88859811120685952352403462) (lf 95667175669776) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 141300197744825) (lf 1008911876090232872) (lf 141300197744825) (lf 141300197744825)) (node (lf 16040911015) (lf 7969885227341442498568) (lf 16040911015) (lf 16040911015))) (node (node (lf 1171471) (lf 10940022812) (lf 1171471) (lf 1171471)) (node (lf 11142328850567594819598) (lf 8264916047727113371672) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 14564270277) (lf 105564793733166) (lf 14564270277) (lf 14564270277)) (node (lf 16309182643) (lf 11812519974) (lf 16309182643) (lf 16309182643))) (node (node (lf 99516071190661) (lf 963864889196724268) (lf 99516071190661) (lf 99516071190661)) (node (lf 9002857885867424759972) (lf 6715389547731715719196) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 103367511432038939215151174) (lf 7896125307828606435400) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3482023) (lf 1044931881579905060) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1335435) (lf 3342663) (lf 1335435) (lf 1335435)) (node (lf 846763051944411276) (lf 5829855753602429288464) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1564851) (lf 819742001116659742) (lf 1564851) (lf 1564851)) (node (lf 1876163) (lf 1044942876092203076) (lf 1876163) (lf 1876163))) (node (node (lf 84122371432581) (lf 918823943845543952) (lf 84122371432581) (lf 84122371432581)) (node (lf 57728185999369) (lf 109960827043856) (lf 57728185999369) (lf 57728185999369)) (node (lf 1614019) (lf 7527055302971760164908) (lf 1614019) (lf 1614019)) (node (lf 128108541542600) (lf 134149814779916) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 11745222795) (lf 819741997224189982) (lf 11745222795) (lf 11745222795)) (node (lf 8781505959783715618958) (lf 7896017195049270280216) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1925323) (lf 7379517383576880857140) (lf 1925323) (lf 1925323)) (node (lf 16577880247) (lf 16376004724) (lf 16577880247) (lf 16577880247))) (node (node (lf 84023517438318590189256710) (lf 963877534318641198) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 93696104730989123407757334) (lf 6715425576528734748700) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1108004270019068054) (lf 738675560167014408) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 3227925) (lf 140749300875302) (lf 3227925) (lf 3227925)))) (node (node (node (lf 9463472261) (lf 3318163) (lf 9463472261) (lf 9463472261)) (node (lf 319523) (lf 6715317483540607893520) (lf 319523) (lf 319523)) (node (lf 499741) (lf 783720896249823272) (lf 499741) (lf 499741)) (node (lf 7852630117) (lf 107761266884616) (lf 7852630117) (lf 7852630117))) (node (node (lf 15944059559947) (lf 783715955561054232) (lf 15944059559947) (lf 15944059559947)) (node (lf 11068316684945203691532) (lf 7895909108658213191704) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 12027736542807803314182) (lf 8264961094718503436332) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 62129722466349) (lf 17181032462) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 9731956873) (lf 86868935335966) (lf 9731956873) (lf 9731956873)) (node (lf 7717969971) (lf 8265060162915189489688) (lf 7717969971) (lf 7717969971)) (node (lf 8707854107422429315212) (lf 918833287546896436) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1693418338862825528) (lf 135253084520516) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 118209782210711) (lf 12215148598) (lf 118209782210711) (lf 118209782210711)) (node (lf 9076653869361651925158) (lf 864776897878818844) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 123709622395033) (lf 10403086356) (lf 123709622395033) (lf 123709622395033)) (node (lf 3440927) (lf 1062958375522631750) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1543626759) (lf 3162479) (lf 1543626759) (lf 1543626759)) (node (lf 125905692565637) (lf 918813493921382416) (lf 125905692565637) (lf 125905692565637)) (node (lf 12953575583) (lf 95665028186152) (lf 12953575583) (lf 12953575583)) (node (lf 9003074085041038983332) (lf 8560036922513145774088) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 112710479093899) (lf 711654507528044572) (lf 112710479093899) (lf 112710479093899)) (node (lf 130303739076749) (lf 810731499300388888) (lf 130303739076749) (lf 130303739076749)) (node (lf 57730333745221) (lf 8265105209906579554348) (lf 57730333745221) (lf 57730333745221)) (node (lf 1958119) (lf 127553416003606) (lf 1958119) (lf 1958119))) (node (node (lf 1220629) (lf 123156241842216) (lf 1220629) (lf 1220629)) (node (lf 93091568025198314593337364) (lf 7895918118056491204636) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 15101173961) (lf 123157516910646) (lf 15101173961) (lf 15101173961)) (node (lf 17181819070) (lf 135255500439656) (lf 17181819070) (lf 17181819070))) (node (node (lf 48929945329673) (lf 13422362691) (lf 48929945329673) (lf 48929945329673)) (node (lf 35737953542185) (lf 810734797835272222) (lf 35737953542185) (lf 35737953542185)) (node (lf 120960373571738) (lf 13288128539) (lf 120960373571738) (lf 120960373571738)) (node (lf 3359023) (lf 1153049060304551992) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 548883) (lf 3547567) (lf 1153055660595642472) (lf 548883)) (node (lf 237595) (lf 15033720928) (lf 237595) (lf 237595)) (node (lf 499763) (lf 8264925058224903012382) (lf 499763) (lf 499763)) (node (lf 193520556818520) (lf 891803996086911014) (lf 193520556818520) (lf 193520556818520))) (node (node (lf 13745036271621) (lf 3441021) (lf 13745036271621) (lf 13745036271621)) (node (lf 1035923583015338118) (lf 6715425569931664982032) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 141300197728433) (lf 109958679560232) (lf 141300197728433) (lf 141300197728433)) (node (lf 1908841) (lf 8707908112678497615880) (lf 1908841) (lf 1908841))) (node (node (lf 9961448974183116652550) (lf 963877533110681628) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 97318524477583) (lf 7084333434206809341976) (lf 97318524477583) (lf 97318524477583)) (node (lf 119310502109321) (lf 109962840309806) (lf 119310502109321) (lf 119310502109321)) (node (lf 958565) (lf 127554489745446) (lf 958565) (lf 958565))) (node (node (lf 810731505810817156) (lf 107213927350316) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 9002857885867424645268) (lf 7895981168451274506268) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 119311441748167) (lf 963880278936961096) (lf 119311441748167) (lf 119311441748167)) (node (lf 3211529) (lf 8707691955289546227748) (lf 3211529) (lf 3211529)))) (node (node (node (lf 7158066364012550996100) (lf 3375437) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8117414155484147122316) (lf 6641512492847125954576) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1466523) (lf 8265006123018195828766) (lf 1466523) (lf 1466523)) (node (lf 1892547) (lf 1071975468972752984) (lf 1892547) (lf 1892547))) (node (node (lf 7379382255801213173892) (lf 9664225296) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 3154485291) (lf 123154966773776) (lf 3154485291) (lf 3154485291)) (node (lf 97926681079912863791333380) (lf 783720900679024684) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16040960235) (lf 1153040261258608652) (lf 16040960235) (lf 16040960235))) (node (node (lf 11745353871) (lf 878307491057238046) (lf 11745353871) (lf 11745353871)) (node (lf 106114751783057) (lf 7527091320773662916632) (lf 106114751783057) (lf 106114751783057)) (node (lf 59928551661581) (lf 7379562419573154644020) (lf 59928551661581) (lf 59928551661581)) (node (lf 1112522164304265398) (lf 108863999754296) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 118207768879251) (lf 864790088797028387) (lf 118207768879251) (lf 118207768879251)) (node (lf 105015777091751) (lf 7896017197248293535772) (lf 105015777091751) (lf 105015777091751)) (node (lf 53332287348809) (lf 1044920334828765192) (lf 53332287348809) (lf 53332287348809)) (node (lf 3162391) (lf 1153040263003439142) (lf 3162391) (lf 3162391)))) (node (node (node (lf 10000375941) (lf 3473761) (lf 10000375941) (lf 10000375941)) (node (lf 1368227) (lf 702640714223419408) (lf 1368227) (lf 1368227)) (node (lf 12685058221) (lf 11543085096) (lf 12685058221) (lf 12685058221)) (node (lf 7852564517) (lf 129751499767816) (lf 7852564517) (lf 7852564517))) (node (node (lf 24740152582149) (lf 819744752580083736) (lf 24740152582149) (lf 24740152582149)) (node (lf 97318390292645) (lf 6346391613663047041048) (lf 97318390292645) (lf 97318390292645)) (node (lf 13490512007) (lf 7896071249239915102252) (lf 13490512007) (lf 13490512007)) (node (lf 130307900154029) (lf 118757188632596) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 11879456909) (lf 95668450738216) (lf 11879456909) (lf 11879456909)) (node (lf 12282388627) (lf 10201464856) (lf 12282388627) (lf 12282388627)) (node (lf 1958087) (lf 8265105214304626065460) (lf 1958087) (lf 1958087)) (node (lf 208914994790492) (lf 129755660517446) (lf 208914994790492) (lf 208914994790492))) (node (node (lf 7896026205551489900690) (lf 100066497790006) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 9076653868811560468630) (lf 112160655638556) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1008925627905540248) (lf 828747553519894548) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 3195173) (lf 140751985311832) (lf 3195173) (lf 3195173)))) (node (node (node (lf 4764917767) (lf 3375473) (lf 4764917767) (lf 4764917767)) (node (lf 1026919682161262724) (lf 6420241635954756255760) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1564855) (lf 12080021544) (lf 1564855) (lf 1564855)) (node (lf 7047274535) (lf 972874285662797832) (lf 7047274535) (lf 7047274535))) (node (node (lf 95118293082253) (lf 774708756574732316) (lf 95118293082253) (lf 95118293082253)) (node (lf 8707709976289488486540) (lf 10200875032) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 12101532535098123534404) (lf 7084360467899201519662) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 62129856946281) (lf 17181098006) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 29139004497941) (lf 783720904101576748) (lf 29139004497941) (lf 29139004497941)) (node (lf 99517816152213) (lf 783712100156768284) (lf 99517816152213) (lf 99517816152213)) (node (lf 123158994157712) (lf 1008906379606097974) (lf 123158994157712) (lf 123158994157712)) (node (lf 3162371) (lf 17181802604) (lf 3162371) (lf 3162371))) (node (node (lf 10330573028832560988168) (lf 109962102440008) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 3825639465) (lf 963857187447570462) (lf 3825639465) (lf 3825639465)) (node (lf 6510321693) (lf 15570526312) (lf 6510321693) (lf 6510321693)) (node (lf 3424565) (lf 1153055657374416952) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 1204357) (lf 3260741) (lf 1204357) (lf 1204357)) (node (lf 1269907) (lf 917571) (lf 1269907) (lf 1269907)) (node (lf 516139) (lf 98966650126366) (lf 516139) (lf 516139)) (node (lf 17248821469) (lf 108863463579718) (lf 17248821469) (lf 17248821469))) (node (node (lf 79790579942186610048679940) (lf 3383707) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 22542605918217) (lf 810727105280507920) (lf 22542605918217) (lf 22542605918217)) (node (lf 1153027620231151800) (lf 14362001448) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7584161865) (lf 91268860657676) (lf 7584161865) (lf 7584161865))) (node (node (lf 87420906365063) (lf 107212853608476) (lf 87420906365063) (lf 87420906365063)) (node (lf 131403519221903) (lf 7895990173451506008088) (lf 131403519221903) (lf 131403519221903)) (node (lf 15638012041) (lf 918829989012013102) (lf 15638012041) (lf 15638012041)) (node (lf 16443654324) (lf 17181229094) (lf 16443654324) (lf 16443654324))) (node (node (lf 30238650343447) (lf 864786796906020910) (lf 30238650343447) (lf 30238650343447)) (node (lf 65424767508519) (lf 6715398554930970476572) (lf 65424767508519) (lf 65424767508519)) (node (lf 119311441649815) (lf 13691125836) (lf 119311441649815) (lf 119311441649815)) (node (lf 3244301) (lf 8707908128071660404772) (lf 3244301) (lf 3244301)))) (node (node (node (lf 2483101701) (lf 3359063) (lf 2483101701) (lf 2483101701)) (node (lf 10551960982613777399830) (lf 83572547584016) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 4362575917) (lf 7896125284738862252062) (lf 4362575917) (lf 4362575917)) (node (lf 1925283) (lf 1108016360619688046) (lf 1925283) (lf 1925283))) (node (node (lf 900803498022609028) (lf 89619862257680) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 15772000427) (lf 702645107438092312) (lf 15772000427) (lf 15772000427)) (node (lf 1026932878649893058) (lf 98967589650476) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 1071986469458493610) (lf 11812323342) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 1224988445433233416) (lf 918823944785068062) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 97318457409680) (lf 105563317338136) (lf 97318457409680) (lf 97318457409680)) (node (lf 13758980293) (lf 8265006135112823734324) (lf 13758980293) (lf 13758980293)) (node (lf 7986815065) (lf 130854232637496) (lf 7986815065) (lf 7986815065))) (node (node (lf 100615582834823) (lf 12080930868) (lf 100615582834823) (lf 100615582834823)) (node (lf 135802102669463) (lf 7527091322972686172188) (lf 135802102669463) (lf 135802102669463)) (node (lf 5973401625) (lf 96767426265100) (lf 5973401625) (lf 5973401625)) (node (lf 3424537) (lf 972878686393663544) (lf 3424537) (lf 3424537)))) (node (node (node (lf 13221666949) (lf 3162467) (lf 13221666949) (lf 13221666949)) (node (lf 29140078370853) (lf 6641539514444890226704) (lf 29140078370853) (lf 29140078370853)) (node (lf 4362592311) (lf 810743593928343592) (lf 4362592311) (lf 4362592311)) (node (lf 15638241477) (lf 6125057697579801018376) (lf 15638241477) (lf 15638241477))) (node (node (lf 24740957888517) (lf 918823944382414872) (lf 24740957888517) (lf 24740957888517)) (node (lf 130303739125925) (lf 7084261376612771282968) (lf 130303739125925) (lf 130303739125925)) (node (lf 8486466154191170060422) (lf 7896107278036934131756) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 130307833036972) (lf 135249863294996) (lf 130307833036972) (lf 130307833036972))) (node (node (lf 1543675923) (lf 105564055535656) (lf 1543675923) (lf 1543675923)) (node (lf 31339638579237) (lf 711654505716105244) (lf 31339638579237) (lf 31339638579237)) (node (lf 16040648847) (lf 105565330604086) (lf 16040648847) (lf 16040648847)) (node (lf 1711431637323710524) (lf 127557845188696) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 1253401) (lf 918839888039215168) (lf 1253401) (lf 1253401)) (node (lf 31339772813337) (lf 117658213859356) (lf 31339772813337) (lf 31339772813337)) (node (lf 778267) (lf 1044920335768289302) (lf 778267) (lf 778267)) (node (lf 3211559) (lf 9002902921859335503928) (lf 3211559) (lf 3211559)))) (node (node (node (lf 11208302727) (lf 3252619) (lf 11208302727) (lf 11208302727)) (node (lf 30239321546759) (lf 7527046280379342618640) (lf 30239321546759) (lf 30239321546759)) (node (lf 1581121) (lf 864791188308672552) (lf 1581121) (lf 1581121)) (node (lf 7986798631) (lf 140749300629512) (lf 7986798631) (lf 7986798631))) (node (node (lf 112710479093893) (lf 819740898585133084) (lf 112710479093893) (lf 112710479093893)) (node (lf 25841409253391) (lf 6420241640352802766872) (lf 25841409253391) (lf 25841409253391)) (node (lf 128106595147973) (lf 8264952088618760306734) (lf 128106595147973) (lf 128106595147973)) (node (lf 202317723713640) (lf 107763145932836) (lf 202317723713640) (lf 202317723713640))) (node (node (lf 10182836931263069331474) (lf 864785690951942188) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 134702859493557) (lf 900805692213231644) (lf 134702859493557) (lf 134702859493557)) (node (lf 14430134419) (lf 7896125303430559924288) (lf 14430134419) (lf 14430134419)) (node (lf 3227907) (lf 17181868148) (lf 3227907) (lf 3227907))) (node (node (lf 101715094462601) (lf 13690830915) (lf 101715094462601) (lf 101715094462601)) (node (lf 4362543129) (lf 6641602572536254922782) (lf 4362543129) (lf 4362543129)) (node (lf 15101305037) (lf 16375832692) (lf 15101305037) (lf 15101305037)) (node (lf 3473719) (lf 1153040265016705092) (lf 3473719) (lf 3473719))))) (node (node (node (node (lf 1204359) (lf 3211591) (lf 1204359) (lf 1204359)) (node (lf 10478164980977407000588) (lf 117655261069379) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1564861) (lf 7527091324072197799966) (lf 1564861) (lf 1564861)) (node (lf 106994141370981130044981282) (lf 1044936279022436408) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 79791760605869320014209030) (lf 878288798419763216) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 57727112241161) (lf 8264961079325340647440) (lf 57727112241161) (lf 57727112241161)) (node (lf 565315) (lf 117655261069352) (lf 565315) (lf 565315)) (node (lf 108807456308923179341512744) (lf 108861046964236) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 10671497359) (lf 878296495940796446) (lf 10671497359) (lf 10671497359)) (node (lf 7010555477762724118670) (lf 7084360455804573614104) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 12175328511995280900106) (lf 8265105211006091182126) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 7986896951) (lf 14496956504) (lf 7986896951) (lf 7986896951))) (node (node (lf 47830836371475) (lf 11678277678) (lf 47830836371475) (lf 47830836371475)) (node (lf 93694038668630720082395158) (lf 95667980976156) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 135804116164759) (lf 14362214486) (lf 135804116164759) (lf 135804116164759)) (node (lf 3457297) (lf 972874287676063782) (lf 3457297) (lf 3457297)))) (node (node (node (lf 4630618117) (lf 3277145) (lf 4630618117) (lf 4630618117)) (node (lf 87421510402190) (lf 702640709391581200) (lf 87421510402190) (lf 87421510402190)) (node (lf 4094074909) (lf 10604118046) (lf 4094074909) (lf 4094074909)) (node (lf 1876069) (lf 90169080578056) (lf 1876069) (lf 1876069))) (node (node (lf 11476770955) (lf 734173610880778264) (lf 11476770955) (lf 11476770955)) (node (lf 1417261) (lf 6715317487938654404632) (lf 1417261) (lf 1417261)) (node (lf 1026932878448541828) (lf 7084369473998944649260) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7584194661) (lf 118756785979406) (lf 7584194661) (lf 7584194661))) (node (node (lf 79724190736521) (lf 13087522846) (lf 79724190736521) (lf 79724190736521)) (node (lf 1466419) (lf 109961363914776) (lf 1466419) (lf 1466419)) (node (lf 15906611405) (lf 900818889037381684) (lf 15906611405) (lf 15906611405)) (node (lf 7852597305) (lf 108864805060676) (lf 7852597305) (lf 7852597305))) (node (node (lf 118208171532435) (lf 98966986162228) (lf 118208171532435) (lf 118208171532435)) (node (lf 105015642742935) (lf 7527136358968959959068) (lf 105015642742935) (lf 105015642742935)) (node (lf 5973286937) (lf 738675560569667598) (lf 5973286937) (lf 5973286937)) (node (lf 3490077) (lf 972885283463430212) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1006706695) (lf 3211625) (lf 1006706695) (lf 1006706695)) (node (lf 88255274414891845003001860) (lf 711647913478176784) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 4228309023) (lf 918829986595848232) (lf 4228309023) (lf 4228309023)) (node (lf 15906676901) (lf 8707601867903835865096) (lf 15906676901) (lf 15906676901))) (node (node (lf 86321394720907) (lf 13087473688) (lf 86321394720907) (lf 86321394720907)) (node (lf 130304007577765) (lf 8264852997332330070040) (lf 130304007577765) (lf 130304007577765)) (node (lf 40136939708425) (lf 8265060173910305767468) (lf 40136939708425) (lf 40136939708425)) (node (lf 62129856897071) (lf 101165136543766) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 12013723795) (lf 112161125400616) (lf 12013723795) (lf 12013723795)) (node (lf 64325255864357) (lf 6715326497336932417564) (lf 64325255864357) (lf 64325255864357)) (node (lf 1679505) (lf 109963377180726) (lf 1679505) (lf 1679505)) (node (lf 16577847487) (lf 135254426697816) (lf 16577847487) (lf 16577847487))) (node (node (lf 31337759301641) (lf 13087801408) (lf 31337759301641) (lf 31337759301641)) (node (lf 4362543159) (lf 963856089681149980) (lf 4362543159) (lf 4362543159)) (node (lf 1810587) (lf 1441947) (lf 1810587) (lf 1810587)) (node (lf 3457321) (lf 1153040264211398712) (lf 3457321) (lf 3457321)))) (node (node (node (lf 13355835527) (lf 3449251) (lf 13355835527) (lf 13355835527)) (node (lf 88858040197222780681601030) (lf 6641611572038928285712) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 175926223028284) (lf 1008906378532012072) (lf 175926223028284) (lf 175926223028284)) (node (lf 15638257863) (lf 7305793433487435923464) (lf 15638257863) (lf 15638257863))) (node (node (lf 7526974222789667537028) (lf 878307490923020316) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 11142112669538808283150) (lf 7379472332187444281368) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 13490512009) (lf 7896026214343152943150) (lf 13490512009) (lf 13490512009)) (node (lf 16577896691) (lf 129753378816036) (lf 16577896691) (lf 16577896691))) (node (node (lf 99516071190675) (lf 11544059948) (lf 99516071190675) (lf 99516071190675)) (node (lf 103915996881045) (lf 1008892084880736284) (lf 103915996881045) (lf 103915996881045)) (node (lf 48934106488855) (lf 12885819456) (lf 48934106488855) (lf 48934106488855)) (node (lf 3326211) (lf 8560036937906308562980) (lf 3326211) (lf 3326211))) (node (node (lf 119307280490633) (lf 963882483530252364) (lf 119307280490633) (lf 119307280490633)) (node (lf 106115288719513) (lf 94568603549726) (lf 106115288719513) (lf 106115288719513)) (node (lf 6510338135) (lf 2097307) (lf 6510338135) (lf 6510338135)) (node (lf 3522875) (lf 1153040265150922822) (lf 3522875) (lf 3522875)))))) (node (node (node (node (node (lf 155653) (lf 3473729) (lf 1153055659521900632) (lf 155653)) (node (lf 972878684850667668) (lf 14362632278) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 105565532897432) (lf 7527055295275178770462) (lf 105565532897432) (lf 105565532897432)) (node (lf 1585320401457348696) (lf 1044925283906158628) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 13745036271623) (lf 3375485) (lf 13745036271623) (lf 13745036271623)) (node (lf 100617059360903) (lf 7895990169053459496976) (lf 100617059360903) (lf 100617059360903)) (node (lf 141300197744817) (lf 918844280247222312) (lf 141300197744817) (lf 141300197744817)) (node (lf 16577781959) (lf 8560181037701221892104) (lf 16577781959) (lf 16577781959))) (node (node (lf 25840603766799) (lf 10469531676) (lf 25840603766799) (lf 25840603766799)) (node (lf 97318524510375) (lf 774702706307989528) (lf 97318524510375) (lf 97318524510375)) (node (lf 15638012101) (lf 7896071250339426730030) (lf 15638012101) (lf 15638012101)) (node (lf 1108019665060905138) (lf 101166210285606) (lf 1108019665060905138) (lf 1108019665060905138))) (node (node (lf 99516339626117) (lf 963864884029186092) (lf 99516339626117) (lf 99516339626117)) (node (lf 9002857885867424759956) (lf 7084324429206577840156) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 103366625961301253300994070) (lf 117661166649416) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 3514795) (lf 1062946280089419812) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1597579) (lf 3424585) (lf 1597579) (lf 1597579)) (node (lf 990878240020267148) (lf 684626310882066448) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1564843) (lf 7527136360068471586846) (lf 1564843) (lf 1564843)) (node (lf 1876131) (lf 972886381565771846) (lf 1876131) (lf 1876131))) (node (node (lf 110511187370117) (lf 918841536031588368) (lf 110511187370117) (lf 110511187370117)) (node (lf 10920940896786378440712) (lf 112159850332176) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 1630403) (lf 95669054717996) (lf 1630403) (lf 1630403)) (node (lf 15638249672) (lf 135249326424076) (lf 15638249672) (lf 15638249672))) (node (node (lf 96217938911367) (lf 819744752982736926) (lf 96217938911367) (lf 96217938911367)) (node (lf 8781505959233624260750) (lf 8264952076524132401176) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1663115) (lf 100067638165556) (lf 1663115) (lf 1663115)) (node (lf 16577781975) (lf 16510222454) (lf 16577781975) (lf 16577781975))) (node (node (lf 84023517546404981246148614) (lf 1008901984982138926) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 101717107957927) (lf 7084360458003596869660) (lf 101717107957927) (lf 101717107957927)) (node (lf 1108004270018969750) (lf 747682759421771784) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 3277077) (lf 8560118003799113007142) (lf 3277077) (lf 3277077)))) (node (node (node (lf 10000343173) (lf 3375457) (lf 10000343173) (lf 10000343173)) (node (lf 352291) (lf 7084252365015470014480) (lf 352291) (lf 352291)) (node (lf 12953559221) (lf 810742494416699432) (lf 12953559221) (lf 12953559221)) (node (lf 7315693637) (lf 108860778528776) (lf 7315693637) (lf 7315693637))) (node (node (lf 24740957888523) (lf 878297595049787416) (lf 24740957888523) (lf 24740957888523)) (node (lf 11068532865973856059428) (lf 8264843990133075312664) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 98531217821732469624815622) (lf 819749697698054188) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7315693613) (lf 11812372500) (lf 7315693613) (lf 7315693613))) (node (node (lf 11879456911) (lf 107212987826206) (lf 11879456911) (lf 11879456911)) (node (lf 12282405043) (lf 918817894384107544) (lf 12282405043) (lf 12282405043)) (node (lf 1663175) (lf 117659824472116) (lf 1663175) (lf 1663175)) (node (lf 1693418338862694456) (lf 17181474884) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 118209782145159) (lf 12214362166) (lf 118209782145159) (lf 118209782145159)) (node (lf 9076653869361651925142) (lf 109961632350236) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 123159866687688) (lf 738675560972320788) (lf 123159866687688) (lf 123159866687688)) (node (lf 3473695) (lf 1098987172541661254) (lf 3473695) (lf 3473695)))) (node (node (node (lf 2617368583) (lf 3211631) (lf 2617368583) (lf 2617368583)) (node (lf 810742502000967812) (lf 9664004112) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1581247) (lf 819754091852234792) (lf 1581247) (lf 1581247)) (node (lf 1892455) (lf 8707610875103090622472) (lf 1892455) (lf 1892455))) (node (node (lf 112711552835723) (lf 878288799225069596) (lf 112711552835723) (lf 112711552835723)) (node (lf 6936768500368374268044) (lf 864774695634141208) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 48933166948361) (lf 963864885774172204) (lf 48933166948361) (lf 48933166948361)) (node (lf 16040911023) (lf 129752439291926) (lf 16040911023) (lf 16040911023))) (node (node (lf 15944596496403) (lf 123158389325864) (lf 15944596496403) (lf 15944596496403)) (node (lf 101716973740197) (lf 8264852999531353325596) (lf 101716973740197) (lf 101716973740197)) (node (lf 13758963857) (lf 12214730806) (lf 13758963857) (lf 13758963857)) (node (lf 16510730430) (lf 17181769832) (lf 16510730430) (lf 16510730430))) (node (node (lf 48932092846101) (lf 13423370312) (lf 48932092846101) (lf 48932092846101)) (node (lf 35737953542169) (lf 900806791724859422) (lf 35737953542169) (lf 35737953542169)) (node (lf 1810525) (lf 13288824902) (lf 1810525) (lf 1810525)) (node (lf 3408175) (lf 9003074058645175894072) (lf 3408175) (lf 3408175))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178821) (lf 1153056760107286632) (lf 77978150488493595035746308)) (node (lf 253979) (lf 15033172035) (lf 253979) (lf 253979)) (node (lf 499755) (lf 783713204097630238) (lf 499755) (lf 499755)) (node (lf 193520556802136) (lf 972868789379727398) (lf 193520556802136) (lf 193520556802136))) (node (node (lf 22541666230281) (lf 3473789) (lf 22541666230281) (lf 22541666230281)) (node (lf 1035927981061849222) (lf 7084360451406527102992) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 141300197695665) (lf 963882476215304232) (lf 141300197695665) (lf 141300197695665)) (node (lf 7584161895) (lf 1153049057083326472) (lf 7584161895) (lf 7584161895))) (node (node (lf 87420906365067) (lf 1008895937198424092) (lf 87420906365067) (lf 87420906365067)) (node (lf 131403519221927) (lf 7379481339386699038744) (lf 131403519221927) (lf 131403519221927)) (node (lf 128106595131529) (lf 112161863598126) (lf 128106595131529) (lf 128106595131529)) (node (lf 958517) (lf 129753513033766) (lf 958517) (lf 958517))) (node (node (lf 810733704834072708) (lf 810743601377476654) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1499191) (lf 8264916049926136627228) (lf 1499191) (lf 1499191)) (node (lf 135804250415315) (lf 1008916275210747976) (lf 135804250415315) (lf 135804250415315)) (node (lf 3293449) (lf 9002839860469435924516) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1089541) (lf 3391821) (lf 1089541) (lf 1089541)) (node (lf 1302559) (lf 6715299469142098378768) (lf 1302559) (lf 1302559)) (node (lf 855787295240175770) (lf 864777997390446622) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 1892515) (lf 1071984265065775208) (lf 1892515) (lf 1892515))) (node (node (lf 900799099506311300) (lf 13087408144) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 7181033515) (lf 9664593936) (lf 7181033515) (lf 7181033515)) (node (lf 11953940559313576148996) (lf 6715425585324827770924) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 15906726091) (lf 1153049057351761932) (lf 15906726091) (lf 15906726091))) (node (node (lf 6420178585566483398790) (lf 900806791725080606) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 106114751766673) (lf 100065759117336) (lf 106114751766673) (lf 106114751766673)) (node (lf 12249124504285601153092) (lf 7527136372163099492404) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 7986913385) (lf 118759604551736) (lf 7986913385) (lf 7986913385))) (node (node (lf 87421443301511) (lf 864790095440904244) (lf 87421443301511) (lf 87421443301511)) (node (lf 105015777091735) (lf 8264952078723155656732) (lf 105015777091735) (lf 105015777091735)) (node (lf 6510288983) (lf 1098963530357309448) (lf 6510288983) (lf 6510288983)) (node (lf 3211543) (lf 8707908129171172032550) (lf 3211543) (lf 3211543)))) (node (node (node (lf 11074117765) (lf 3490145) (lf 11074117765) (lf 11074117765)) (node (lf 1400995) (lf 711647908646338576) (lf 1400995) (lf 1400995)) (node (lf 12685058205) (lf 963864884028997672) (lf 12685058205) (lf 12685058205)) (node (lf 6778560549) (lf 134149546344456) (lf 6778560549) (lf 6778560549))) (node (node (lf 24740957921293) (lf 864780748853870616) (lf 24740957921293) (lf 24740957921293)) (node (lf 97318390292621) (lf 6420178589958019465240) (lf 97318390292621) (lf 97318390292621)) (node (lf 118210990497927) (lf 864785693971841068) (lf 118210990497927) (lf 118210990497927)) (node (lf 130307497500845) (lf 127553281785876) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 11879456905) (lf 107214061027368) (lf 11879456905) (lf 11879456905)) (node (lf 16308953267) (lf 8265105198911463276568) (lf 16308953267) (lf 16308953267)) (node (lf 1630351) (lf 963869283820683316) (lf 1630351) (lf 1630351)) (node (lf 208914994790460) (lf 134153707094086) (lf 208914994790460) (lf 208914994790460))) (node (node (lf 7896026202252887867526) (lf 900825483422728227) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1515577) (lf 7896125283639350624284) (lf 1515577) (lf 1515577)) (node (lf 123159866572952) (lf 1044920335634071572) (lf 123159866572952) (lf 123159866572952)) (node (lf 3309861) (lf 1099005864239333480) (lf 3309861) (lf 3309861)))) (node (node (node (lf 4765048839) (lf 3408241) (lf 4765048839) (lf 4765048839)) (node (lf 8412526040113556504708) (lf 6641602564839673528336) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12819226783) (lf 963869282075574312) (lf 12819226783) (lf 12819226783)) (node (lf 7449927751) (lf 1044931879700856840) (lf 7449927751) (lf 7449927751))) (node (node (lf 112710479126669) (lf 878296495806578716) (lf 112710479126669) (lf 112710479126669)) (node (lf 8707709974640019669132) (lf 963853888912687128) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 12101460469257547055112) (lf 7527082325669036064814) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 1657386792662171752) (lf 91270471270436) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 29139004465157) (lf 810742501865848876) (lf 29139004465157) (lf 29139004465157)) (node (lf 134702322573477) (lf 810733698323644444) (lf 134702322573477) (lf 134702322573477)) (node (lf 7718232147) (lf 109964048269376) (lf 7718232147) (lf 7718232147)) (node (lf 3187075) (lf 135255903092846) (lf 3187075) (lf 3187075))) (node (node (lf 10330573028832560971784) (lf 109958679560259) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 3825639449) (lf 1008893184392364062) (lf 3825639449) (lf 3825639449)) (node (lf 761933) (lf 15838961772) (lf 761933) (lf 761933)) (node (lf 3359031) (lf 7969885260326791331908) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1335429) (lf 3293509) (lf 1335429) (lf 1335429)) (node (lf 1269899) (lf 1597552) (lf 1269899) (lf 1269899)) (node (lf 516123) (lf 7896017198347805163550) (lf 516123) (lf 516123)) (node (lf 17248821465) (lf 118759068229720) (lf 17248821465) (lf 17248821465))) (node (node (lf 79791760533807327459983364) (lf 734170311808974864) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 57727112241189) (lf 7084369458605781860368) (lf 57727112241189) (lf 57727112241189)) (node (lf 1153027620231151792) (lf 15033172008) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 7584161833) (lf 11812306956) (lf 7584161833) (lf 7584161833))) (node (node (lf 96216999387271) (lf 89620801191966) (lf 96216999387271) (lf 96216999387271)) (node (lf 96218744414351) (lf 8264925054926368129048) (lf 96218744414351) (lf 96218744414351)) (node (lf 128107668906121) (lf 117659421818926) (lf 128107668906121) (lf 128107668906121)) (node (lf 134706416615604) (lf 12349472824) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 47830836387863) (lf 900827139535339566) (lf 47830836387863) (lf 47830836387863)) (node (lf 30239992635415) (lf 7084333436405832597532) (lf 30239992635415) (lf 30239992635415)) (node (lf 135804250415255) (lf 963882477960216652) (lf 135804250415255) (lf 135804250415255)) (node (lf 3162383) (lf 1153049058962374692) (lf 3162383) (lf 3162383)))) (node (node (node (lf 4630585349) (lf 3408215) (lf 4630585349) (lf 4630585349)) (node (lf 10551960982613777399822) (lf 8264825971336519286800) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 4362575901) (lf 918821192918990878) (lf 4362575901) (lf 4362575901)) (node (lf 1990851) (lf 76974940848136) (lf 1990851) (lf 1990851))) (node (node (lf 1138699) (lf 107212048302096) (lf 1138699) (lf 1138699)) (node (lf 11745452171) (lf 6346382606463792283672) (lf 11745452171) (lf 11745452171)) (node (lf 918844288368394372) (lf 7896017206044386557996) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1941613) (lf 101164599672846) (lf 1941613) (lf 1941613))) (node (node (lf 149534722342924) (lf 918841536971112478) (lf 149534722342924) (lf 149534722342924)) (node (lf 864788446912544912) (lf 7896071238244798824472) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 14832738501) (lf 864790092018352180) (lf 14832738501) (lf 14832738501)) (node (lf 7986815033) (lf 134152767569976) (lf 7986815033) (lf 7986815033))) (node (node (lf 118207768879239) (lf 12080144436) (lf 118207768879239) (lf 118207768879239)) (node (lf 100617327796375) (lf 100066027552796) (lf 100617327796375) (lf 100617327796375)) (node (lf 6510288969) (lf 828747552983023628) (lf 6510288969) (lf 6510288969)) (node (lf 3375389) (lf 1044936280431722552) (lf 3375389) (lf 3375389)))) (node (node (node (lf 13221798021) (lf 3195235) (lf 13221798021) (lf 13221798021)) (node (lf 29140078338053) (lf 6715326490739862650896) (lf 29140078338053) (lf 29140078338053)) (node (lf 4362592303) (lf 819750793317302312) (lf 4362592303) (lf 4362592303)) (node (lf 15638241445) (lf 792723703497785352) (lf 15638241445) (lf 15638241445))) (node (node (lf 42334217805837) (lf 918841536568459288) (lf 42334217805837) (lf 42334217805837)) (node (lf 130303739125901) (lf 7526983234382605828120) (lf 130303739125901) (lf 130303739125901)) (node (lf 1646665) (lf 900814490990870572) (lf 1646665) (lf 1646665)) (node (lf 130307430383788) (lf 17181081620) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 10134659219) (lf 109962102112296) (lf 10134659219) (lf 10134659219)) (node (lf 29140480991253) (lf 6346391615862070296604) (lf 29140480991253) (lf 29140480991253)) (node (lf 130855441318030) (lf 7896071254737473241142) (lf 130855441318030) (lf 130855441318030)) (node (lf 17249001711) (lf 129756868477016) (lf 17249001711) (lf 17249001711))) (node (node (lf 13745439023113) (lf 918839882200670272) (lf 13745439023113) (lf 13745439023113)) (node (lf 3825655861) (lf 123155772080156) (lf 3825655861) (lf 3825655861)) (node (lf 12765570287955020955674) (lf 11007123492) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 3309863) (lf 8560262128882793775160) (lf 3309863) (lf 3309863)))) (node (node (node (lf 13355786375) (lf 3375481) (lf 13355786375) (lf 13355786375)) (node (lf 56628540153895) (lf 94567664025616) (lf 56628540153895) (lf 56628540153895)) (node (lf 1441187619047702584) (lf 918834384642424872) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 6912794663) (lf 8560117987306438590472) (lf 6912794663) (lf 6912794663))) (node (node (lf 112711552835717) (lf 878301993364799516) (lf 112711552835717) (lf 112711552835717)) (node (lf 61026049810471) (lf 6641602569237720039448) (lf 61026049810471) (lf 61026049810471)) (node (lf 110514274869385) (lf 810743597954924590) (lf 110514274869385) (lf 110514274869385)) (node (lf 202317723697256) (lf 108862657576996) (lf 202317723697256) (lf 202317723697256))) (node (node (lf 10182836929063844724740) (lf 900827139401121836) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 101716973625493) (lf 918820090991149084) (lf 101716973625493) (lf 101716973625493)) (node (lf 1089988771729391762) (lf 918839884616663104) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 3260675) (lf 17181884534) (lf 3260675) (lf 3260675))) (node (node (lf 119307280507017) (lf 13691805772) (lf 119307280507017) (lf 119307280507017)) (node (lf 3825541145) (lf 7084324430306089467934) (lf 3825541145) (lf 3825541145)) (node (lf 15101304989) (lf 16509747227) (lf 15101304989) (lf 15101304989)) (node (lf 3359035) (lf 1153049061109858372) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1335431) (lf 3227975) (lf 1335431) (lf 1335431)) (node (lf 10478164998020038606868) (lf 117660831318102) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1548467) (lf 100066161770526) (lf 1548467) (lf 1548467)) (node (lf 1892581) (lf 1071957876786708536) (lf 1892581) (lf 1892581))) (node (node (lf 79791760605869320014209028) (lf 89619861667856) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 31338833158153) (lf 819734304535265296) (lf 31338833158153) (lf 31338833158153)) (node (lf 581699) (lf 123152819290152) (lf 581699) (lf 581699)) (node (lf 128108541542600) (lf 118756651761676) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 11745239183) (lf 878297595452440606) (lf 11745239183) (lf 11745239183)) (node (lf 8781505959783715651750) (lf 7379508360984463310872) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1679563) (lf 963865985285799982) (lf 1679563) (lf 1679563)) (node (lf 7986798647) (lf 15570698344) (lf 7986798647) (lf 7986798647))) (node (node (lf 30238650327047) (lf 13087653934) (lf 30238650327047) (lf 30238650327047)) (node (lf 93696104730989123407855654) (lf 7895990175650529263644) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 135804116066455) (lf 15033303136) (lf 135804116066455) (lf 135804116066455)) (node (lf 3522833) (lf 1044931881714122790) (lf 3522833) (lf 3522833)))) (node (node (node (lf 2483200005) (lf 3359067) (lf 2483200005) (lf 2483200005)) (node (lf 104464276209814) (lf 6346382602065745772560) (lf 104464276209814) (lf 104464276209814)) (node (lf 499765) (lf 8265105202209998159902) (lf 499765) (lf 499765)) (node (lf 7852597349) (lf 91268592222216) (lf 7852597349) (lf 7852597349))) (node (node (lf 11476787339) (lf 878288798956634136) (lf 11476787339) (lf 11476787339)) (node (lf 24741897609229) (lf 7379400274593406222360) (lf 24741897609229) (lf 24741897609229)) (node (lf 1630279) (lf 7527091331768779194412) (lf 1630279) (lf 1630279)) (node (lf 62129722662989) (lf 127552879132686) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 97316511015053) (lf 963857187447791646) (lf 97316511015053) (lf 97316511015053)) (node (lf 3691421747) (lf 7896107267041817853976) (lf 3691421747) (lf 3691421747)) (node (lf 14832738445) (lf 112162266251316) (lf 14832738445) (lf 14832738445)) (node (lf 7852466233) (lf 118760409858116) (lf 7852466233) (lf 7852466233))) (node (node (lf 118209782145171) (lf 864791194952532022) (lf 118209782145171) (lf 118209782145171)) (node (lf 135802505322663) (lf 105563585773596) (lf 135802505322663) (lf 135802505322663)) (node (lf 12691792317210438467608) (lf 96767426281486) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 3522845) (lf 1044942877501489220) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1543577607) (lf 3309929) (lf 1543577607) (lf 1543577607)) (node (lf 88255274414894044026257412) (lf 783705503087001616) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 4228243487) (lf 11677319208) (lf 4228243487) (lf 4228243487)) (node (lf 16443547845) (lf 1153011673687425032) (lf 16443547845) (lf 16443547845))) (node (node (lf 95117487743115) (lf 89620399128600) (lf 95117487743115) (lf 95117487743115)) (node (lf 103915728511117) (lf 711652311524687896) (lf 103915728511117) (lf 103915728511117)) (node (lf 57730333745223) (lf 117659287601196) (lf 57730333745223) (lf 57730333745223)) (node (lf 1648379043718709350) (lf 107762206408726) (lf 1648379043718709350) (lf 1648379043718709350))) (node (node (lf 14161207443) (lf 112163272884264) (lf 14161207443) (lf 14161207443)) (node (lf 64325255864341) (lf 7084261378811794538524) (lf 64325255864341) (lf 64325255864341)) (node (lf 1843401) (lf 7896125297933001785398) (lf 1843401) (lf 1843401)) (node (lf 17181884654) (lf 17181638744) (lf 17181884654) (lf 17181884654))) (node (node (lf 48929945346057) (lf 963875879145463872) (lf 48929945346057) (lf 48929945346057)) (node (lf 31339772715033) (lf 1008892085954936860) (lf 31339772715033) (lf 31339772715033)) (node (lf 1728715) (lf 12349300792) (lf 1728715) (lf 1728715)) (node (lf 3375405) (lf 8707908139066776682552) (lf 3375405) (lf 3375405)))) (node (node (node (lf 11208417415) (lf 3506553) (lf 11208417415) (lf 11208417415)) (node (lf 88859811120685952419553314) (lf 6715398548333900709904) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 175926223028280) (lf 100063074762792) (lf 175926223028280) (lf 175926223028280)) (node (lf 15638257831) (lf 7969876220142187741192) (lf 15638257831) (lf 15638257831))) (node (node (lf 7527046280383705464964) (lf 900805692213452828) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11142328850567594852390) (lf 7527046284777389129752) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 128107668906183) (lf 8264961095818015064110) (lf 128107668906183) (lf 128107668906183)) (node (lf 16443662515) (lf 134151425392676) (lf 16443662515) (lf 16443662515))) (node (node (lf 99516339626131) (lf 11543273516) (lf 99516339626131) (lf 99516339626131)) (node (lf 134702859460773) (lf 85769423487004) (lf 134702859460773) (lf 134702859460773)) (node (lf 65426915254295) (lf 8265105220901695832128) (lf 65426915254295) (lf 65426915254295)) (node (lf 3350935) (lf 8707610890496253411364) (lf 3350935) (lf 3350935))) (node (node (lf 119309428007061) (lf 1008918477656555596) (lf 119309428007061) (lf 119309428007061)) (node (lf 106115288703129) (lf 7895981169550786134046) (lf 106115288703129) (lf 106115288703129)) (node (lf 6510338079) (lf 747687708499165220) (lf 6510338079) (lf 6510338079)) (node (lf 3350935) (lf 9003056061838852423768) (lf 3350935) (lf 3350935)))))) (node (node (node (node (node (lf 548869) (lf 3506497) (lf 1153056759033544792) (lf 548869)) (node (lf 972878684850667656) (lf 14362001475) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 105565532881048) (lf 95668115193886) (lf 105565532881048) (lf 105565532881048)) (node (lf 1585320401457348696) (lf 1071946881670430756) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 22541129293831) (lf 3391869) (lf 22541129293831) (lf 22541129293831)) (node (lf 819750800901554310) (lf 8264925050528321617936) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 106115557171377) (lf 13422362664) (lf 106115557171377) (lf 106115557171377)) (node (lf 16577781927) (lf 8560262102494514708488) (lf 16577781927) (lf 16577781927))) (node (node (lf 25840603750411) (lf 13087506460) (lf 25840603750411) (lf 25840603750411)) (node (lf 97318524510351) (lf 6641611576436974796824) (lf 97318524510351) (lf 97318524510351)) (node (lf 13490495625) (lf 8265006131814288850990) (lf 13490495625) (lf 13490495625)) (node (lf 2007157) (lf 108862791794726) (lf 2007157) (lf 2007157))) (node (node (lf 702645114753925252) (lf 1008900885470511148) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 9002839869819446395028) (lf 7527046286976412385308) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 103367511432038939215151126) (lf 123158724870216) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3547567) (lf 1098975077108449316) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1335443) (lf 3457353) (lf 1335443) (lf 1335443)) (node (lf 990895282651873428) (lf 6346364587667236257808) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1564827) (lf 105563719991326) (lf 1564827) (lf 1564827)) (node (lf 1925351) (lf 1044943975603830854) (lf 1925351) (lf 1925351))) (node (node (lf 110511187435657) (lf 9663963152) (lf 110511187435657) (lf 110511187435657)) (node (lf 10920940896786378424328) (lf 918813496337596432) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 1663171) (lf 7895990184446622285868) (lf 1663171) (lf 1663171)) (node (lf 15638233288) (lf 17181016076) (lf 15638233288) (lf 15638233288))) (node (node (lf 10671480967) (lf 878301993499017246) (lf 10671480967) (lf 10671480967)) (node (lf 106114751783085) (lf 810731503327019032) (lf 106114751783085) (lf 106114751783085)) (node (lf 1679437) (lf 8264961099116549947444) (lf 1679437) (lf 1679437)) (node (lf 16577781943) (lf 2097328) (lf 16577781943) (lf 16577781943))) (node (node (lf 87421443301523) (lf 1008913530592428078) (lf 87421443301523) (lf 87421443301523)) (node (lf 101717107957911) (lf 7527082315773431414812) (lf 101717107957911) (lf 101717107957911)) (node (lf 1108003719927611542) (lf 828747552714588168) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3293461) (lf 8707691956389057855526) (lf 3293461) (lf 3293461)))) (node (node (node (lf 11074084997) (lf 3408225) (lf 11074084997) (lf 11074084997)) (node (lf 417827) (lf 7526974222785304559632) (lf 417827) (lf 417827)) (node (lf 12953559213) (lf 819749693805658152) (lf 12953559213) (lf 12953559213)) (node (lf 7315693605) (lf 118756383326216) (lf 7315693605) (lf 7315693605))) (node (node (lf 42333143932939) (lf 810731499300347928) (lf 42333143932939) (lf 42333143932939)) (node (lf 11068532865973856059404) (lf 702645112269930520) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 12027736550504384708614) (lf 7527136367765052981292) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7315497005) (lf 101165002326036) (lf 7315497005) (lf 7315497005))) (node (node (lf 97316510998665) (lf 94568939094056) (lf 97316510998665) (lf 97316510998665)) (node (lf 12148170899) (lf 117657945423896) (lf 12148170899) (lf 12148170899)) (node (lf 1958091) (lf 123157382692916) (lf 1958091) (lf 1958091)) (node (lf 1693418338057388088) (lf 118760544075846) (lf 1693418338057388088) (lf 1693418338057388088))) (node (node (lf 6715326495144419672198) (lf 1008906383028650038) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 9076626847213796245654) (lf 7896107269240841109532) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 123159866687640) (lf 747682760227078164) (lf 123159866687640) (lf 123159866687640)) (node (lf 3522847) (lf 1044953872617767000) (lf 3522847) (lf 3522847)))) (node (node (node (lf 4764852231) (lf 3244399) (lf 4764852231) (lf 4764852231)) (node (lf 1026919682631049378) (lf 1008885487810969616) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 12819292335) (lf 864790088797028392) (lf 12819292335) (lf 12819292335)) (node (lf 7449944167) (lf 1153012773199069192) (lf 7449944167) (lf 7449944167))) (node (node (lf 86321394720901) (lf 89620666974236) (lf 86321394720901) (lf 86321394720901)) (node (lf 8707709976289488486564) (lf 900803493189976088) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 57729259970569) (lf 1008900882047959084) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040911023) (lf 130851950936086) (lf 16040911023) (lf 16040911023))) (node (node (lf 29139004465171) (lf 10939662376) (lf 29139004465171) (lf 29139004465171)) (node (lf 101716973740181) (lf 711654510547943452) (lf 101716973740181) (lf 101716973740181)) (node (lf 15101173905) (lf 8265105215404137693238) (lf 15101173905) (lf 15101173905)) (node (lf 17248821441) (lf 134156257230956) (lf 17248821441) (lf 17248821441))) (node (node (lf 48932092846089) (lf 963880277192015939) (lf 48932092846089) (lf 48932092846089)) (node (lf 4362543157) (lf 918821190502776862) (lf 4362543157) (lf 4362543157)) (node (lf 6510321741) (lf 14496235547) (lf 6510321741) (lf 6510321741)) (node (lf 3457327) (lf 1153051259327840312) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 1106053) (lf 3195205) (lf 1153055660864077932) (lf 1106053)) (node (lf 1286299) (lf 15033983072) (lf 1286299) (lf 1286299)) (node (lf 499739) (lf 7084360459103108497438) (lf 499739) (lf 499739)) (node (lf 15101305049) (lf 1044926383417786406) (lf 15101305049) (lf 15101305049))) (node (node (lf 40133852274697) (lf 3506557) (lf 40133852274697) (lf 40133852274697)) (node (lf 8486322024707295297670) (lf 98965710602256) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 869299194305118384) (lf 1008918473160097832) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 7047274537) (lf 81373255860236) (lf 7047274537) (lf 7047274537))) (node (node (lf 96216999387275) (lf 1008892084880957468) (lf 96216999387275) (lf 96216999387275)) (node (lf 105015240155279) (lf 7527055291976643887128) (lf 105015240155279) (lf 105015240155279)) (node (lf 15638143177) (lf 7896125293534955274286) (lf 15638143177) (lf 15638143177)) (node (lf 16443654372) (lf 130853024677926) (lf 16443654372) (lf 16443654372))) (node (node (lf 810733705035423876) (lf 819750800632234030) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 31339772796967) (lf 774704905331245084) (lf 31339772796967) (lf 31339772796967)) (node (lf 119311441748119) (lf 117661435084876) (lf 119311441748119) (lf 119311441748119)) (node (lf 3326217) (lf 1153022670682914852) (lf 3326217) (lf 3326217)))) (node (node (node (lf 872488965) (lf 3457357) (lf 872488965) (lf 872488965)) (node (lf 10551816850382935736334) (lf 7084234350616960499728) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 1548349) (lf 109961766567966) (lf 1548349) (lf 1548349)) (node (lf 1990891) (lf 1108013062084804712) (lf 1990891) (lf 1990891))) (node (node (lf 900803497552822404) (lf 963877532305375248) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 11745468587) (lf 1008885488885170192) (lf 11745468587) (lf 11745468587)) (node (lf 11953940561512599404548) (lf 7084360466799689891884) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 15906726059) (lf 82472901722126) (lf 15906726059) (lf 15906726059))) (node (node (lf 1187857) (lf 900827138461597726) (lf 1187857) (lf 1187857)) (node (lf 864788446912544912) (lf 8264961083723387158552) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 12249052438445024641036) (lf 105565196386356) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 7986913369) (lf 127555697705016) (lf 7986913369) (lf 7986913369))) (node (node (lf 100615985504407) (lf 900818886352863267) (lf 100615985504407) (lf 100615985504407)) (node (lf 101717107859607) (lf 810733702350274588) (lf 101717107859607) (lf 101717107859607)) (node (lf 53332287348761) (lf 1107970729612066824) (lf 53332287348761) (lf 53332287348761)) (node (lf 3277079) (lf 1153049059096592422) (lf 3277079) (lf 3277079)))) (node (node (node (lf 13221601413) (lf 3514795) (lf 13221601413) (lf 13221601413)) (node (lf 1466531) (lf 6346391609265000529936) (lf 1466531) (lf 1466531)) (node (lf 12684992669) (lf 1008900880973791272) (lf 12684992669) (lf 12684992669)) (node (lf 15906709733) (lf 135249057988616) (lf 15906709733) (lf 15906709733))) (node (node (lf 42333143965709) (lf 878307490654584856) (lf 42333143965709) (lf 42333143965709)) (node (lf 130304007577771) (lf 6641539518842936737816) (lf 130304007577771) (lf 130304007577771)) (node (lf 15503909063) (lf 7527172396562072010796) (lf 15503909063) (lf 15503909063)) (node (lf 130307833233612) (lf 129752305074196) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 792713258540826760) (lf 98966985670696) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 8929043885775664726162) (lf 963853890657894424) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1958031) (lf 1008905280094470196) (lf 1958031) (lf 1958031)) (node (lf 208914994659388) (lf 135253218738246) (lf 208914994659388) (lf 208914994659388))) (node (node (lf 7896026205551489900678) (lf 900827140743299136) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 35737953558581) (lf 8265060165114212745244) (lf 35737953558581) (lf 35737953558581)) (node (lf 778333) (lf 10403102742) (lf 778333) (lf 778333)) (node (lf 3326245) (lf 140753059053672) (lf 3326245) (lf 3326245)))) (node (node (node (lf 9597689991) (lf 3457393) (lf 9597689991) (lf 9597689991)) (node (lf 1368103) (lf 6715389541134645952528) (lf 1368103) (lf 1368103)) (node (lf 1564847) (lf 1008905279020367912) (lf 1564847) (lf 1564847)) (node (lf 7449927719) (lf 1062946278210371592) (lf 7449927719) (lf 7449927719))) (node (node (lf 112711552868493) (lf 783715955829489692) (lf 112711552868493) (lf 112711552868493)) (node (lf 8707709976289488437388) (lf 1008889885857480728) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 13490512069) (lf 98967723868206) (lf 13490512069) (lf 13490512069)) (node (lf 1657386792662171752) (lf 11812503588) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 83417800140907063963435012) (lf 819749701120606252) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 103916265447589) (lf 819740897712603164) (lf 103916265447589) (lf 103916265447589)) (node (lf 5839151123) (lf 900825486107148352) (lf 5839151123) (lf 5839151123)) (node (lf 3195139) (lf 17181818990) (lf 3195139) (lf 3195139))) (node (node (lf 84122774184073) (lf 109964249923656) (lf 84122774184073) (lf 84122774184073)) (node (lf 35737953443865) (lf 86868935114782) (lf 35737953443865) (lf 35737953443865)) (node (lf 6241755165) (lf 15973179502) (lf 6241755165) (lf 6241755165)) (node (lf 3408183) (lf 8560181070686570725444) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 1597573) (lf 3342661) (lf 1597573) (lf 1597573)) (node (lf 1286173) (lf 1008923975214694486) (lf 1286173) (lf 1286173)) (node (lf 417835) (lf 8264952079822667284510) (lf 417835) (lf 417835)) (node (lf 140752589652184) (lf 882806692436803640) (lf 140752589652184) (lf 140752589652184))) (node (node (lf 79791760605864921497911300) (lf 878285499884830736) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 31338833174537) (lf 7527091316375616405520) (lf 31338833174537) (lf 31338833174537)) (node (lf 1153027620231119024) (lf 917544) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 62129453998121) (lf 101164465455116) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 9731956871) (lf 107212987236382) (lf 9731956871) (lf 9731956871)) (node (lf 131403384971407) (lf 783709905562746904) (lf 131403384971407) (lf 131403384971407)) (node (lf 8560262138234951729288) (lf 123156980039726) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16443539636) (lf 13154779204) (lf 16443539636) (lf 16443539636))) (node (node (lf 47832447000599) (lf 918829992434565166) (lf 47832447000599) (lf 47832447000599)) (node (lf 65424633258023) (lf 7379481341585722294300) (lf 65424633258023) (lf 65424633258023)) (node (lf 135804116164807) (lf 1008918474234003532) (lf 135804116164807) (lf 135804116164807)) (node (lf 3244303) (lf 9003074047650059616292) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1409392645) (lf 3424599) (lf 1409392645) (lf 1409392645)) (node (lf 86441664369572064459407374) (lf 684626315713904656) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 532541) (lf 117658348077086) (lf 532541) (lf 532541)) (node (lf 1990819) (lf 81372987424776) (lf 1990819) (lf 1990819))) (node (node (lf 1006739467) (lf 734172511369134104) (lf 1006739467) (lf 1006739467)) (node (lf 15772016811) (lf 6420169582758764707864) (lf 15772016811) (lf 15772016811)) (node (lf 8412634141899923931268) (lf 8264952087519248678956) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7584194667) (lf 107761669537806) (lf 7584194667) (lf 7584194667))) (node (node (lf 149534722342920) (lf 10940039198) (lf 149534722342920) (lf 149534722342920)) (node (lf 105564995960976) (lf 8265006119719660945432) (lf 105564995960976) (lf 105564995960976)) (node (lf 15906480325) (lf 109963242962996) (lf 15906480325) (lf 15906480325)) (node (lf 7986683961) (lf 135252279214136) (lf 7986683961) (lf 7986683961))) (node (node (lf 118209782161559) (lf 963869287243235380) (lf 118209782161559) (lf 118209782161559)) (node (lf 135801968418983) (lf 7896026204447548293148) (lf 135801968418983) (lf 135801968418983)) (node (lf 53332287234073) (lf 1044920335097200652) (lf 53332287234073) (lf 53332287234073)) (node (lf 3391773) (lf 1098979475960266808) (lf 3391773) (lf 3391773)))) (node (node (node (lf 7231862348606289805445) (lf 3309923) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 88253503491431971867082756) (lf 7379409277394614468624) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 4362592287) (lf 864786790262095912) (lf 4362592287) (lf 4362592287)) (node (lf 16443613413) (lf 6789140484234552836104) (lf 16443613413) (lf 16443613413))) (node (node (lf 81000833945388945089052676) (lf 10939990040) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 103915728511141) (lf 86871619387416) (lf 103915728511141) (lf 103915728511141)) (node (lf 48933166964805) (lf 112161729380396) (lf 48933166964805) (lf 48933166964805)) (node (lf 1957999) (lf 1153051256911921172) (lf 1957999) (lf 1957999))) (node (node (lf 12013707411) (lf 109955995164712) (lf 12013707411) (lf 12013707411)) (node (lf 64324987412517) (lf 6420178592157042720796) (lf 64324987412517) (lf 64324987412517)) (node (lf 1679561) (lf 8265006136212335362102) (lf 1679561) (lf 1679561)) (node (lf 17249001663) (lf 130856380121176) (lf 17249001663) (lf 17249001663))) (node (node (lf 31337759301653) (lf 12886237248) (lf 31337759301653) (lf 31337759301653)) (node (lf 35737953558569) (lf 10469900316) (lf 35737953558569) (lf 35737953558569)) (node (lf 1810643) (lf 11141341222) (lf 1810643) (lf 1810643)) (node (lf 3326247) (lf 9002983986652628320312) (lf 3326247) (lf 3326247)))) (node (node (node (lf 10134610055) (lf 3408249) (lf 10134610055) (lf 10134610055)) (node (lf 30239724199943) (lf 8264916043329066860560) (lf 30239724199943) (lf 30239724199943)) (node (lf 1441187619047702584) (lf 12214255656) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 16040927463) (lf 8707691939896383438856) (lf 16040927463) (lf 16040927463))) (node (node (lf 112711552966797) (lf 864780749122306076) (lf 112711552966797) (lf 112711552966797)) (node (lf 61027123585063) (lf 6715389545532692463640) (lf 61027123585063) (lf 61027123585063)) (node (lf 14564270279) (lf 7527091332868290822190) (lf 14564270279) (lf 14564270279)) (node (lf 1990771) (lf 118758262374436) (lf 1990771) (lf 1990771))) (node (node (lf 10182836931263069331460) (lf 918828892922937388) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 134702591025317) (lf 10469310492) (lf 134702591025317) (lf 134702591025317)) (node (lf 1761367) (lf 117660629778496) (lf 1761367) (lf 1761367)) (node (lf 3293443) (lf 792724804888477732) (lf 3293443) (lf 3293443))) (node (node (lf 119309428007063) (lf 963882481382768716) (lf 119309428007063) (lf 119309428007063)) (node (lf 106115288719541) (lf 7379472335485979164702) (lf 106115288719541) (lf 106115288719541)) (node (lf 14832738461) (lf 16510050422) (lf 14832738461) (lf 14832738461)) (node (lf 3391803) (lf 8560262136579375169606) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1597575) (lf 3260743) (lf 1597575) (lf 1597575)) (node (lf 10478164998020038606860) (lf 123156241973344) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 1548459) (lf 7896026205547059920926) (lf 1548459) (lf 1548459)) (node (lf 1925349) (lf 891820488761327684) (lf 1925349) (lf 1925349))) (node (node (lf 84122371432583) (lf 107212047712272) (lf 84122371432583) (lf 84122371432583)) (node (lf 57728185999397) (lf 105562780467216) (lf 57728185999397) (lf 57728185999397)) (node (lf 614467) (lf 6641611587432091074604) (lf 614467) (lf 614467)) (node (lf 15638249700) (lf 127552744914956) (lf 15638249700) (lf 15638249700))) (node (node (lf 96217938911371) (lf 810734797835231262) (lf 96217938911371) (lf 96217938911371)) (node (lf 8781442908838841073806) (lf 7527082313574408159256) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 15772262603) (lf 1008901981559586862) (lf 15772262603) (lf 15772262603)) (node (lf 7986667575) (lf 15839133804) (lf 7986667575) (lf 7986667575))) (node (node (lf 47830836371463) (lf 963865983540641827) (lf 47830836371463) (lf 47830836371463)) (node (lf 93696104730989123407855638) (lf 8264925057125391384604) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1108004270019068102) (lf 1008923971792142422) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 3178773) (lf 1062946280223637542) (lf 3178773) (lf 3178773)))) (node (node (node (lf 4630683653) (lf 3391835) (lf 4630683653) (lf 4630683653)) (node (lf 104464276209806) (lf 6420169578360718196752) (lf 104464276209806) (lf 104464276209806)) (node (lf 4094009373) (lf 963857189192777758) (lf 4094009373) (lf 4094009373)) (node (lf 7047258181) (lf 11812274184) (lf 7047258181) (lf 7047258181))) (node (node (lf 7453250302387237781643) (lf 89620398538776) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 59926403964941) (lf 7526974227183351070744) (lf 59926403964941) (lf 59926403964941)) (node (lf 12027736550504451858498) (lf 100067101294636) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 7584194637) (lf 129751902421006) (lf 7584194637) (lf 7584194637))) (node (node (lf 9731956877) (lf 963877533244899358) (lf 9731956877) (lf 9731956877)) (node (lf 3557187603) (lf 112160387203096) (lf 3557187603) (lf 3557187603)) (node (lf 15906480269) (lf 7896125296833490157620) (lf 15906480269) (lf 15906480269)) (node (lf 7047159865) (lf 127556503011396) (lf 7047159865) (lf 7047159865))) (node (node (lf 100615985488007) (lf 878307492667850806) (lf 100615985488007) (lf 100615985488007)) (node (lf 135801968320663) (lf 7896071240443822080028) (lf 135801968320663) (lf 135801968320663)) (node (lf 123709622509721) (lf 828747553117241358) (lf 123709622509721) (lf 123709622509721)) (node (lf 3359007) (lf 1062957276011003972) (lf 3359007) (lf 3359007)))) (node (node (node (lf 2617319431) (lf 3342697) (lf 2617319431) (lf 2617319431)) (node (lf 99517413499013) (lf 810727101253877776) (lf 99517413499013) (lf 99517413499013)) (node (lf 12953575607) (lf 963865983540641832) (lf 12953575607) (lf 12953575607)) (node (lf 16443547813) (lf 792724803009429512) (lf 16443547813) (lf 16443547813))) (node (node (lf 112709673787531) (lf 107212585173016) (lf 112709673787531) (lf 112709673787531)) (node (lf 130304812916909) (lf 774702701744554008) (lf 130304812916909) (lf 130304812916909)) (node (lf 48933166964745) (lf 123156845821996) (lf 48933166964745) (lf 48933166964745)) (node (lf 13503521126143666995246) (lf 108861718052886) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 14161436819) (lf 1335336) (lf 14161436819) (lf 14161436819)) (node (lf 64324987297813) (lf 7526983236581629083676) (lf 64324987297813) (lf 64324987297813)) (node (lf 1646737) (lf 8265060179407863906358) (lf 1646737) (lf 1646737)) (node (lf 140753999085758) (lf 129757942218856) (lf 140753999085758) (lf 140753999085758))) (node (node (lf 48932092846103) (lf 1008913531800387648) (lf 48932092846103) (lf 48932092846103)) (node (lf 3825655849) (lf 774706000279437342) (lf 3825655849) (lf 3825655849)) (node (lf 1728667) (lf 13153894427) (lf 1728667) (lf 1728667)) (node (lf 3391789) (lf 9003056044246666379320) (lf 3391789) (lf 3391789)))) (node (node (node (lf 13355901063) (lf 3539321) (lf 13355901063) (lf 13355901063)) (node (lf 88859811084653856798556166) (lf 7084333429808762830864) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 175926223011896) (lf 900825483422728232) (lf 175926223011896) (lf 175926223011896)) (node (lf 16577847527) (lf 8560172030501967134728) (lf 16577847527) (lf 16577847527))) (node (node (lf 7527046286980976582794) (lf 900827138327379996) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 11142328842320922066958) (lf 94568200896536) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 119310502125705) (lf 819750797209681966) (lf 119310502125705) (lf 119310502125705)) (node (lf 16577880275) (lf 135250937036836) (lf 16577880275) (lf 16577880275))) (node (node (lf 86321931657349) (lf 13087637548) (lf 86321931657349) (lf 86321931657349)) (node (lf 134702322458773) (lf 6420241642551826022428) (lf 134702322458773) (lf 134702322458773)) (node (lf 65426781003847) (lf 963875880890449984) (lf 65426781003847) (lf 65426781003847)) (node (lf 3416479) (lf 1153012775078117412) (lf 3416479) (lf 3416479))) (node (node (lf 119309428007049) (lf 1008918473160097859) (lf 119309428007049) (lf 119309428007049)) (node (lf 105565532897460) (lf 8264916051025648255006) (lf 105565532897460) (lf 105565532897460)) (node (lf 6376054815) (lf 828752501791981604) (lf 6376054815) (lf 6376054815)) (node (lf 3375425) (lf 9076843038133824847960) (lf 3375425) (lf 3375425)))))) (node (node (node (node (node (lf 155659) (lf 3522881) (lf 9076897090125446414440) (lf 155659)) (node (lf 972878684850651272) (lf 14362894422) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 516157) (lf 7895990176750040891422) (lf 516157) (lf 516157)) (node (lf 193520556818524) (lf 828753601303609382) (lf 193520556818524) (lf 193520556818524))) (node (node (lf 40133315338247) (lf 3416479) (lf 40133315338247) (lf 40133315338247)) (node (lf 1035927981531652258) (lf 783705507516235792) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 141300197728441) (lf 1008916274136809512) (lf 141300197728441) (lf 141300197728441)) (node (lf 15503777959) (lf 1153040260990173192) (lf 15503777959) (lf 15503777959))) (node (node (lf 25840603750407) (lf 963856087936163868) (lf 25840603750407) (lf 25840603750407)) (node (lf 105015240155303) (lf 6715398552731947221016) (lf 105015240155303) (lf 105015240155303)) (node (lf 128107668906181) (lf 864786793483468846) (lf 128107668906181) (lf 128107668906181)) (node (lf 958579) (lf 118758396592166) (lf 958579) (lf 958579))) (node (node (lf 810733705035423890) (lf 94568939651116) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 9002857884217955877012) (lf 94568469331996) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 103367511432038939215052822) (lf 13422690376) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 3178761) (lf 8560118002699601379364) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1597587) (lf 3293515) (lf 1597587) (lf 1597587)) (node (lf 990895282651873420) (lf 6420151563962208682000) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1466539) (lf 7896071241543333707806) (lf 1466539) (lf 1466539)) (node (lf 1990887) (lf 1044953871208480856) (lf 1990887) (lf 1990887))) (node (node (lf 684626317392527492) (lf 10939924496) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 1400875) (lf 117657408552976) (lf 1400875) (lf 1400875)) (node (lf 1728707) (lf 8264925065921484406828) (lf 1728707) (lf 1728707)) (node (lf 7449976939) (lf 1153022669072302092) (lf 7449976939) (lf 7449976939))) (node (node (lf 11745222791) (lf 864780749256523806) (lf 11745222791) (lf 11745222791)) (node (lf 97318524526737) (lf 7084369463003828371480) (lf 97318524526737) (lf 97318524526737)) (node (lf 59928551710789) (lf 819754095744565300) (lf 59928551710789) (lf 59928551710789)) (node (lf 16577650871) (lf 107764488110136) (lf 16577650871) (lf 16577650871))) (node (node (lf 100615582834835) (lf 819754099167117364) (lf 100615582834835) (lf 100615582834835)) (node (lf 135802102669491) (lf 98966515908636) (lf 135802102669491) (lf 135802102669491)) (node (lf 1777753) (lf 972862740790706184) (lf 1777753) (lf 1777753)) (node (lf 3326229) (lf 1153022670817132582) (lf 3326229) (lf 3326229)))) (node (node (node (lf 13221568645) (lf 3440993) (lf 13221568645) (lf 13221568645)) (node (lf 1351843) (lf 85771570872336) (lf 1351843) (lf 1351843)) (node (lf 12953559197) (lf 918828887084204072) (lf 12953559197) (lf 12953559197)) (node (lf 7852564549) (lf 127552476479496) (lf 7852564549) (lf 7852564549))) (node (node (lf 15944059559941) (lf 810737553325326360) (lf 15944059559941) (lf 15944059559941)) (node (lf 90673421238057828838834188) (lf 711652306692849688) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 14430052551) (lf 105564659515436) (lf 14430052551) (lf 14430052551)) (node (lf 110016382146554406048989228) (lf 107762072190996) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 9731940489) (lf 107213926793256) (lf 9731940489) (lf 9731940489)) (node (lf 16308936883) (lf 123155503644696) (lf 16308936883) (lf 16308936883)) (node (lf 1663119) (lf 12080513076) (lf 1663119) (lf 1663119)) (node (lf 1693417238545760312) (lf 127556637229126) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 7895918115861830975622) (lf 1008913531129298998) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 9076653869361651826838) (lf 900805694897848348) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 119311374549144) (lf 96767426330644) (lf 119311374549144) (lf 119311374549144)) (node (lf 3178789) (lf 1098997068146311256) (lf 3178789) (lf 3178789)))) (node (node (node (lf 2617434119) (lf 3285391) (lf 2617434119) (lf 2617434119)) (node (lf 1026915284114751620) (lf 79172353720336) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 12819292319) (lf 918833285130780712) (lf 12819292319) (lf 12819292319)) (node (lf 7047274567) (lf 882802293115224072) (lf 7047274567) (lf 7047274567))) (node (node (lf 95117487743109) (lf 107212853018652) (lf 95117487743109) (lf 95117487743109)) (node (lf 8707655931444491223180) (lf 918817891967893528) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 57730333745161) (lf 6715425586424339398702) (lf 57730333745161) (lf 57730333745161)) (node (lf 1958063) (lf 135249997512726) (lf 1958063) (lf 1958063))) (node (node (lf 15944596496389) (lf 13087146024) (lf 15944596496389) (lf 15944596496389)) (node (lf 134702591025331) (lf 774704900767809564) (lf 134702591025331) (lf 134702591025331)) (node (lf 15101141137) (lf 963870383332311094) (lf 15101141137) (lf 15101141137)) (node (lf 17248813248) (lf 135255768875116) (lf 17248813248) (lf 17248813248))) (node (node (lf 10330573028832560988180) (lf 963880284506996808) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 31339638497305) (lf 10603528222) (lf 31339638497305) (lf 31339638497305)) (node (lf 794717) (lf 14496784472) (lf 794717) (lf 794717)) (node (lf 3391797) (lf 9076897063737167347768) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 1138821) (lf 3227973) (lf 1153056760912593012) (lf 1138821)) (node (lf 1302683) (lf 1335408) (lf 1302683) (lf 1302683)) (node (lf 516147) (lf 7527082316872943042590) (lf 516147) (lf 516147)) (node (lf 141302345474265) (lf 1071947981182058534) (lf 141302345474265) (lf 141302345474265))) (node (node (lf 40134926016521) (lf 3539325) (lf 40134926016521) (lf 40134926016521)) (node (lf 31338833174565) (lf 8264952072126085890064) (lf 31338833174565) (lf 31338833174565)) (node (lf 9445602264933595545776) (lf 112157702848552) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 7584161893) (lf 90169349013516) (lf 7584161893) (lf 7584161893))) (node (node (lf 9731956875) (lf 1008913529384468508) (lf 9731956875) (lf 9731956875)) (node (lf 131404458762415) (lf 95667712540696) (lf 131404458762415) (lf 131404458762415)) (node (lf 14564270217) (lf 8265060175009817395246) (lf 14564270217) (lf 14564270217)) (node (lf 134706416615604) (lf 135251071254566) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 1237015) (lf 878301994572759086) (lf 1237015) (lf 1237015)) (node (lf 31339772698647) (lf 6641611578635998052380) (lf 31339772698647) (lf 31339772698647)) (node (lf 135804250415303) (lf 123158993305676) (lf 135804250415303) (lf 135804250415303)) (node (lf 3178765) (lf 1153040262869221412) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1409359877) (lf 3490125) (lf 1409359877) (lf 1409359877)) (node (lf 10551960965571011592206) (lf 7526956208386795044880) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 4362575925) (lf 112160789856286) (lf 4362575925) (lf 4362575925)) (node (lf 1925315) (lf 1099009161364930670) (lf 1925315) (lf 1925315))) (node (node (lf 900803498022609030) (lf 1008913528579162128) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 11611234443) (lf 5829873772398985314328) (lf 11611234443) (lf 11611234443)) (node (lf 125907840344261) (lf 7527082324569524437036) (lf 125907840344261) (lf 125907840344261)) (node (lf 16040943787) (lf 91268994875406) (lf 16040943787) (lf 16040943787))) (node (node (lf 9346855575561) (lf 918821190502735902) (lf 9346855575561) (lf 9346855575561)) (node (lf 105564995961004) (lf 7527136356769936703512) (lf 105564995961004) (lf 105564995961004)) (node (lf 12249124504285601153036) (lf 7896071253637961613364) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 7986913337) (lf 129754720993336) (lf 7986913337) (lf 7986913337))) (node (node (lf 118208171548823) (lf 918833290969448500) (lf 118208171548823) (lf 118208171548823)) (node (lf 135802102669479) (lf 7379517370382741323804) (lf 135802102669479) (lf 135802102669479)) (node (lf 5973401673) (lf 10403020812) (lf 5973401673) (lf 5973401673)) (node (lf 3293463) (lf 1153055656166457382) (lf 3293463) (lf 3293463)))) (node (node (node (lf 11074183301) (lf 3539297) (lf 11074183301) (lf 11074183301)) (node (lf 1351717) (lf 6420178585559972954128) (lf 1351717) (lf 1351717)) (node (lf 1564735) (lf 94565516541992) (lf 1564735) (lf 1564735)) (node (lf 16443580645) (lf 17180983304) (lf 16443580645) (lf 16443580645))) (node (node (lf 42334217707533) (lf 900803493189935128) (lf 42334217707533) (lf 42334217707533)) (node (lf 95119232770189) (lf 6715326495137909162008) (lf 95119232770189) (lf 95119232770189)) (node (lf 14430036103) (lf 109962706092076) (lf 14430036103) (lf 14430036103)) (node (lf 130307833233580) (lf 134150351650836) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 1204243) (lf 100066497314856) (lf 1204243) (lf 1204243)) (node (lf 1482805) (lf 1008889886931681304) (lf 1482805) (lf 1482805)) (node (lf 16040681615) (lf 7527136373262611120182) (lf 16040681615) (lf 16040681615)) (node (lf 208914457788476) (lf 17181491270) (lf 208914457788476) (lf 208914457788476))) (node (node (lf 7896026205551422750854) (lf 918839882200645667) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 31339772813353) (lf 918820093407363100) (lf 31339772813353) (lf 31339772813353)) (node (lf 778315) (lf 738675561106538518) (lf 778315) (lf 778315)) (node (lf 3162407) (lf 1099008063262589036) (lf 3162407) (lf 3162407)))) (node (node (node (lf 10134560903) (lf 3482023) (lf 10134560903) (lf 10134560903)) (node (lf 30239724216359) (lf 7084324422609508073488) (lf 30239724216359) (lf 30239724216359)) (node (lf 1564831) (lf 98963563118632) (lf 1564831) (lf 1564831)) (node (lf 7986798663) (lf 1098975075229401096) (lf 7986798663) (lf 7986798663))) (node (node (lf 95118293049477) (lf 783712101566103580) (lf 95118293049477) (lf 95118293049477)) (node (lf 1433647) (lf 83570400231448) (lf 1433647) (lf 1433647)) (node (lf 119310502125765) (lf 7896017207143898185774) (lf 119310502125765) (lf 119310502125765)) (node (lf 202317723713644) (lf 101166076067876) (lf 202317723713644) (lf 202317723713644))) (node (node (lf 10182728842672787832836) (lf 864785697394393132) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 103916265447573) (lf 864776894657396764) (lf 103916265447573) (lf 103916265447573)) (node (lf 16309215443) (lf 112163071557696) (lf 16309215443) (lf 16309215443)) (node (lf 3219847) (lf 135256305746036) (lf 3219847) (lf 3219847))) (node (node (lf 101715094462613) (lf 13691543628) (lf 101715094462613) (lf 101715094462613)) (node (lf 4362543145) (lf 6420241643651337650206) (lf 4362543145) (lf 4362543145)) (node (lf 761885) (lf 16375513115) (lf 761885) (lf 761885)) (node (lf 3424567) (lf 8560262135479863541828) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1138823) (lf 3162439) (lf 1138823) (lf 1138823)) (node (lf 10478020865789331144716) (lf 117658683834454) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 11584834534455200006170) (lf 810734801861902366) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 827459) (lf 972878684984377400) (lf 827459) (lf 827459))) (node (node (lf 79791760605869319544422404) (lf 878287698908119056) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 57728185999399) (lf 100065222246416) (lf 57728185999399) (lf 57728185999399)) (node (lf 1153027620096901296) (lf 1008923970718318632) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 7047028777) (lf 107761535320076) (lf 7047028777) (lf 7047028777))) (node (node (lf 96217938927759) (lf 774708756708950046) (lf 96217938927759) (lf 96217938927759)) (node (lf 131403384938639) (lf 6715425574329711493144) (lf 131403384938639) (lf 131403384938639)) (node (lf 1663051) (lf 11677859886) (lf 1663051) (lf 1663051)) (node (lf 2023543) (lf 13288996934) (lf 2023543) (lf 2023543))) (node (node (lf 30238650327059) (lf 11677319203) (lf 30238650327059) (lf 30238650327059)) (node (lf 65424633159703) (lf 7527055294175667142684) (lf 65424633159703) (lf 65424633159703)) (node (lf 118211661586583) (lf 123159664394326) (lf 118211661586583) (lf 118211661586583)) (node (lf 3408145) (lf 1153051257985663012) (lf 3408145) (lf 3408145)))) (node (node (node (lf 2483134469) (lf 3211609) (lf 2483134469) (lf 2483134469)) (node (lf 855771350710796430) (lf 5829873768000938803216) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 4094074925) (lf 123155906297886) (lf 4094074925) (lf 4094074925)) (node (lf 8929278100447367282850) (lf 82472499068936) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 9597722763) (lf 878287699444989976) (lf 9597722763) (lf 9597722763)) (node (lf 8633859947400709554314) (lf 6641530511643681980440) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1026930679425286276) (lf 810742498443296812) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7315742765) (lf 108861181181966) (lf 7315742765) (lf 7315742765))) (node (node (lf 149534722326536) (lf 10603749406) (lf 149534722326536) (lf 149534722326536)) (node (lf 105564995944592) (lf 864774698855563288) (lf 105564995944592) (lf 105564995944592)) (node (lf 13758931085) (lf 7896107282434980642868) (lf 13758931085) (lf 13758931085)) (node (lf 7852597337) (lf 17181376568) (lf 7852597337) (lf 7852597337))) (node (node (lf 100615985488019) (lf 1008913530995081268) (lf 100615985488019) (lf 100615985488019)) (node (lf 135801968418967) (lf 8264961085922410414108) (lf 135801968418967) (lf 135801968418967)) (node (lf 6510288921) (lf 10403037198) (lf 6510288921) (lf 6510288921)) (node (lf 3473693) (lf 140749837828152) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1105927) (lf 3342691) (lf 1105927) (lf 1105927)) (node (lf 88255274378863047984037892) (lf 86871082516496) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 4228309039) (lf 900815587817930792) (lf 4228309039) (lf 4228309039)) (node (lf 15906676933) (lf 8560027915313891016712) (lf 15906676933) (lf 15906676933))) (node (node (lf 81000834017446539126980612) (lf 10201096216) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 97318390243469) (lf 7895918115857467949080) (lf 97318390243469) (lf 97318390243469)) (node (lf 57729259987013) (lf 7896125292435443646508) (lf 57729259987013) (lf 57729259987013)) (node (lf 62129856929839) (lf 11812388886) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 14161191059) (lf 112155286634531) (lf 14161191059) (lf 14161191059)) (node (lf 31339638464533) (lf 6641539521041959993372) (lf 31339638464533) (lf 31339638464533)) (node (lf 1843405) (lf 864791191529979958) (lf 1843405) (lf 1843405)) (node (lf 17248936127) (lf 134154915053656) (lf 17248936127) (lf 17248936127))) (node (node (lf 48929945346069) (lf 12885450816) (lf 48929945346069) (lf 48929945346069)) (node (lf 35737953558553) (lf 8265105201110486532124) (lf 35737953558553) (lf 35737953558553)) (node (lf 1810635) (lf 1441819) (lf 1810635) (lf 1810635)) (node (lf 3424553) (lf 9076770962947600744504) (lf 3424553) (lf 3424553)))) (node (node (node (lf 11208351879) (lf 3424633) (lf 11208351879) (lf 11208351879)) (node (lf 56628540203047) (lf 774698308261478416) (lf 56628540203047) (lf 56628540203047)) (node (lf 1441187619047702584) (lf 963870381587218472) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 16577798375) (lf 1153022668803866632) (lf 16577798375) (lf 16577798375))) (node (node (lf 6346382602072256233604) (lf 864776894858919964) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 61026049777679) (lf 7084324427007554584600) (lf 61026049777679) (lf 61026049777679)) (node (lf 15638012103) (lf 100067235512366) (lf 15638012103) (lf 15638012103)) (node (lf 7852679219) (lf 127554355527716) (lf 7852679219) (lf 7852679219))) (node (node (lf 86321931657363) (lf 918841537910636588) (lf 86321931657363) (lf 86321931657363)) (node (lf 134702591025301) (lf 963856087935942684) (lf 134702591025301) (lf 134702591025301)) (node (lf 65426915254343) (lf 123158187999296) (lf 65426915254343) (lf 65426915254343)) (node (lf 3318163) (lf 6789149506826970382372) (lf 3318163) (lf 3318163))) (node (node (lf 101715094446217) (lf 963882476215304259) (lf 101715094446217) (lf 101715094446217)) (node (lf 101717107974297) (lf 7527046288075924013086) (lf 101717107974297) (lf 101717107974297)) (node (lf 123160135041180) (lf 2097179) (lf 123160135041180) (lf 123160135041180)) (node (lf 3473723) (lf 9002983994349209714758) (lf 3473723) (lf 3473723))))) (node (node (node (node (lf 1204363) (lf 3293511) (lf 1204363) (lf 1204363)) (node (lf 103914386137229) (lf 5756068777307456864272) (lf 103914386137229) (lf 103914386137229)) (node (lf 1548443) (lf 8264961087021922041886) (lf 1548443) (lf 1548443)) (node (lf 1990885) (lf 972885282054144068) (lf 1990885) (lf 1990885))) (node (node (lf 110511187370119) (lf 810737552788455440) (lf 110511187370119) (lf 110511187370119)) (node (lf 57727112224777) (lf 7527172381168909221904) (lf 57727112224777) (lf 57727112224777)) (node (lf 680003) (lf 6715398563727063498796) (lf 680003) (lf 680003)) (node (lf 128108541542600) (lf 129751768203276) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 10671480971) (lf 810737553727979550) (lf 10671480971) (lf 10671480971)) (node (lf 8781505959783715651726) (lf 98966247473176) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 13758980235) (lf 7084369478396991160372) (lf 13758980235) (lf 13758980235)) (node (lf 16577880279) (lf 15973351534) (lf 16577880279) (lf 16577880279))) (node (node (lf 47832447049751) (lf 963865983540813870) (lf 47832447049751) (lf 47832447049751)) (node (lf 93696104703966975552176150) (lf 783712104586002460) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 972895731106496662) (lf 10402988040) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 3195157) (lf 1098975077242667046) (lf 3195157) (lf 3195157)))) (node (node (node (lf 4630814725) (lf 3490139) (lf 4630814725) (lf 4630814725)) (node (lf 303139) (lf 6641530507245635469328) (lf 303139) (lf 303139)) (node (lf 499757) (lf 1008893185466564638) (lf 499757) (lf 499757)) (node (lf 7047258149) (lf 101164197019656) (lf 7047258149) (lf 7047258149))) (node (node (lf 1155085) (lf 774708756306296856) (lf 1155085) (lf 1155085)) (node (lf 59926403915789) (lf 85772107743256) (lf 59926403915789) (lf 59926403915789)) (node (lf 12027664485213765386246) (lf 7896026213243641315372) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 7584194605) (lf 135249460641806) (lf 7584194605) (lf 7584194605))) (node (node (lf 97316511015049) (lf 89620801781790) (lf 97316511015049) (lf 97316511015049)) (node (lf 3691405331) (lf 7896125281440327368728) (lf 3691405331) (lf 3691405331)) (node (lf 130305886822541) (lf 8265060178308352278580) (lf 130305886822541) (lf 130305886822541)) (node (lf 1693418338862825560) (lf 134153572876356) (lf 1693418338862825560) (lf 1693418338862825560))) (node (node (lf 118208171532423) (lf 918834390481076278) (lf 118208171532423) (lf 118208171532423)) (node (lf 7010591510958326464662) (lf 8265006121918684200988) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 119311441666201) (lf 1044920335231418382) (lf 119311441666201) (lf 119311441666201)) (node (lf 3408159) (lf 1098986073030033476) (lf 3408159) (lf 3408159)))) (node (node (node (lf 4764803079) (lf 3244397) (lf 4764803079) (lf 4764803079)) (node (lf 125906229502117) (lf 819734300642836496) (lf 125906229502117) (lf 125906229502117)) (node (lf 12953575599) (lf 1008901980485435432) (lf 12953575599) (lf 12953575599)) (node (lf 15369543845) (lf 6789149491433807593480) (lf 15369543845) (lf 15369543845))) (node (node (lf 95118293049483) (lf 734173611149213724) (lf 95118293049483) (lf 95118293049483)) (node (lf 130304007577741) (lf 783709901133512728) (lf 130304007577741) (lf 130304007577741)) (node (lf 57729259986953) (lf 11543642156) (lf 57729259986953) (lf 57729259986953)) (node (lf 1958123) (lf 118757322850326) (lf 1958123) (lf 1958123))) (node (node (lf 7748434236364146507923) (lf 1597480) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 93091568025198314593337380) (lf 86871887822876) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1843345) (lf 918834387058524214) (lf 1843345) (lf 1843345)) (node (lf 17181884606) (lf 134155988795496) (lf 17181884606) (lf 17181884606))) (node (node (lf 31337759285257) (lf 105564055928896) (lf 31337759285257) (lf 31337759285257)) (node (lf 3825655833) (lf 783713199668396062) (lf 3825655833) (lf 3825655833)) (node (lf 1663131) (lf 13154607172) (lf 1663131) (lf 1663131)) (node (lf 3457325) (lf 9076843020541638803512) (lf 3457325) (lf 3457325)))) (node (node (node (lf 13356032135) (lf 3187075) (lf 13356032135) (lf 13356032135)) (node (lf 88859811120682653817520134) (lf 7527055287578597376016) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 106115691389105) (lf 963875879145439272) (lf 106115691389105) (lf 106115691389105)) (node (lf 16040911047) (lf 1153029265873731592) (lf 16040911047) (lf 16040911047))) (node (node (lf 7527046286980976582788) (lf 918823944650850332) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 11142328850567594852366) (lf 7895981166252251250712) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 128106595147913) (lf 7527136368864564609070) (lf 128106595147913) (lf 128106595147913)) (node (lf 16577880243) (lf 17181212708) (lf 16577880243) (lf 16577880243))) (node (node (lf 99516339658901) (lf 963864884028997667) (lf 99516339658901) (lf 99516339658901)) (node (lf 6936804533563976614036) (lf 6641602571436743295004) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 65426780905495) (lf 112163608428616) (lf 65426780905495) (lf 65426780905495)) (node (lf 3449251) (lf 972874287541846052) (lf 3449251) (lf 3449251))) (node (node (lf 828746454143238280) (lf 1008918479804039244) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 864792845495992472) (lf 774706004842872862) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 1843297) (lf 891802896575283236) (lf 1843297) (lf 1843297)) (node (lf 3408193) (lf 1153049062452035672) (lf 3408193) (lf 3408193)))))))
set_option maxRecDepth 524288 in
private def p30491 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x104053801701f507360e68ec503c23caa0e6c1df03ca3b220e4c1cd0032072238ac3e10e29452e8a5914d1dee0a6c796514d853e0a84777514b9c8e38fc14e8e38a293091c0258262a28f11542fd90d08e2b0fcc1f78b188e231c5430f87108da7007c07090408da31b4c30e86d0a28b143c30a51438bd6033c86a86c5058a450644587df90de1f7a89fc6f90e1d44f632d870ea277047c014428d88ce11ac146513988ca0efa89bc153038d2f360678bcc90bb1fec42e4257847e00dc15f8256a26b054c0c45133816e04aa898c0b701f544be836842b0dfe0d3282ec20f20ba1782896c24922571a1414650c788be431a3fcc41710121fe23f7c8790fdd44a6250865b0971449e17282ed055e03e211ec46b0479089e1068226a24b092c1578028a24736ac3968da6a243117c246476b8f0e1dac40b84c0a003006c31b4fe78ce6130624d84c0896312842584fd79fce1ce439b8fd69fcf3f9c39e9000a23f07dc202511d893601ac261511b868610aa7e9c72f0e5a3f4a88cc0510309445e12486810c6d44563e78786a227056c2c68572a2231a040388288a21f01b486f510d8e162a323e4c7c9221722043c45109902e21fc3c35107855a0c62882c4a10a12440e02384b6a20318dc37e85e0a1ff17fc3b350fd8cea1a7237dc6fb0e1943ee00587c710fe1da287cc4170ffa22443f950f7847e423412d488588a611d23bec8850efa211430250f5886611da879c71d10ef22243a1877f8efe21da878c5e70e9112a624c84a8897b126c25e50ef8f8e43b643f8816a1d73bb478d82931e0143a63498f1aa1cf08fc12b50e580de02a2871cdf51bce1cc46f450e186ae18fc01d8258a1bf0ab405d812aa1bb054c0c240ff88de1d8207ec0fd001e03fa81cc467207143468688604a1b71c9c3af50d9841611640c88230a1af114c86150d5887e1b143a750d38c0e434623c90cf9096213440250cd841e08ea863c2ad064a0c7a83ac5eb0d7a40b224bc765031b118c3b04187830e00440c64495848e011432e837504d102c624b8419092902be058800d015d3c1603780ae8edf0144259476d80161dbc3b64eaf8b321782756c32520e91ec643c87b08f9b11b43b147a58ca212c2042c05b00ba017c02c8057010a3adc76e8f171e0a0c2412490cb1e8e1e943428f4d0e663ca41d682848f4b432c7a38249217a0a3479483bd0e663d32043c63f04ad021602d8059010a152c7564085810a020c043805d00be016402b90a91d5e1a1c3e690bd0f4a152c86590c71d751e9634390bd0f9a0c243d290c79d721cf475950bd849242f23e6c4a30f991e96124868706123aec27b87a5218d42f61d6828a8f4b42f414547778eee1e92865c2490cf60a22189c0bb062604aa864c64f0d39431e25184f70cf21342862c3430781430e21a8478a18301440c450bf82a6072a85ec1b515c93abe2a58eae8f3f22043cf486190fe21822cbc5430b2e178285dc65f00a612d2409c8411025424e44087c88f9b164427a84d08ef71dec3e647a78ef61e9a05ec2130179320e1838303085520e62948c828f8b219c41c47bda1261ef23c2c7c50c0e1e1442750afa15e1ef285cc28d0d021a143b150b78d0a0a2a85ac249051942ce0ac81c4a163054c0e2501b8be6406a857c891108542b6316870e95bb0c9456e50aba12a181a854ceb10a963c5a11ec20f025208f2848c20d2121429e3738760a14b0924343828ca147111c249479190e21e42850cd950eca35ca847c20d211d427e0b988110f47219c3d1485f90e2217a84ec6f90e19426e440880ca1331a1c1454831912220c284bc7b510891f7644387dca12b40a442250939122220a41ac77f106942462fa908f888e089a846c81310821f2a845c44520d520de4068881106d40762fa901ca11320344408858a10f1c2c21d874ca10b1fa443c8888a1070ab418d50818c9e1c3c313869a8d4b1a9439b87391e551a96796873b1ea11a8e351861b0d4941fe7998f570e7a3d7a83ec3e904a23bba83dc783111941e605f86b320d521ae44286bf0efa21ac379486d811638f23c0c78110d9414e21e9052a0ef40a48325075888a1232832c43920c941ce1fd901ea0e3109c191506f81e2089a836c24b049a10aa835c2ad05d141a634986f0a0cf0a4c77e50658bde418e385874ca07b114481e50618ffe1ed644387b4a0bf411c23a505d82b608ea3f3c8870fcd416e25284a70bc14166079825d05d5415e1ee8f2aa05740ac37950558d7e0b12829c5ef0d7e1d3a828c343209f0ab4224842aa09b08242f7821aa0970f94385847520931d2c823d0290ffd41161f883e51635410e225817f0449410611382230896062281fc26f1e0140f619d839ca07717bc3a65039841e06b411d50378cb612da3e7c87f0f9d40d60818eb0900f1e1440348518ed6214430c47e590de1f92819c2ff10d21f8644887e0a063054c014502f841e08f2816c6ef0e9e40ae4359029910e2212813c20b08aa11e411990258ffa408e44887bca04302fc174501f8886123280ec20d01ea406e22682268f7310cc10484790196201410e87838f061ee280cc2090196087480bc133202b1ed4443879688fb18b4312820f047606bc0d68728844b0834112447b88fa101c23d5013841217a4219821a8c17082c2fd84550461182630585cd0c1140461eb845108f5) (ReplayFast.packedGroup 6 0xd0c1c05201888e08928ffc461046d47f61a2815e8f2b01c405547718f2a1dc28fdd16f098547e61858644a3ef01cc81e51f58ca212da8f9c467046d47c628f80bca3db426c8e451e5a04608c28efc63d0d3119fe33f84d0896b195c25a47038e0618da8edc0d9005141560a99055226d46962f98222a32f0c2c8a1c681051142e6237902ea0ff1e8c005506f838e41560e58467205d410634384d0a07b19e4268501983ae465a7e9c20d2081224621e9018910f10fc8a1487f849242e243cc43f20a91a96352907e90df12848f648578082479242ac06d23bd213633a869e9097193434e484180d6469238ac4710e2920fe3958fd2810f08fc043421b8412086a116c20b045908ce1058232907b17d4837425b847e096a12ac23f04a9096611f8258843b082410e42178412085a10cc209043112b624c84ac90770f3481e4235841608d2118c20b046108be105822e850309041404279848209e2261c49b098509f6120827c84f7090413d44c589361312404c4e123b51eee40487ba8f3720243cd47f7909a1fda417c84d10951fee426882e8ef31fec3bc478d8ff61e3228cc8410a311dd64208774903f210440f47af90821eba416c86f1059209643788248fb321bc3ec479990de1e62411c87910451fa643c87e88faf21e43eb47f5910e1fd23b9c8870ee520ae443882a8ba722442e947eb91221faa3b4c87f0ed1186642b8618904f215430c45d39076174a3fbc83f0ba51fd641e85d28a33209c28c44178fee105a3b9c7f5082d002e3b9800a8ee31dc400547698ed2002a3bac77500151de63bc800aa2d719548b551ef8c5a1b3a337c0650cdd455e03e9156a2ff07f41c4511180d645fa1e3c4a3078d0eee26e83ba851b092414646458492444212bc64504ad444e25391129fcf01ac7f350e1853a43823b7c4a10edd3ab622f8eac8f4b12843d250bd80f642f2189c0770625406e106901a82bf08440af42b784960ada144c24905110a1e1248286844308341104223841a088a114c20d045109ae123826a84d3091c1344265848e0992133c24704cd0a1612482848967128425944b9894212e2268c4a309a10d36126834c8ae7129c2b94263848e098a11cc20f047108de1078236a077110481d44b5894212d285bc07b216d46ce34191b2a2fb01ec8be430584960c128b8c07722e1436e23490daa14b01fc85250bb894242ea8f6c537096947ae2138423078147a6014862905113c1609f8f04a3cf069401451e5828a029a8f1c10b00510bb6038824906120a22173c2e7083a0bb28f0c65b2205477e09f80a68957138425551dd827e45d28edc03d095513f627e84a30b1e0f1a29fc6570a7d476619a904f066d41462329050a3af0d3c0c451d580e246323eac7fb0fa9465614b9194a3a70e8c215515d808e14248ae50b784920ef485b476d8eda20628e8c5db0b49473e1778108a39b09241d78685050d0a2e124828b05120e8c64146d38bea1b4a8c6c249231912ae24c863d0955472e8308472a37b126c8de509982ae17821b8c24900fe1a1c84c82890746320c1b88710a3931264255427f848209fa8cac2410cd24652182c6ad0609471e1d684028ed7199c3b551c5825e0252895c07b04920ef489551c38cce13028ddc2492375470601781e1012d46fe0908028a37b15e426151bb875a42628c6c685231921763c6885d0d3146e637387cca36f203404b51b582a2075c0d151af83ee46ba27dc07d09f546ce251807d0b361342003c007021121c628d85e08f2721fc3c9486590e221928d8c1f9235f010c056517b8ca245ea3f9c8910fe6105a8d6c15103ae00f40b951ab88920e1a8d4d19b0cdd469e049878d0ff6208425fc49b097d46961c7917ea34707e402180a8a2ef01ac8bb917ea343092484c519f83da02b28bbd1770fa9467632790fc896f128425b519b82121e5440d51998cee1a72350c67b0a161a828cbc03d02a212ac0d1880b0f5321fc3d45195871e09fa29fc4a1009a14fa8c9c2ef0db946461b78365085545e602f9179012d1b1e35386c6847708ec899515582a2068a27dc679094613ec8aa51718612432a29fc53f096922062c981ca902f45c440b466f8cd61302182c305059a02ec15b43bb80be19ba1dac3b5077610aa429c88110a618628c7c24905151c4e33c84f10d431944350409b901a024a04cc3770e25000604c8001013546361d7828aa317126401984aaa17f07bc85f517b894245ea8b4d1690d9946263da87bea2170ad4215480da21620328c3c21f031546160199166a3070904338839704fd45ee028917aa30319ec34e517f848219cc13f517d8cf642f28bdc507096d45e63c691778ff620847f3466f893619bc2bb84c2a2eb07f4057517388de433281bc00d003a40da8b8c87f0f0e025a16dc2db059610aa8b7d09b103145b6394867d092d16362c685e0a2d71b3c8b4c62d0e19459e24c86470955440e25184f3220545962e584c70b89458e32d9104a2c3128481b515f812e1e2e420878aa2bb07cc03780ac878f1a0c03984d0878b0f1421083c68273010409c9130a2b7193c35050e1847e43828acc46320e51e564388794a2af18cc31391558b2213428a9c011001a0712433c00d038d1eb643387ac8713144c05743858712106c1c25151898e167284cc07f2131429e23690a6a29f10d421f8caca29b)) (q (ReplayFast.packedGroup 6 0xf0a9d3c4a30aa54e9622a8476a747064c117523d8d0e01fc91e53a186ea09929cfc0d304391fbe23b87ef10014e762f492daa73706e40df8028a733172c2d1426b86fa09aa9cbc08b026d4e5623381c121994e4e23381ad046d4e460d790cca71f119c0de8236a71b17a49be538b8bd24df484b8604a71317a49be9387a12e181a9c2c60902661e6e3cd884ea70708cc9c0d0af0c094dfe0808552a3a347442a9537d887a032c10e458b8b1617829bdc17f070942b632a90ad0d9d09ae32e826aa6f3133c2a943218dce0c76190842306394d462259350a6ef179486ac77d21a94d663939358a6eb06cc10253738be6410a99dc70b087e1afc3a5888911161fa43ef933aa6e303ac111536f88c61d949af536d8d0a0a1a9b5c0bf04414da62f39086a6cf0aa444353658ae2057a9b1c04301554d862ea85a0a61b17cc223822508c61d949868490a6bf110c1fd8490a6bb01dc142535ba36641041e05359836a0f0a9abc7810de54d5629180bca6a7117c194848ca6a305fc110534f8cb2099a9a6c5ef0d7e4cdc3a752ef82c24bba999c45f26654d2e2f5874ea6931bf42b950b1875a01ec85853478dfe4aaa9a2c87720754d0e3f987db05854d0632c8264a67f09bc17c533da10a0d7a99dc251058610541af533986760f4c1af53378552220c44587e10fbe1e0417d82c305261bb299ac0eb21214cce1949072a6630aa4162532f8d8a17ac3a8532d8bd64352995d2d90ffd043e291810ea6530a0c89c53278eea209a356c45d0d5921ce4398744a64b1c2c985487b905e21ea991c44d01d208840bb817d258e175c04e8029224a4c0409f80bca6430ab4193811b0dce11b418f410f821e02f298fc34307054c7632b84b6a6371fdc4465319a0be1d3298bc6bd08eb11d498ad0470e9d1fee3fd852aa6271a4c3a2530f8be64c3a988c18f04014c3e80d82250092037c0bb8028a61b07ec30a530b86764be621d92f8a6131a041435303889a4c0a983c2911f354c16403887ca60717cc963530181d2088417482e302fa4bf297fc2e325fb196413452fb8d2609bc7d652f986c21fa4444874ca5ef1a4c37952f5888217bc359874ea5e705fc1c152f18f021bc296ac445064a4b52977c70507054bb6137839aa5d703a411052e98b7a1852973c6bd0e914b962de84cf0366168a971c70b1a694b861bb8710a5bf45041614417867609bc20b87e505f54b3e23592cea5bb16ac30452db82d2086a96cd029210d4b5e231876509254b5622f8492a5a706541ce52d186761fca967c117205d1fee3fd888ca59b197413252cba0ca1c2c444877f0e8d4b26445882d0a5d4b1e0748226a58b0b8c961c2b10d994b0632a870f0c5a1b3280fc45d07ea407a95fc04f04c54af65ff80d316c94aee3298264a57317cc11352b788ba0fe424852b5819e040c11992b382661e643e152b180ba137433980972212130a957c1ed226d47de27f91f6a06301d481852ad8ce609f2955c155069942d6357842a810b01dc85a4001812e021400052a9806607948dbd1b722cd12ae01791c1101a12aa953c507096d450e03b9142a54b194c87e51878092461c0c5906d23b54a8e01784e323914a860258266a503013c94051878092461a91ec65f00a648f294fc04f0cba0df4134529d9066160294dc04d09654a6627784b2a52f197c02984b88d5f1abc15b52958066025a93bc30924ed4716016805923894a4e0a9837303114a4628084b6a51f16442779040a51b0dd4134485d90ba0252945c65f00a612da944c5890bc148960269224a50f122c19b5285859e10aa437c6510a0621ba91fc053247d4a0e028916090df013443752818ca649fe1b98268a4f70d6493d527d8c9612a288ac66d005a04bc88a527b8c92096228ec51d0d6149e61a183c2a4ef050c198527589a61a8a939c66d04f949c69028786a4df01fc145511585ee025488a827ca4db052419b526b8a1a1a8a934d2670516186c134826706c60b24641842b07520a12933c2d506da098a932c6870511498e164842aa4c30c3423f8334a4bf00b4097925d80b219bc8848092a4b701c405652598ed21e3c06b50e583e64392844c4a921121a6292bc03d06ae096292ac067071e09fa929c65d04d149461a184650785493e30d8266a49b06a40af524b834e4492924c06f03e202b2923c65304cd440e3289102a48b20543bd8258a48748143e352418c96439c84691c8a47f19ec329923da31e0a24134905104cd48ee32f8268a473011c259523785ae099a91ac151016a00d43b6523380de07c4053476d89361db48de5231808a098a8d6c03d0932054483f91aca45f1de441084c4a45b424c1e98258a45701cc27f80aaa453011c28580aaa44f05fc22585f50449489629b84b2a44719a414c827ca4431e243c390930f9e0964873827d04fe10dc1a982a908ae1dcc3f6839ca43f017414c91c0a16b0c5c34090b4a3c7054c8f19136a2870c5c8a1521d805206dc09551bd80d246f2356c3f909190b4e16986ad0171123e22e848ea43718143fa8844a4330d0c1bf52178d0a0a2215ac2b50c6d48563279180a2df45bc33752138d5e02e605c82b6a42316dc2d58b4ca41f1184817520d8cea212a905c2ef06614826234842aa40f1ed480943a5874a072a8cac067232948168768fe68ee3054c8bb838b039504263b88108a407) (ReplayFast.packedGroup 6 0x46a2031c06322291b4e00786d29ba319246e8527780be4f2a92bc46926b149062fe93a2812300bc048523587d24cea911c44b25e5487e21c92da800300b400051fb89ce487a8f9c03f24810e960ac83a48a33127428c51ed887a44b270bc4411c2d38060398e00a39f01ac95651c98cba4e828c2c4e32309459e01e9166a16307bc85851c180de4aba8d3c43f265d45a622692c6a09701f49474fd7886a412a7eacfd70e561ccc3988fd4907b083441e4dff8cb637fa820c07f2081457e2309390a25b17b49cf51238bd210e42db8605212e4e72877c4410bde1ed4814821b25de40ea846c43108e538362f68e0ca0ff11ac0948236a00311349874e3181d24d42717c767214d38b62fc85e90c0938ae1f8847a9c5307048f94e27816a00d483f4e258bfa064c1184e218656124a70fc119205d386e237875e9c3306b423383be9c2f17bc10e4e1580ee44b2709c5f5044d383e3c282329c1b033410e4e0b8bca181a703c51b0a6617821d0c0330c7a0e8404b91ed0f110e8633380330c7a16c48fd91c8873f0e84207839e851b0a348664e0586ba05ca701c05d2445380627c93c89bff014425c4dfd807e192c8e44dfb8cf61a7a0f6c06f02a607b40e54de38caa45a26e8c35d04b1130e32b84c29b9f01d40e74dcb9bbe379c26a8de29b6b192c6da4dc98c9600fc6e44db5807e36d26e4d16706ba49126dfc03f24fa14948b44dbd807e192c8734dbb803a40026dcc5550d9936d6254908d21cd36b66d681df22be1f2a6d9c6cd01e61b3a6d6c64b24ad36ae3e387a90345130687784c09b5318f42544da78e4e16926d2c4ed26390b86855874e800f001c6ec409b80960b82003cdeb000e10946d2809b0daa1d8a6d2c64d2331026e9068dcb013619346e88e0f1c0a38a4718829505b2386c9d0872d1c5d026e04d864d0d3a189c386409b9b6237443269199224636b2003cdeb1ba236c404d80070cb20b649d08da5278e36a46d387371b5536966f58007013638240068425231a1e4e8cb8762800f001c91a43bb80ee37fa003cdb11bfa3694003800d00ee36e41dd812d025e36ec6da43bb9ba2026c6d88dfd1b66373c6d28e27000e01fc712857909ba380c01881db00b6469a003cdd1013636c46fe8db31b9e369470180311c4e076c02d85dd231a38b42d08dbd000e1e1c04984d309ba410471240078af6076c02d90ed0f261ea41dd8e2524ca46841778309071636e400381a29b7b36c46fe8da5041a04b46ff8db9025e36d416f853d01f936ce10885dd041e01ec85b83ad237616740e74da5853e374a04dcdb10136369470091c09b4b36947058da8813736c46d18dd11c120b64027804b001a00ac029919724ee367c6d88da31b7a36fc02c809b1c4e38646da8e2109c6079405a812f012649743c38e250f26473c932409b80b2387c1508dc91b66385470b81e1101204bc04d4da39c0e36a46d182971b4936fe70d82a11c5536f66df82a11b7936866fd8da11b460a3c6d24dbb841a084c6dd4e059c1e0a447024dfd9c1a384c6d44df18e4e0f226e8cdd1246a37f432c82d924d637a414c82a11baa376c8c693a11bea1cac6f84dfd9bfa48d26e8d235001a38246fe4db99b7e0a7c6dc4dcf9ba20a7c6e752359b62367a871c48b1bf138466ed82a11bd1381e70890e29bfb49ac91a4dfb9bfa0a6c14a8dfa9bfb381c1488dfca46b374c14f8de8a383386414f8dfc9c030a847004e0da38238341488e02a3830a6414f8dfaa1c7386414c8e069c27368c1498da09c230a8414a8e0c9c170a741508da09c0336a414d8e029bff084c1078309025537160f680a69b770b7c07b42e18cb20b841334db19b8a36c46e58dd49b6336c46ed828f1b7537366e6829d052e37ea6e6cdfd0526381a6e2cdb11bb637a414e8dbb9ba6370c6ec4db19b6207f46dd8dc5231a438c6e5c64d230137166e28dc78a221a8a6ddc06d00e201cc6dd8dc59bb237146e18dd29b77177c6dd4db19b6237626ddd20d0aa536c66e18db10422083c6e6806f038e07141d883ad1ba636ec6e24dc3808a38226ddc6a30bba13fc289859c9b63370c0578db10086143c27c85dd031e167c6f18dbb1bcd37166ea82931bd136c66d88dc3829637626ddd1c11b8136c60c785dd015e029c269850f0a2213e402b806d00e2167c9dc8dc51b861964704826705c236c46e58e252382389a6d8c2410cd236ec6d88e131c2248d46e34dc38bba063c2cf8dc31bfe470470082931c4d37fe71282931bfd370e6e582931b85382616c934e9b8b17740c7859f1c1638246e291c18af2075c5a2480d901a4702946c65d25194f3e329869ea79b1f2487053bf8cb64efa9e5c4d909814f260a3804101554f1e6ea82991bd14f1621985e9228d4f0e2f784410e9d4f0681284769c3f13942738e1ea4cb01fc932507fa0fe05ca711c1db0af24ac270ece1d2782135c2708e229c3b387471084db1c3d4f069e08e24a75f4ebc6ef53c189aa389a9dfc50109614ef6109820f0aba04aa135c04f04d54ede32b93b6898714049db437d80be130a0c5c37d0315445e3549116a77712842518514a77308441068184a76f14d425853b584ba0b8a9d8c05f05364ec29d9c2952763079404b53ada75a095a048c05b03a602429d7cde309ae37a29d6c7cb0f1600029d5c5fb270545562ba838b00b6074c8aa53a98b1e))) (q (q (ReplayFast.packedGroup 6 0x29a859c12d07ba5344781826f1626022c0c88e3f1db201bc859949ea9ab1a7487e86770eb9534e0b0837e84e3324c1388d60a8c701b405587c5801e04aa138c1d1295e34741ee86931e063cb413886a309a6518c2ba84c70b7e3ca479584bf103a1f142dd54639a321c74a318f34a90f1b54a4354d1a95e3022a67c3db03223b6471f94cda2a601bc053548f8ae61782098ce17202a04c270cce1905360a547754e199c760a3c71c4bb7976e0a5c14a8e46976f3c241508e3a84e75324096820f04e60d0c1df8e190382527c42bc4490686517c1e084910e4a1d4c836842b05920b341c085c510ae43248a5485795da258c64d8c9727a616c432784c19ea63d543748f5084e7083ca64827310ae53344e389c51ad2523c8668bb70d2606ac0d2844128ae4e7c6ae84c1291953368af94af1a3a34641ee86930e3a3cd479694638cee1ca430f869c90af09cc4b08963041e523c866902f16f206ac0d293f128ae44ec260c42708920974a2880f305d6195437d427385720d3c09688571626317c67d808b07b638fc78180af219a09cc13884d3293e01bc1a280a7297e00ac12e80471dde3c9c263864b04b61304794485790ae324ca578b2d01160fcc71f53f1888208549f8907b28c5532e1b4842a90af215ca578d6090af31e4576812d015e134c22482b907be433403780a710ae0974021804704423a547778f271b6b2de40668db4a99304b419a54af84de52baa4fc44900de527c05354c3868606b4a618e18a98f3e9c732829b1ef95236866948d205d531614e8eeaa9870f0c342828900ee08daa4fc25d293d5306224825d03060dfa1ddc3bb1b6d52fe03781caa97b1b9c8414da39b46097c34e54bb88c61242a5cc07b232d515e224842b28ae060489254b780ea437aa5ad30926da1d72a59c011039552c6038918ea95f0f74781543d81be50f2a56c08d1b6952ae23894589a1f343c1378d5ca953454c91954a783220e728e8c07b23a152969b690a5050a01ec2d154a38116023464354a183223b5aa08d04d20760584a08549f80860dfaa4dd49b03955276237887ea9370d140a9837ea933109c1c3549782020bfaa4ac4350e99524e3938762a8ef1084a3b46b18bbe1ac2979c44925e60dfaa48c6e30f99523e2379351219a40bc077948d834a44eaa45c51b0a82155494554898d221d1aa43c7170ec5148629086df0d6152160818392a90750bc70650278bfa409aa40d1b9281a1a1418d547f8d0a4f6210bc161042e032c66e547d8e2e46e2a3dc0cd202d1b5e15586d705fd51e60819026a8ef0d14a2d547588663832a39cc5f02062faaa38c1f5219951b6a368bfca8df1d9c792546d987e4c8c5b141759ad24c8c5db41718366132c2d1400382ea000c0b8546b8baa176c2a054698582093c1c2546787de11eaa32c24d2831518e64d934b1919518683d8e16a83b1b9ca0e545f856210aa1c9c20b20461f841c987f2a3cf06ac8f3545d8d7e0aa4161545ba27640baa09c0f52825516609693b2a76311bc9d85457889210ac1bf825d2249515611c913b824a44ea1cdc3390fe50bce20a82f3073546fe22d8232824f049c8df545384220d1482741238bde1104a22821a823b048c08e545184ba06041c2544f8b8a3caaa26c3db288d512e127837ea797040c22d93caa8933acc9ae8f02a88f09bc7815445a0f640eaa21c7df0f6d51061648380a87f44cc0069130a87b03bc014543b8e1a0e02a1cc07b051150de40390d6a86b1c341c1543382f6060c01454318e1a0e12a17d06108f150b622a83f127823892a15d025046521fe43f8077205d50a62b98870a84f109c20e8380823b047401454258c461884213841d05660e0c1c0804f02f200a29d3c4a5274d508e1c083832843013c133541f8d7e3362a0ec46d27b20ab4094907f216e0c8aa0dc5210d6150661a28028a82f17ac6c7439385f20e4c1165415887e17bc99d907b0e9d504e2fa8228a8231c141c353d38e4a4f4aa07c17b0051503618d9405063d5026225820d068650222cac7cd0bc21a0c37e85950e51502e1598322a81311b439287210569500e1129403044d0ad683682b50855501e0259246a31b01dc8c6540580ee463aa01c04901f5500699d93ffa0c211ea9feceb1190234146aa935d207d4fee447880708f54fe61a3842a8e07091c1ba825f0e054fde0cf822ca7eb187c30d8728a7e710ac83682b10c6d4fc66468e0d16f1498e224836324c54fbe00f81caa7bf1d9c9ef53ed9fce3d3a9f5c6bd1ed14fa62fa853d044d4f9e71e8f0127cb01c414253e3882a0bea9d9c76727654f861998f24a7bf0cdc79253dd81760ada9d9d0a727654f6e1b1842aa7b311bc3b153d78d7e3c729eac37305cd4f4e39086368a3b0ac428e53d1900e11da9e5c5fd04654f1e22a8232a773113407a82e8a7670cd479253b1820240ba9d6c435265a221c4478411100e11e29d1c467085548de0259236a743067c2fe8230a73f1af49acd02b26954d3e4038e2aa6971af49a5533b8bde4df2997c6d505f54c8e82985ef20f64df298ec3ed08f54c3e35f8f68a5e7109c17552ef86d20baa96dc2e705d60ab419a52c786720e0a95ac44b04494abe22d92b4a55b38c499143a189ae0e82702c03b1c0937ee2888dfaa51f01749d9527d89ba4ec2937c037275912ae27084aaa3531a1c937511580ca) (ReplayFast.packedGroup 6 0x21e40c7826d017e053c8488d5ca81f187438652b5841610fc3a7874b0b9a1c1411987bf0fba1dcc19c941093ff503c95a49fb93f627fc014541b841a416c2fa89fea5431974950837ea7c30224a0d93e08cbb0dfc32e8382a7c304b49f0543d887e0b148a08750a7470d0c9d1541b842e112ca5d5411870210ac12782a705854ff61c0865928454fc605f9090a7db1b147b45327a8860b1210bcbd32956085a899c27704ea4c9a730c07503891f6e1f9808b03d5085e6bb82092266022422187db21e610f41548e61042e0ce41a182a902ea115c3f947db994e4c8c68e4217819610f404487b30fb6085ca344e61819610f404483810706093c7308216a7cf411c23c533ba08e40ea983c08b18bd44ce8998bd2a50b1a44379524b87e607a2899d0f30e0a42ca879c08919b942cea22933a9cc3510c1604e5f82ea3302098c0cb0261394672f8e51053a398280acbb71c7e3c0c14c8f2c877b19d41de4f818b261d8a7bad015026d39760d582389b6736cc7c093071cd536ce6d98299053e3dd2729c4c70b3d38de1498f029c23093ca694ded85ae0dfa372c6e5231e0c626eac1b1265136d671e870301162c4a6d9ce5305263972596c3dd07e62cb26d1c7610ebe1b7c9e94d5588421242682c10319f709bc1ee9448990309bca244c2981be02f256cc4411c190226a55808908c635da4e3c441209909c6a0d8636811309c4717808890af1b9c191427181120c9413883f510ae0ab443fc6e723721a14a06485781120c94a5e808884e33ab4044414f86860efa044d4ab011209c40a7886d10ae09c40a791cd10fe0eb46d193d890db09b41fd83f527ca0a149ae807b10fe36cc9f38eb128e6040c0458ad890af34146408c290206112409693fd1bb23ac41a183f708562cd4887886c829f0224792814f0ecd0b462209410829f09c41fa83fb0112053c168885590aa33ec6aa806d1d6251cc081903f183d2156037807510ad0b4622483f507f604b44e382d110aa0b8c17390df1b6a33ee67d8b13294230226dac6631d624834875947290ab04b4899879310aa36ce62f8cfb1626302404581911c6d0b461fd83f5138e04b412e80a705a235563818aed18f252845f549c7825a454c0e280a7003e04ac42bc2d110ab1c0ca398eb0829f08ec0a74703a07e21b4596423ba19a01d4817414f841e022413883f510ae11241fd812d10aa053c38189dd20da10ac892817b044208ec4ee8857138d2776224818301de08824e3c2af025a11244d29125273605ec2e28f011c7a3bb47618f190522078457649a5814e1e4c02182208e0711241388373250a08820a7d0cd029e2154107808904e20fd442b844907f60f2c15c834f0e0641b421589a5002200ac0e58f011c7a3bb4148825515da1f1c0469205190e131c78b49a5855e1124892939b02a60e1c3828f011c7a3b0c776829115da31e45bc8c9703c243cc81d470385720d3c09680af014e134c008802b008e072c2638f011dda3c5478b8fe70c962064849825a829f43340448271025a0fec12e80a705a2053c81746639e023ac417b8f1e85a3317c4368b12829f04b413883fb04ba029c1b9837510aa083c04483f510ae112438186630856449416782d1029e04047808e3d1d863c847498f1d0482017401786412152153424d8f1f0d4e269481f808b165926965bc870701824c9a381c12d07f60974053825f0892083ca2f849308564494168815b0e061d4c34e8f011e3638f478f8f1d05321ba464d4855811209c41fa885708920934213834506c60b94171943d10a908ee107823b046d215642b902f016e215242bc9a5138e40fc4b14855805203cc42a861b0c4a36ca42ac84b21d64fc45bc47938082029a3aec5d70aa51c9628d85528d6343f434e83bd8cee1d8a138d4ab011209c4224848d1a0a27740968c811e2637641de834308561ac41e18685051201dc9c78eb1020630a2358cf13077a0d0c03d82890cf63c6c14e82a11dda38f412e924b293d0ef6136828727ce19ec1508f1a84e311242468d05089212344ee812d190240fc7898dd91e02355414a8343077e38f4037949f034e515a044c271011253248e683f509164c243ae4089811209c40968335091637e42458f1124c63bfc14982911ec6371c72743bb84de35a2044c2712956112415c834f19020fec2458aed1e2237e49318eff0776393c046808904aa1f1c87686b128e63b047f383bd0ec11ac681780ff0aa24fb21dec5511e9d0eee09680af09a60eec9198855219a51cc76043bb808601040238ea5044236d47a14271a99209c439283bb068609242248491077a0f0c34287530512007403886b1070248548a546b18686112412f82c905b24f4c358842a877b01ec1de87928fc738446cf43bb868604b462f885728e62fac22d8c9b04da11241dd842b054e0b3418982f91d7a1f8c35e90ef191a40745bc4da3a28608e242bd0cd205e0ef48a193d88e4b09c4139d30926da1d8a138d4c9089204b41398271192612441a183bf07821d4c392872110ae06c40d38dd51346269468e94570d26084c6f480290d3a193ca28485786860f043938725077e527c42b8da31b4137561a183bf089206c40d38dd528ae10ac31082c90e1a509a6eac2131baa37b409582f71b6d09c61398c9304e204b48598cfb183e2cb4081808b07e63acc71f806d0f8a)) (q (ReplayFast.packedGroup 6 0x365482e80d328791f066ce8b4f032638943e0946e86031c2c180551185d2013c97e42fb85520bea9a1d0f3160127fe0b485b1032627fc712504daa0e2aa27f4c2a90872082c22b833b0bde1afc3f993430f66220c3a5835d20990aee38585ef20a61afc7f4888b287a1f7c15d945c9fd31c2c35f8fe90caa3f9272fc70b1cbd543e2308e1eaa1b4734984875aaa17452495f8220874710ac1d183189a1f3ebc80686bd1a1e32329f4d3e918da0fac576550987be07a2a83c0890e223dc4a82c70b1a8936b60198dac86270c4c1da5503888e52ea6ddc6d91b7618da3e2c06d0f8a02a26e7d4f51b9d3986a7a8e60a16b007c1a490b4877734741dd8c9aaa0303bca78c17d04410ede1db94f08fdf11443f74eb19d2638f40978eb0a9ff07c4866449388c6124aa7ec65329a953ee85094bea9f3011405354f78b7e394aa7ac01f003204aa880d05b220136ee6dd8023025553ce1a6842aa9e30564a77c6ff06994f8e13783dd27c64bb2a76c28527ca01ec0ff54eb8412082c5b142238bea05f411154e9a46a2faaa73d23518f1539684894e3817e38eaa70c1b300da0812a09c44d2825537e23090cca9bb05a45e95447879e511aa36cc9b04a2339215dc43705760d641a8946ca9b710bc1b054d98d7e3f5a487c101121d088e0788222a90b10d43a74e5da276397401446838d064402a0fc7111ee11d4615484370ee51d2e21d875086ab40a43a587dd0ee60d54161505da0ba1af4a0f505da90a339241ec20d20da17d441e851b20ba5042a4fc3e327fe487a95ac439293d1fbe1e687ee8db3008400d812a8d171b6434586f0882b105419c92b505f151be5a78d9d02d251ba1cec3d10739535e3888f20a5a3115c96853a188824e82a69c7010ae20d32a68c33b06bd533e00f801101f153262198478a97b173484354838866520aa59c43b269552a61f191cb243d124e2228492a1e717bc87954a38e4e46e2a49c19303cd4cc62349492a25b4cc4a21912ca94311549f0549fa0ee1ffc41dc3e508ed1abe220883a862b0c54357546f8b62079aa36c7f9111e1d2a856c6bf1e3a42b4790545788aa11e2a12c65304d10c067f492531fc10bf6180841105f9506e327869d0c4e1c3aa04c7bb111e4192879d0f320c94fa61f483f3164520ee3da9029209a0d6c81d47ef8fde20ea83cc4410bde1ed48149078a7432b6483d934aa60f11649d052a18e1642ca83cce1720f21d3a91dc0532475494e327870ea3d70a9c3f950f3911a1e0c90f50a1802200640534e5f8bde4be271bc2e905ca012c9294b2d9c6e3cb2561c04b00920dfa50ec887296603ea487c553098e15a2162c43105891aae355855292170e0c0278380910f005c00680fa842f01043ca4089842e08f404441e5889628720bacdb5008a0dfa044cb2d042e05d423283430112110c1fa901f1216527c106910b190610ac983814f07820a9c39385c519ba221c6cd941b0d7e50247978f0b1ea619748e08e4903ca0a54576490b888605d41fa821708ca407c1a18089143a242c87994571b361a4c99186bf121e001c885842b19064c1c8f5814f1eba4f4c0d8864f284928760bf92a126a105d65968d61186e110c0ba8089158651bc6cd86bf143a122c78e93e90da12b0e0448e5f011205d4a3683fb042e51bca2b90a7091642845618b4ea8df02241fd821716023134850848b214d4286096819101163b5ca548e3c82eb05d4596c767143b429c10b417582ea2cb40448a1d19ba366c35f8f2f0da214f48484a1da8da51bc50e4175a142022466081751ad231e421f92270d264e7c6ae50a18886085c236849108e20224a4f92270da2337464983dd1e5e1afc36290a0a93f43cca37cd9b26462f4aa2bd46f19354ff6313869c943b33040968b01189a515ca67490b930a242c9918a1c9ccb0a5c7325307a60e4ff2a42c6c51b2951ce2288472a8df4c8c5bc4ac3a6462b0aa34c6530c9e0e12a2dc62d0c4a1ca23e0c7b10f814c1e32a86cea29b1a14394503f85664d5271dc43f0d7e21e48a0874a965b2cb463c83df15d936d61bf865d04cd33660de81b700512f361b286e580f60c621b2c6e5063d085e10b812d06ca0fd49d9486d8b963c621b2c089025a0d94381c33328dd0d961b28089042e04b422183311d261c0c110909106e61b447768f1d057e3372381c463025a022410b833106ca0fec436812d06622f3409680af1c7a36d43814bcd9d2615545e648559c8e38ec1498e3886cb0224096836506660d94a374703a9462bb21b2c089025a0cc4231821707f6110c0448dd920da40fc381883d0bea0384112817b06ca10ac15b862f0c4a00a4143941110a91c0e231821707f6022409686d1229a3c7471e945719b221b435f8703193540fe231821707f60224096945b1c7a515c66c946902ea21b4991903f193533669838b12979b2f345c580cd19b11abe05d86aea8d32b0c0458b78a8b71e4c020801701ed515e580808b18992f360658bcca8932cd42d88d7aa5a71c7496954458ae21782a08d05b28b54f862188478a56b09b41df4217a7c2085c3b349ff8f821ec40f34217842e0834225846320da345487982a9110e4ad4a0d823b1b1e1b4e225820d0bea489c41e86d313fd4ad68798d15042e118c6cd8c370d7e0aa4443843f08960834081845b256a220c44590230fc252143ef822d05f2) (ReplayFast.packedGroup 6 0x4ea68d093a920814a4e0279292a31718f4272918aab07012c16b813b22611a0e25186828317014c0c544a98a5212a2ac0c4d325154a562729294a7b701c49ed52898c1a4a22abfc6bd05c155f635f86c5154955ee2238220aaf3194c16c8264aaef215414f82991dd555d6229847908160bfaab9c1032add434e22a85fb21a555c621f86bf05c155be2fd85e71c1d3dde2328f76aadb0f64a3950f78c9643daab5c03b0c92096aa63c50f2791467e0378043233d1f263e4927a9cb7531c14a828f1cb555a601b835904b5501e16b9406aacf15d488e55658a221a7a88ec67322393c0e7778f03052238faab1c03f04b550bea179012aac3337caafc6c51b215576aae8e591cea0a3c731555daaba0a6c14a8f7aaabb3e241488fa4a1ef43dc2564c89aaba3222a9ac4432a6a1242aaecaef011a299aaadc5b70c1155660c884591f0d555e2f98228aaab17bc30090952075554e4e391890461554634983dd0e8d4c5621a86bf262a4f82aa7c7811091553623b954ba19e182241dc42f107555263498f2caa8f17e42d58604aa8b10e410d53f784c60994006861b231d0e8602f83a0a4fb00c493e539d88b24fda10bc145042d374601d8dd0a07f10e49ce4121824240fa910c03b244136fe32a8dbea6031134980476d80d21db28f1c07523c5487603a921ca033126480c42e18bce0b829adc07d26b5472e21991ca89a31644268554387024a0c1bf5541887e1d32a9fc43d043947a612491e8a397472c10e524d82f2493268ec1031a3941ee83d932caa7b11547125021a1de385c2139020a1eb115487a553ba65a29ba541ca83149d46fe08191beaa7337fca1344d180fa13427d1c017001a03da742cfa30c0d09c61268427068e09c2740d0b70b3939ee7f58e7b1d023a12a9bc43d043508663da821916e154d62108419070154ce3049531a19e11eaa97c01f002203eaa96c157030944862219120aa5738f478d82991e014e8e10793a2aa5343bc4224fef886608727f5cfeb1fde13647fa4e8189ae3a027f5c4df09ca3faaa93c5e51a15549639b8f1aa49b15c492655238b662e52a90c1b5029d3e66a348f98aa3f4cb452650bba17612c43b7865b0709547632786530701546e59885ad1ae954662d58c34aa2b17944f94f9984ce54527bfcf7f1f320a44734548f8bd2291a1a2c345068e523aa8bc44b28ca0e0c1c08247286554566da86fb0709544e21a93a4a9d7063c7c3546d88b63e1a3f8c46f0fe24332146c68522560a32117c5fb0f0a08ba3f8c46f27b24e4481c946d0fe153a61a194e788d20efa926c345249953562d58b60a96b034c5a853818bf64e041174a8394f64c1c541549985324fa2596cb2d1ddd5256007800d025551be9ec846f23664332a36c6350c561ca29f9c44927e550f62d98bc2a8773d4478382971e5550d63da91eca85717ec8554e738b6e39caa0cc07327b701140554fa3a15e08c27c3c5fb270208c27bcc45528553dde9e987629ce716ac5a24e5786da4f6a72ac3432411394672b8e731caa0a4c14f8e509ce7395c15082971ca1395672a82991eed395e72b8e73051e0a6c7284e739f460a447394e579f0e3de414a8e56a7df06040bc913aa7d316dc2d98ae4a7cf16ac6ba512782f2060409342e58ca6193c89382e705ca0124a4c41af835e16fc2cf5383851e3bb25c1c0cd17054d3698a8478a687179ca4a53378896083497dd06d283210aa976c5fb08aa10d486952538b662a82896c435228d4136123824d2099430e2db8ad4a16b1c14851c43527ce5252830c6970e8d03ae0758e12a09b18d4311943a9fd3408c3fe90c29c4340a49964d958896083431693dd27f135a62db8b309a3b116c9d5491992664cb448c4d0f88ae4bb2672c5fb08aa4e0a653c5db0aa530fe1c186f913fd2f6e4178608971716dc3a244eb8b6a023427549ff8cba50d22c0c5f90b01258e00b93ee8fe306bca4687e58c6618a43944417a3da41849f043bb88ce387a180c11921710bee06986c122590aee853818d0daa4134a8782bb1a9a31b46788c1508b60c0465a82fb17564cd469f905d087e4cdc9a5430188c6388217dd50f182a429c678843d08b631b40c686d526990aee853904d08c60bec15d94b506024cd4851832b0da21c44a828d0e8603118c8268e21214e4134a8782fb05760c043f290a708c6063436a82fb05764134a8794eb06020eec22d89630c3e52d420b87f11982494c385826f1f5d258ea5a94d50fe3105c97d8cc0882f10ec154841729cd1f06200849086032fac5bc8c79189a3fa462f42bba14e063436f904d08c61d7c15d820d088e428c95b849106560e9c85a842b24260adc110800f03110aee82684631c42429c0c686df0dc24134a8784630ebe1c8417d82bb07d20bec853818d0dbe1b84826950f08c61d7c39082bb0f821a4c1fc83008fcb48d465347c1a46a4d0c5c543bba9d22ff215dd4eb21b62fac4b1896116f2313462f8c9708b618dc21c82a907760fe415d43bb97d64fa44ff8aec85f7429c82684631a3a0bec5ed933521463654195843b28da339482e82a905861f7c445870b234d0bee8538d1d031a4134a878c3f08b6326c231875f0e2e1b543e08d6907760f3c19d92ed0fe21f9417d8ce51c43111471047c1a14e3474826950f187e116c64d90db07d21f0495b84450e1617bc67282a90ab2)))) (q (q (q (ReplayFast.packedGroup 6 0xd324c9c94726ee256a4c7c0270c661ab4839834c9237246c4c784630d5e11340d7899301d2157419582210b9607ec293499392361abcad5820d20b6264c4cdc9050ad1264ead5857f8c5e1884366857f1ed1263e48d86af141a06bc2d386e71335239e25688e6927b0cac469491b835e567448d4933886656d248dc6d5035e56e42568a0d0b4e1824424878120d2239a469c44525ad230e31486210946128434d93ae915b1a749dd42fb887a0bea2bfc9e3142515f619288d28a4f111c24641af916606bc2938555035d149ead58a00835f15342938567141a22cc85c857d125a16ac0d7457d8dce159c50695150a4e42e42be88b30bf6116c2bf86071086408c11981030b5622b22bfc6e7217215f422d8567141a17ec25184a70b3e063c742457d8ace283425184a7123616ac2db89a11186369c2cf898f031e27ca293c567141a545437388b30daa128c2508de71bca3d1479d905b0a9a42e475c8f5b0ea6286c7ac852713f2264a293c567141a182442487811086408c2bf8943126624f42fc857d2436149c377457f8ace283445985fb08b6040c118857f115b279c2ae88aca9931154a6455bf886a4d2a812d53d204a4e9245bc4ad116d56f6ab888eaa1a717a486955bb8bce4bb2869c43321a556e62568910ab6f20b442450cfa19e11daa1ad435108956d622984789b4f128c2538da6ab670f6423d4da7836a369aad8c5c51eb5238e25688e2a5b34b644224bdb97b62232ad7c5e9112156b63019097207d56ae10685f520b542be857955aab531c2c80653d187ca1c2c21a908725f2223c20793d0ab4b009c00a844d2b49569e3858f20ab4b03a40c48220ab3709bc78555738c52188400e801526a61234144832b0d3a099c7285047a08e4e92982d3050e8d123e1fa848eaa97110c87b4881804e00741d88880a6e311bc9c853198bea4dc2338c4d91c8d0a063388280a20f10d498c49d9814a081a4cdc99b13b2552c86b50f786860fd41c150e586860fd422e83bea13f425c304508b8d262e2a484c8b71212064c471507b9c9e0a447884fed9c323c0a47cc4ad11f1262625284a713111abe10686ae9d070c948454a01895a23f24c4c20f0bc125de4bb8a010d8a26224bbc6bd0d7e25da70ec3fb2241234e22f910691673fb425184a1116638744698e830b6628327f6ce83094612847a784d51e853fae2f986149d073a0c4598f509d073a0c26b84a11e753a0e2518f449cfb3fac26e84e709c63fb26e5c4d509b639f26dcc03f21ed286e25184a70b39281e2708e8293e717ec22c8e8492bf0cac2464905942627e4256862f0c4224142fa86cd13e61af42868f5d0d26257a4fcca130c5e188446e85f50d9a178c2b384a3094e27e450695a30b5645442cf81af0ea6063c11781010eb927e67a989e38d7a27ca46ec4ad1209159e2568567094a129c48285f30bc11abe2f9905a8acf083448244ad894612842b384ad0d5e56746e546af8d5e234e25284a7115f18442f046afab36128c7a784d52b3a3d6a256c56709a6128c25088b3095a3ce479e84df09b6390479d8a0d0c122114814903b0d5e07f439c8f268d5f128400e80150152052c78a44ad8ace22cc269801d11a6136426a84d71ea2391c4f18f2d095a02fc0a38e1723461ed43dd8ecb108a223c304903b06b622ba256c56711a6135c45984d309aa3d4426c8e4713c63cb400e80151d3a00e44fc88dd234643940548ecb1dc207440a884ad108a182450644ad8d5e427c25648dd8ace22cc46984d709b2237472349fb8ab227ea256d0292076191c25649f98c5e188429285290d9a3d724f1c01d002a07f405488dd82963c6a469c5671166134c251801d002a3d1c27284e11c863d144698f2903fa02a40a58f1691a71884319870d0ace128c4598f470e723d2a459c4d30c52188434d48aba0f647b23b9c243048a1dca451c45b2ae522562f787fb2785159e44a8a0d13c6159c4f1856113e622ac9d08a129133110c1a183f521dd06be25184a71272281c0d788d8912b22544f9855513c522564518895108a1ed48148e170a524f0a44ac9e30bde182430385fb0bf2157425184a7116622540d788992742250a44ac8d3274216dc44a48d38b6e2372459ca1b274222b2451c9e31166157445148b3ab3628344f185ef1c2e1edc3da882d108a181c2e7852d0aaa234a451d59b141a278c4fc8555114622cc22085ef2afe4d2c35e85cf0ff527e605f8db9019a27e26dcc9e30c5e18846dc49f993c61554acd95a5042a17da469c4a3094e182430392dd0b6e17ec4fc88d3035e24caad2c4a5094215044f9559bab3612843088ddf20b526de0b089c6915f22bc04489b6ab4716ac50348d98b6e2362ad0c5fb060224b2acfc70502c2048aacec6131bf2183482d5461a8c24f0aacdc4a11e85474e1d491d2ab3305a45ba51af80e246baacac05b2b29565e31f8698ab2b00c40ec829b012d445605a812f222952fe0f894beab2710fc35f85e70e9d564602391608953190c254558f8d2e1a445f645778aee3b742bd8f4c8aef15e42bb8ee6a1f7054487d4d8b8a1619444264c879b16326c3488c869b171a4c34b8d8aab1b141c945505f8882417c9e14dc580de37128c9d19324c913e627c814b283112a601c84a8ab17017c01781df012d49fe027927eab13143c0fc9587829602baac2c7d50501) (ReplayFast.packedGroup 6 0x369e81780152199368e1f8843520493396945854099b31b8436f8636996f028c04f802895c702dc024801495c340bc20c822694374ffc9be4a1383a61fc2506d56f080e0b82500c43528ad27e64e38e271c2d27b6340830b23a60a1a4f4c63d0cca1ba42949088827b04f489849e79caa1ca200ac0152061278e00a8f76939b0054a8b49bd802a4fca138c01504e1268600a9464933700549f74993802a449a4c7c01525f5262600a933692fb0054a194977802a33624b9c0151cb9259e00a91e692b70054a2a46d3802a1b4a49cc015291924b600a9476925300546d14127802a049a492c0152275047600a811c856b005415a4909802a4f4a482c015222d23e600a900091cf00549cd48e3802a461a46cc0152559233600a91e29177005490e48b7802a449231bc0150c6d00a600a802890cf19a402e829b0062219c13f88b707be025a45bc63f245a1e22433c05d0c7e0a6c01887d10fa6424c3c5825907d6025a41cc4e51071203640692a28b1b07d428093bf0b8e14cc298858c8fe300c402d80968fcb22343c1903e8d5f1abc65786bd196d1abe36286bf1a8118ce35f89e88c5301c48d845678c26172a268c14522e9129e34384d0883b109c20e837e894b005407291da8947128c57183e515c1128e1f583f118c90e6eacc8c68835f546ca244141802a196488b40238022219a00ec5e90866434200ac01d0ace00540d78767028100762538567141a0e6c0d784a3094a0074011937f19c9008e0118da7094e159c5068629073624941ec9532894f18a449c8567141a568c2b38a0d0bf6169c1cd84a3094e167c0c7860b2046210c2b38a0d0bce181a317c4332ad918a63f880228aff045c9c9439b8c52159c00a95ab0ece15fa011c023073518a600a88f88047236400a86290c12210c81185ff004624a42fd88cd21b226f423481af0ece1d82314c5ff0046182442788071c5656ec45d462187e254c4aad44ada40e21121cdc5671419008e0d7802301fd08be14d8dac82831d843ad84690fc9009e234876080471d9c00ac01d002a009a00ec5670bce283200ac46302820074195862f0c52188400a802320e61a7413490eb11ce03a499a86cd05cd009e2318027073608bc471439b82820074195862f0c4203a499a85272b4a55ec36693d4845f159c5068463004e06bc45b85b72ab224b4080822f0ec61c9c357422f845e12b44844027aa1e00762b381af12b6007407f899b1311007600e8141203a0e6a00ec5670282009c00e901d035e15a40c68905131100760138633035e050448c90c7041a1114314801d23720c4c8c7402792b642e42b38a0d004e22dc2db81010c1221243cc81350116239a4adc141035e18cc86389191d5a46348dc494b8e2e183a440c45d1101251e1fa90c4928716dc250460f88c61d8a013c943004705040d786290046117c19282ad0c1e5032011c027003a005401191e892871fc40d78141123218ce31786290c4218cc6dd892d835e4e9a48cc45f064a420a488cf0f1ed60bdc75f48f381d20b8a475c19113e51abe25688f282831abc0a08567141a22dc25688eb122222ceac988ad911a20bcaad488187ea49e2357d5ab0d5e159c2b4802312ee188431786cf088e500c4828f688d5f1abc99a855d12311abe44088ad2402128c0d793352af61abc3ae48ad9102118c293820d028206bc3178629004e007400a80230312407c8c8918f11660ada440c1410ace06bc49684610a4e26249ec85f5219a15a444088ac925b25f42b38a0d0bce24b430385fb127124b642290292b26284a48cc567035e128c2b4814302922462456c6290c42007400a80a71159246e83d8efe922b3a6477982bf1e9123f61fd937a828305042b38a0d0fe2245410688fd2a0656ac4cd905a91fb159c50681410fe2245447e86290c421a7400a802307f246e43f295ab01f615a4abd85bf03ee4eea48ac8e32b7217ec25695bc91fb18a4310869d002a099c0a081af0c5e009c00e863300460cc48f487f11b7643ac331894a8fe306bc00a87f0912f179c84385ab0ef90e6e25688968283050447e848b09061224011862f06520adc0a58567141a0c04ab98967128e252c48a88e70552082c22d843f2b260834441839b085524663ae908e8283050447ec1af031922ce08d831c828315742b38a0d028222cc4b995a12ae227b20a0c567141a169c0a089732b4227b434fc5e7090f1df4ac941418c4218a434f8141266a56e447386951e3505062b38a0d2a2a25dca878141111622343c0882f0c0e17ec4a189150d2a1bca0a0cdd90ace543c50685a70c4218a434f89190bf6264c00a862104ce06bc31784a3004e007425286330046118c83985530282046c15b91e91ca20fe424394f291bb07f40f885a2918716dc302489d888e1ab2357c015004604f407d460f87f23ab2247c443091d128684f903e835f23740d7889d123656ac4bb8f68835f2274357891b035e128430787668943416c6f58977041a26242508613141a230c47e489d9236227247ec9cd11fa434c496489d8c5e188436746af8d5e2372250c015094a128401185410ac603da357c447041a118c48d81af0c5e18a43108027003a005401186e72b560adc21582670d3a47a4357855d0a1e0cc46d98947113a256c9b3894a8d5f1abc2238463004e18cc2b485cb0b86263c6d3814926a2)) (q (ReplayFast.packedGroup 6 0x254e2f3934311d34254aa346d98db225b21ebc8e90db20f5c4a94d9f8bf64362538d33b08ed1d0e2d8871d0e85232610788c8942b119c124824d038237c24fad02926d1248e22a84511245269e2fd85b711ab179c30248c988de41b21f0c8d507c226c21a5c34b119123a64b788bf07ae25b2464c9a713760f8c46448df887e55fa45ec4631179234638589a691971c2c48f48bd8c4618d478b84430e1e087c79048558c56188c34e46d98d7e2722319cf851f3e0a4473744058e1626e21f0c16912010f06abb88551e120a4477b43598c56188c12482471dfe3c4414982911ec6559472743579dfe3cdc1ab8358877f1afc474439d8a92168a1acc35902450d2e1a583d1079a232a1a5c8c707ae26aa196c7fd0b9a479218dc3331e41087e38589b0835b1c2c46340c9819204b412480130036091c01081ad128a087c1e5831b01ee3a3c748917f052238cc90e80a6863704b406481ad043e2514009824b003600841c5834b1e2a0cb4232921d1312101210fc945002600841ce80f7043e3c4c1a5926c843f004c01080f701f62514124801b048e38641a5879312de489c1f0896a835b0324125824d0c6606b46d7821f12a21174215844311bd087e06481ad025a11c419b8e92835b18cc18d812d0c56188c12480130496006c31a824d048e008407b820d035a3bbc789834b065a119415a83c11312087c4a68ec506ba23420d6c12d0026008407b820d0c660c6c31586230496006c31a824d048e0d2c4a889f51dda0efc0d686d908ca0ad44c4821f129a0d5c76141ad8026092c00d802108ce06b44c488bd07c6253236cc949025a1b621dfc12d049209341df913908ce252436cc6d9206a244a4fac013004203dc1a58951065a08344fa844b07ca25324fac46520d918ce18d80c9025a004c010839d01ee08343198a71066d18ce8f48f12873b09241238e8f1d220a3c74a431b819204b41c586331b5e0c6c78a922b066d0c6e18d894908ca03241e589f507ea0e744a849f5819218cc46fc94d0c4618d4387870b1d4118ce0968623002618d401080f7069618cc22588df129a1c3c48ac70b066e3c8246fc12d0026008407b834b07160cdc78a4633825a004c01080f70696083431586230c6a09341c588df1e2a18cc19648df841a0c6c31586230c6a09344a4863388ca0ad21a5c20d14e10c6e064812d0026092c126802105de0c6c07b820d06961174223842a869704b4009802101920bbc18d80f7041a0aa41e5824b049a0e2c1968f151bae25442188453211a1ff43f99209048e3bb410f844b1d860d4c4a6431b9b5e3a4c915832c819304b4123834b0c66033c06488b51c262524223844b065a25444a68dd308a63f5a064c4650c66033c064834b0492092c85386e729460c8c18d810111be122470948df847a032c06780250c6a367c4fa88df122a24c24fac8ff0bf617f450a855713e9367e012863511ea274448ac20d0bea50a247fcf7908f5234689f8f3281930324319c34b128903261e5834b049209341c58d9f1e060f041df91e7048e032405f812d0026006c46880a92366245447f82bf1c72254c046863292a71afc46d48ff8c5609241238ef91e16392488887d1212649ec7b2915b1eba137c4a948d18496093412388ff11a210aa6e9c2bf1dd923fe6e982bf1bd5234606580cf0aaa23fc468844b088e26bc1f189d0a3cf18c431186ce9e2f37648364f03819e0d2c20c8e13817e22d470989589b3f367c06589009dd7092412694e69b3f02fc10683cb0492093406780250c6a27bc2fa822708320efc0da942886973bac1a54a7188ba111c836434b825a0e2c78b89790c62188c123834b1dde0afc3678f2e869704b490380cf025a004c00d80a714e2101422e84850696022c6cf906c869702fc1a5909111a129c606580bf1e060fd453891e711e948ae22e848520d94876096920787f20cda8bfc12d07163c5e7898f1584923c041238eed049243ac009801b052238f4919917f0156029c91592291dae3c6426981f71e2e3c5403385791d86192c80c51e98492091c9c18f009dd704b4009801b048e092470c80ab23d23bac14b85111ded47a6009801b048e092470c80ab051e0a742888f0894e311c4781812d0026006c0538a70a3cf04b400d844b26a226945384f03817e092412380810116386478183f7069622fc2258227019e17d44684a71866e38f245ac945019623921cec0210036004c1258989025a03dc12482471d2a3a3c74883f7014e38cc1488945280223921a5c8b5019622fa18fc33b0739050623282ad063e0834226842b06920d2c0a080df01de00a2482d57d14e21af453b4319863e241418c51e3a34224628edc1350f36181a73ccdcb1cf103e600b800d01f146369e082308b6b17ec2f485b52b59461e1a183f7070544ee79a8f2b0e623cb2898d34f109d449e0c985ad1f0d449608c8238846f11ac08b8236a22f1b147794da788d6369a86ac103031e08b2863d34f111d427e37390c6a11317942db90d4a107172c7ad4e219c42211283dc79b026941ae2d68604a0b7042c00a5001888e17cc95c9001044940c6391871f0c6d4006a6f8ae3241d3dde2fd91be9e93032c993938c9de710d49a64e8588c220f20a0c2ad063241ac0a082e29cbb1d94231875e9ca3543c6104e2b82c21ed44e34e27a046182a6d6d5b70a55) (ReplayFast.packedGroup 6 0x26d69358f5893633c8c09f8e4d052200c4328800d00ea01e47738f4d1c464a9c7ac49afa40a3d324d5cdd11edd04fe036813f245126668b189958e723dba4c5c4f30155130e2a58f4c86f715247b5437389863d9a1b5c37313163dbc8e492cd06f60dac79a8175131b0a84726498b8cca18f424c8707104e09048c98f0e86e74a7c95f8f6f06e61ce479a49879e6a143c4c0c73d1eb10dc6038804524d10c267ac8df50e7a1cdc7b98f351ede125477e82931e1e0dc424583091d7e47e47b58f411eb2134c7a6866f02962064943909b21260ae440488d11da20d3c88f4309827e0c2419a49758e7a1cdc7b98f351ede122c24a83371dfa0ae48f949618e7a3cd24a7c07500f215da43bc5e70e1621dc843494d8066138c8db494789c64aa249fc011001a072a49ac6130a1a172233ac675279d24c621f93fb0e9d0cb622a93e1065a4c52496c4330ffa1ffc81187b50c16075c10d49299c624c02491c4dd1b9519263249568923f17ec95748ff80863712479c45d128d2396289862891b707bc94948d18c96558a1aec35d2ad51476364851c918f0904899439388ae0e4a1d1c4650745105622b93e2881f103c20a48c1841e504245fc963143921fe236887e868b10a41a247ef885e1fba45ec3df25a522e621f945c85e7115c1794759849a24b22b2c46912510e46818875e861f433482d90b8838f433c302413b84960934231842a825711344794025886a435c3ff902926963c946fc847105de18ac3118635049a0c3c115812b02763db42a68ec1004a0c44199901d137a071a012c4352696004c00d8025004256ec2af89fa825708ac79282491e220bbc00d802105ee3b040a1812a861f3c9423882ef126a0c0419a42f1849637e4126842b048e111c22188bd11da262c2428356838b11b44cc413b82763db40e284831179071609d82491e1a106400d802508da11bc23487551ed60bc41878391072e3cc477281c503de08942f98766861f04ec22784191376272421a84791e3e1ffc814934b137e4074075833285e304ec234846d0ece092478681ad132226ec137895082771d5c792830f08c60cbc18787591ee611a42378463048e113c20c824b0aca0bac19a82471dfe09247888df7028a04ec7278ec105220bc22b2c3590c62188c3668f7304923c446fb83350aca25444a7891305e20e4445c42f192a225244a782f1072a10d487c90d6917311ec3fe902311fe08b42fd839713890f361e6833b29b522d68338f0e8f0b17ec3c28f76916311b421548a1886650ba44fc43128f1226ea3d94749127444c2f047299eee040c959470d8c56120c20c86230492092c12383270e1a0bac074814501da1ca423787b90d3a0f02394c1ad0c56188c124899112a2277c4e8846913761a7413786bd0d263eaa386c46f0906157c0a587290e1a1ee64a8891311ca434c4b047298c62188c80e86cc8e1b18ac124824710960f02202c4410bce50bc1ae90a287c3071c4d543d789163c421c2c3fb20990d2e2d48e2c838f26c40d689011412087c1f285e9086641946d78a71111a24d4228882f1382551c50a8a02835b06b40e3834b0c46004c0128635048e0614a18434b835a0f8448041c7835a24041f081ad1202188c00980250c6a093412381850e1a0e1c1e58449141e3a3c4bc41ad835a071c480834b07ee0e141e584330c4618d438685ef08ee1ffc3da821b02c238e44bc88ab0f7227bc2b288a6870b113c9c8892286970f2c10f843314e2113c22a93911269071e0d681c70b7a188c31a870f0c561a7435241c7849206b482684192a424e444918901048e17bc21984791c32428a0d6c1ad038e2402188c9951262040c45041c7838e0c441a5838508aa11441eb93fb27850f5e35f86d92072245a1c2c5ef20be4c5435e855712e90d2e18881c70bde10cc50b8987143622c4180893f08aa17f48c68a7120be063c0cf84051ba61b62188ca0f038e0c4482f86bd0aae27ba188c455062237c4491431188a61144227862b0c4618d4126820f207242e44de8729131a1c3c46893d906223c820e3c3cb0bde0fbc1f281c7069625244b284532629071e0e3834b928a25342248e12838f17bc0e389652646226a0e3d2cf1226259422a9314835b24042f781c711920d2c0d683e5118e112445f88db1c664c8c2298893259e23020d6c34b1202071c46485ef070a06b422488bf0602286c4494385a7f640ea1a5c901038e2324879834b089226e41c28301113d0e1687993a10aae26ba1a5c901038e0fc4238830108f61ffc3da8e17066e18ac31182490026006c123869d014e36cc45a889a838f009400d81c708e20e141eb83cb1dd60d2a1ebc5ef08660f5c447874d119606b422a9025295226d21ebc433100e1eec9d289c7117205a448f438587ae271c0b083850e0a40ec447880708f6009400d81c70bde09241e594e91c26248c22483f11c650f5e012801b038e11c412487bb111e4f0c9ff83cb29d2384c22483d6870b091c1c28e390796260422a893f122e3a3e9fd9052930317bc2198e3308ee1ffc8148981204a24fc98a8916930326048298a1687c3087c1f081229c73093412391aa9c6722fc98a88da9c57176430a4e198e0a1ffc71583849c27093412383812b3e0dfa6f8d0391269375ea9895469ba709241fb814f083241326d7c5e712db10d41f29047210d))) (q (q (ReplayFast.packedGroup 6 0x3de00087870f9e465439c8ee71ede054c6ff826b203a062a016c02d09a64a3c048c5011eb101e6791800100a237d403c82a1053e3cd49348efc80f301e48cb8f6a80f301e47a6866700d2134c00080511bea02447ac873d1e6a49a477e80f71d46047477381db237a44243f8411d84920004028815321620eb414282ef023a445475f40f781223d640008537015b37fc28340918a0201a203cc4ed00d300049418f6f0e723cd400092831ede01a40fd87371eb101a6000876f1bea01a42988533213101a602890c10ede06141b785370a66089a029d5871e4500ee32f927e800301e47b080011e6a024401d829d00a500ee0008f3500f23d844ca809100763d340008f3500d201e47b08ed122c6393494584df2b164f3477e409180763d340008f3500d201e47b08ed109a6142472682a100be075a01dc06909de00ec029d28b1df900ee03480011e6a01e47b0803b1332393201dc03b00023cd403c8f6100a63c3c1be886680a7000479a8ed100f23d8487087cb0f160a7403484ef1bea412c8208ee70b12024409685432512381c2b4403b80023cd40348f2300f23d847688df50cce19a43328f4d1e1e3dac277923d209641048fc830b1dfa3b9c2ba8e4d214a438402d81d302a20e2c6d540019e4601e47b080010cce12547a6400180d23c8c03c8f611da237d407b8f0f015a3934000802f1dfa014c32f9267247a49a491b82671e9a01dc03d8ea30592137c75f8ee713da04bc0e984f0800301a407b8f0f015a393403c8f61053e000475182690a0200ea134c0791ec201a40568e4d053e3b441d587ab212614dc6e893bf1edd00ee79180f71e1e01a40568e4d04d2465c7b580791ec20a7c0008ea30a7e3d9c35386e90c7e3b4401d823f12aa565c42c909310a6374412c86f51ede0d3c89e426980f23d8414f8ed100d201fc03d8f4d1dce137c50987890a02424c81b89aa815b011c28481fd24b5000679180f71e1e01a476880ad1ede458c726826909a20002134c0791ec23b441d587ab21260dca056cf2301ee3c3c03480791ec23b446e887c70f5202b413483ab89a6137c7a691bb234241048aa8ee6815b3b446e887cb0f1608fc07b8f0f1e4602b47268001942600047b98ee703a2122c8e340f780f23d84768824101ee3bf41498579015a39341d5804d1d4616347b78dd10f8e1f2c3c591c51d7e4814261458d87560134751824101ee3bf403c8f61052615e40568e4d00d23b446fa84d11426163477344d180f23d84768803b0f12424c0438257057245ac7b343ab848203dc77e80791ec20a4c2bc80ad1c9a01a41d58f6f0cb64a421d5c05d00f23d841498ed100d237443e38501075626ba056ced1007601a479180470a12458c8ee81fd22ba02b426889551ede3afc77380571d46374405a90fa8af303dc77e80691e460df4134c2691c990df626980791ec20a4c136805d09be3d341d5804d0a923a8c1b987c70f9e0df413e437380d2095c1b943ab9b4a3d9c1d582bf244a3a8a1d5c0791ec20a4c768803b04da021c3e387cf04fa15241bec54b122103deac080f684d3134c0b640f78cbe01a403c8f6101ee0a648828e4c81ef3c8c029865f04ce37d4134926308fe38247b392371d464a347b7806900f23d8476880f71c9a14240b6c1fd2b0d03de31d8f7301ee00043c5885b0d321ba43ab8f6a81ef07440e9840307563b9a034c0791ec23d641be8f3502da01e47b08f2301ee3d341be8f35092a3d640348e4d1da200bc6f9863f053e15e4787805d23f648843c48787031e424c3e7820104b209fc1a7838b07fe122c7b9457980f23d840348e4d053e03dc7a6837d1e6a3b447ac81e109ce46ec10084ed15c9125633486651e1e3dac03f919686fb01e44c08f6081ef3b447ac80691c9a01e47b084e700be03dc79a82a103af1dacac540f780f23d847688f5900d2393479180f702db3bf4029928d0a0d03de1e5805f0cce12ec0f084e7005e37cc31f829f012e1e243c38f73212643b4245825906fa46f41a7857724423c3c1d683fc80d33d6479180791ec23b4402384951dfa18fc43787131e9a199c39e8f351ee6253c2458819103a20843cf90930f5a1f544b080691dce07c48e384031e1e0e2c149911080d300ec11f815100d2075c2bc91b50eda0e2c059840307fa02941a7825b02da0ae4061821501ee3a8a4b0cf5900f23d8439b95911edd253e03c8f610cce011c8de8ee70a0a4922389cf5900f21c4c7b0486f808e3c8c03c8f6109a6136c7a68073029602aa24ac0791ec23d644b084950a0d21367f38f0e8e274784283c7371edd01e6791926b00f113c692e8f6a80f301e475f86511da23d642788e4d2206011c285884d1e9a3dac24d80650cd621bc6fd814b1d463c3c0558035016a09040378ee70aee054491744f19eb201e476881e11d7e19444378503109a1c4c7518f6b1e9a137492f40799da213c4006807500da01e403b8ee71c9a3d3478781d3005e26c477e8f23248e50942838f59129e13744df91092239141e28386a289e326e477e84f12b1a3d62278cdf513723bf42788f4d247e3c3c0298ed11376393401781e109ba3c8c923942524e226fe02e8df5251e024c79a812d24c2498a278c4f1251526ee285928a93733b444dc8f0f22e23c8a4dcc4c31e4604fc726803b137226ec26e89b493770a448bc49b983c2) (ReplayFast.packedGroup 6 0x10c8cf802902ae168203ac21724ca048418382ef23420e2c34382ed1d7e41042ba80710492000c7b086290b223b44773815100c201d479a93a903aa0d240d180290f56011484990e11df901d610b8ea3016a00047a08039093237d41b891751dfa04b411f8108807b05b47ac403b80763bf401e8f6700d3370c791403d80763bf402280031ec200047a08f2309f2052cac38f4d015600f484d84a91d460b5c4438fa3244e098a01ec06b1032470a01dc0031ec219a40008f41052600ec7a680ad10b2477c01e8f670dd20dea01ec0031ec20a4c791803b1e9a01cc01e86b300d23d6439e8f351ee6122c63e847b086a4122034c0031ec20a4c791803b1e9a01cc01e8f6f23623b44031c06302da3cd2031c0031ec200047a090e10f96204c6df403d80023d040018f610e6e37247ac91b11da100ee0358f2300023d040018f610296470c01f82931032208484987d5010e473c15c920a805b45bc7b540038006371c726400380023d0400184e31369000e0168f0f00023d044da800300763b4401e92a51df900f602e864b0522203201dc003136a00ec79a802d1e1e4a0477e919d007a48347b3403d852200047a0864b00ba00cc7b79185129a47cc40a81d103b60afc3bd8ee71d4609640a9804923ad000e4da803b1e6a00b4787805d00023d040018f671e4600f403192810c46193c77e8f6f052246144a691f31016076c15f87cf1dce3a8c571807880c73dac0018f670d4e00047a08643005a3c3c33689b500763cd402e8033048212646f9803d25023bf414880631ede46144a691f3101620540ed87cf10a21dec13e827f0dee096417a87510fda0c7a031c03b1e6a00f49fe8098807b00b478789b500023d040018f670c863b44951880b21da017440682911dfa501c751803303c220543c68093025e03dc75f4003936a00ec79a802d1e1e01740008f41006600f41488efd1e464a0404d957905b23b44751834f06ea07847b79167102220543d1878d0006024c065812d15fa0fec19b403d936a00ec79a802d1e1e01740008f41007a3bf49408ed1101a191c7b783752af23c8a01ec02d1e1e3dac33689b500763cd402e80011e8200cc6fa864b1e462034768803d1d46018c75f854b060a050c7a68e231dce07bc03482b92486439a034c07506620cdc177830d090a09f421587d3074a207cab3403d85be012493681490a7a0cc409e845f281603ea01dc02d1e1e01740008f4100660a5401e803b0fa61e2c40f928f012e3d640ec8ee709f602ca01ec03d1dfa00047a084d309b23d3433c93ce807700ec7a6802d1e1e0a5402e80690a9201e2034c4c3007700f477e8247005a3c3c14a805d00023d040198841239e444477382ef071601a4410878d251e00ec04b80951eb23b440e8812d009e054c08e89251cc1047601e8efd005a3c3c14a805d00f2143433a4069805a213201ec03d00d21e24056d09b015903de2a580b39fce3d32056c0011bfa3d0203ccf0f1ed624449394069805a3c3c0008f41007a0a54019928f2b2a3d6477384fb1e9a00b478780011e82192c286924304b249ec1a790811edd00f60168f0f052a01740008f410066134c26c84e31e9a3d6433c84fb0a963b9c8ad838f1ede49ec3e387cf04f21524488403b89b2562a016c0011e8200b47688dc71c9a00f477e8f2322e23afc02c803b1e6a49d4117403b807a3bf401d8dc71c9a00b4768917d00d2485477388111ede05443d18e04807b3c8c01e8dc71c9a45c4a038ebf025e3a8a01ec03b1b8e39340008f41005a3b4401e8f2322e23afc02c80790f12426c0344079a4ea024a01dcdc71c9a00b476881df03a63cd48be8ee6805b00b433d80011e8201e472686a30a1a13dc7ac8f4d0aee017c8be94391e6a00ec4a390c91edd0246aca829b0f9101e6016857511ca14448fb8f59233e15da016c02d25023bf403c8e4d0a2246ba03cc0011e8200fc8be8ee700b601a440a878d24d63d6427181db012604b47918f73091646e419a406980023d0493592151eb246147b7402d8d4600b427b8f4c807737d414d8efd1e46013c9239425060e0da4827402d805a393402f84d31e6a00047a0850d1eb212fc40c882121361e348c2927d1ede4a7c77e402d849201c402190cb05de00b48cf815311fe134c27f8029025a04347a680b31d7e01948cd84be805b01c4865867b2962119492883c30a22010c12480710cf652c41a48029084e432c2328df50f2a238c0874001805a39340348f6100021a847874001800201a47b0917b1eb200b4726850b00763d34136806b0ce6467c77385771e4604fc6c589112b0e07dc2628f3510420e3cac24069805a39342828068807700b4726910309e601a47b0402d800200b47b0865100a2140c25b402d800201a4048806909a6000428085370a6a3d647518f67005a3bf414f926f03a2076c07b8ee6805b14cc29b80690a0212bc0168f0f01020004028807924fe006403d82051fa60612016c06909a600043348299005a00ec3c48787212643b4056850109da14dc29a8f591e9a3a8c7b391bd04ae3b9c46d8efc815b01a400080919bfe3dbc39b80908077017414c806909a6000401d8efd0062025c0e885011eb2076c77380ad01ef054c02885370a663f4c86e403b805a00ec000402d80d2134c0008f3510ce3c8c77e80f7005a3a8c16b826b1329)) (q (ReplayFast.packedGroup 6 0xc04049809680c7046c031409b8c62188c3664097812e254204cc96512b21b044a24097835a1ee2049c0930296004a049c249048e21541e0407f9cb63e9c7c682911ced01e67b182931e2101de1478fac80eb3f847d382931f1901a621f932d0d8a4b7a031c249049611b442b405b8d7e40b2029c20d089a41b201cc5fb28f10086995847a8037112472a4013941e004c00d8053004206b43b3402180a62752009c01300a6229c318862b0c4618d4106844d203a1b3401089d10d7a41b4464846d124e36ec4c881031d79008600986230c6240743668039017e113410688a7004210d4464906d089e11e43ff880320521e649a5831102650086009844d041a016a00dc01300a6229c00d8021035a23d49d0855713a10086a83835912a20d641238eff1bf20924788862b0c4618d41268901004a071483682db137a0b7475283e11ed2095c1ab84050f8e0f2c22887cf08f609ec40186690cda4bc200dc053002618c4311820d089a4074366801b004a0714836401ba7d62742009c9790c46014c031863504960084199846d0036004c4c4870f0d7e18c4367821f1ec9018e0298333114e018c0d6806880c7018c034c96f264623d2031c90126462614869806880a7014c22284470886122424286230c621b3c1238f690d7e0efc1ab896a80a704ec03190e3041e244c3158623049218d41238dcd00a61a74465870f1ebd01a611e891680c7188c3188063064a1b3c23188a7019241b46fc8deb09161afc36c8ddb07ba2512031c22b08c6229c318862b0c4618d46dd8063020636dc83640638c62188c124824b048e0bc424580631346179c2fd86072ae22114424896920521e644a48fed010204dc05f82eb0d661b349e1901d11d9018e3b282f080bb1d9c7b4405b8c56188c31a824d08da0ad202ccdeb0275014e12480130036091c09d8385014e368201ec3e91f1500ee1f291068073092c123844d05d500ce2f38ef2805b10d42f385b7228d003e8d08e8080070ee41d9842a800300047a080031ec2003c26984d709ca13847a68e4d1eb200b4791807509f222d2016c0031ec200047a0800f09ca393426b8f4d005a3bf427c8f22805b00b479a800f09a600047a080031ec2135c7a6807909c23d642728e4d006607cc0fc8ee71da243843e387cf24aa3c3c03a8f22806700b479a800f09a600047a080031ec2135c7a6807909ca393403984e11eb23c8c03a814b1e1e468c0548ed1002243843e387cf24aa3b9c2c8854b20dd00b60018f6100023d0400784e51c9a13847ac84d303fa014a007c02d1c9a00047a080031ec2003c02e8788801f00b4726800f0072000c7b080011e8200cc27a854b098e13247ac8ebf00b212ac94a8ed103a2076c82a8ee6806700e42ae8f2300023d040168e4d0066003c0018f611e9a017c33391c31032208440f909b21261f5442d8da923be00f475f91c51d46018c01d805b0d82021c77e82d70661016e01c85551e4600b402d8e4c80c7000c7b08f4d0cce003c0008f41005a393402f91c3103e216c8ef8819212600e42aa8062807b00b472680390aaa424c00780031ec200047a091df1e4615347b586e900b500b6791800f0072000c7b080011e82143c0a589751eb1003e0168f67001e00f4726400f80d23c3c0018f611bea0a8414f8f231e6a003c77e403d8072000c7b08001007a3c8a034c0031ec20a641498e4d00d23bf2016cf23007200040018f61005a3c3c14c8076805b00e400080031ec200b477e829f00ef393401ec50f061100b601c807700023d040018f610c7a37d401691971ed6199437486a706e249a4726804b1d4612a4294880b101e204c876886110be1b1c15c836b007901de0018f611e6a261c4c6402d80063d840008f411bea005c006807700e201fc75f8e4d1e9a0a8479a926701260b5c1648ea313da00b42544093a4ce098c13383630c3618746418287056e474a007c65905b23824132800f001a0db41b1828b1906189415b91d3050901e60018f610cca0dea031cf6b0dd23c8c02dcf670da2000c7b080011e820ae416c8efd053e36f201cc0391c9a000c7b080011e82016c02ed09b2315016e01c8e4d00063d840008f411032218c791805b05420a6414f86930d1a3cd47878efd007a37d493291a905de0c2c16a836d1ed64d0436e86a71ecd016e79187d10f1200e472680011e82000c7b0863d00c63d641d087370e7a3d347b78f351ee61254245805b252a20340e881db1da23b9c1bb91bb07fe3c3c1c5827e80b7017402d8f0f23763b9a031c78900023d0401c8e4d00663dcc2b381d1012e017402d805f1e1e3b9c2538f4c807b49dc7a6403b80063d84177830b1c063c3a01ccf2300063d8401d8f0f23f200e47ac873d1e6a1d8c3e683a927c900e60008f4100063d8401d8f0f23f23dac01e82171d4600e44f48f6701263bf403891b11da237240318f6e807b000c7b080991dfa0a747918f35007a00ec78780031ec2026477e829d1e6a46bc7688f2323f23dac03c8f4d0cce00047a08809101643b48de866f1dce3afc0f88f04813300ec7878f230127052c9ed40799e4600ec78790410aea1a1c038824900023d040018f610c7a085c17691a124ca3afc1c5812100ea3d6403c8ed1101220543bd8093008a3bf48708f3523763b9c0309018812701c4124925b005206d41a4936480f3) (q (ReplayFast.packedGroup 6 0xdaa10fc21f09560db425444ab84fe24da254d50f1152235c1b58499093627c43048849104a13ac2aa89e086db0db400244a78e4e220213fc36b0bf600142f4820904fe2114303421f843e0daa251c65b09610e3e36f8012861b4e4410f42bf88d21c843b140f188a6520a002c36b000a240a070c0e101e200a20d8c4cf0b3d00160d88005043f16dc46b416f8d7e24c2004c46f043d00160d8838f094e4d4405f84a90362129c0bf84a326a20e3c29281d10bce0834002929711fa0c344eb4005869e06c424c8009000a185c7638f3f02de1ddc3e5872d0e763d0c99680011e4e25ec12d8755057e3bc2251c1b1094e4d4405f817f069e0e3c29281d10932002400286170e0a128c763816f0eee1f2c2549343234e275c4bd825b08c63bc416b90728953179c24c849d111620b429644a78e22179c24f849d13661294843870b26e222346f789370bf61fda251c04d22510e3e2529371071e17ec49b438fa6e207442f3849f093a27c41c789b3126e128c84344a58b562812251c20b263512560bf924d26a2075c0d9809d0401121622692ea86f74b6430243578e0a552a0d8c357036228141b5837b06d624dc2f3848517b6421a242d37108de179c24c849d0476284446b89b3027627c4aad86bd1b59088e11182e10ecd088e24d822322e5113e4ee80ea88271d9c3af40218bce0f94010440586f624ec3048845109e40a4403959321ae260ca0e899e87c315c40dc817b23f90eae3048823108d0d5e170890d06ae23841bdc5fb07c10d5e1ab88f70362241c170890d0c12210c42787e1100e42e4080812911de11ecaba86d526620f644784357a41e45cc0d889070936153430785930b363d12111ce1b0b26166c7fc41b192060d5c111840507560dac2fc81b1093212741bd89d30c024ddc4228971105611349b5852c86f717e424f849b11aa0dec4218845106240a42c0872f26850eae1b584052af606c42fc80bf0932127c24d849d13e214b441488310ba6160c10583aa880b0b84505817d0362126424f849b093a17e490d8de51bba4a646f041b185c2179c2f589fc834f069c0d881d6822308e4085c111021600a2111c22306ad0f8610583e084470dac2fc8405126e489c11189b30876104c20689d68827179c24f849d2436104c868440d88c2049a202c36b041617e41f0c49d093e179c90d435786ae235a1dcc111271d0dee24f849d0c0a0ee4421840d0ba50d5e1bd819306ad0f0e2f383bf91d2421a1dcc49f093a071c209921a8757063ca6f893686f70dac24d849f0bf2160c41a884711a90dae1708a0a85e309bc1cf42e186d6275c72e87170756240c2f7846304120b849b789b30ab627841788a05093e126c38885af0e160ee449b85fd06f50ee61788a050ab627842d7849b072240e47fb89c328e20f4c7e842e18756240c2f7849705e2281446b82e1126e153490743ab85e20ea62ad8765261a171c7f542f187520bc4a8783aa87670cac80f42f1926e0bc42de88d70752126c72e876521b6164c2c789c303223b721d5c8a905e2156c2de8a1113c21a4446b808d025a02bc3518e468153133c05442f185e20ea61b589d685e30bc43b28fea85e312642ad83a90a4a0bc43b28f5b1e861e942598f63008e139c72742f18752156c47d82f113d50ea62ab89f086d7155c1b589f087431ffcab64391a1721544a37438fa44e235a1c2c22308de049a1b5c36b14210df63b7929b2aad076e226901b01be089407781da86f709fc94e43778e160f942f5910686eb115418743738bd63bca1b8d06507ca4fea1b5c4350bd60daa1b7c40911790db61788a1086d7126424e86bd0ff64d2a1b4d2db0d26022c12782a486c70d0c1fb925686b317542cf4357831e45cc49b431f8f6a2b62178c499093a0bc2188c3f12a250b86105849f093a17f42d887f510660b82187c5eb0d7a3bca186d48513e21af450843098ea645420fdc56f03f50c1e39385a2860b131c7a242f58d7a4f0a178c6bd11290bb63b2861485c3127c24d81930b050b76221911a857f0b3c72b42b59fc23a2c14a8fac85171c54251428788ae4cfa13fc49d093e1fd213ec44105c109ee6e38e4484f30f641ef83d3163109ae023850b23e9024e0b690cc807f00fc0494269869e1c2c3888f3284cf1e043ec87990d26022c9cb83f325ee0afc1524257888e3a12126ce71052a3e82125c44d044d09262109070848f0a3c7c7422f8d521aaa009c0130721087e009830e842f004c65b41fb802633620f0c0132061076e0098da68283004c0a041d9802640020ebc01309490056009801483a7004c4f141c5802644020d6c0131335068e00989928317004c4be418580261a0a0b6c01312ed054e0098972827f004c4b3413d8026256a09dc0130da5049e0098938823b004c46041098026159207bc013024d03ae00989248193004c48440b38026239a056c01311b1029e00988f88137004c4664099802622ea04bc0130c6d00a60098028812737f4325924480c7019c8c1401390aa004c4ae8249048e43aa02cc5b721a1014e22580ea804b10943b0401380a6018c049895112ca004c3188623004a2524193805880c7014c04980130c62188c195896500b32514367930e80a7014c2ac801280a7024c009809b00a60cac244809900b1014e009809700c61c3402940638026018c19740978026) (ReplayFast.packedGroup 6 0x159e23085658992049a0fac3692172040481c949d22e611845538569024e153401580a3031a4f6423e93f50d9a15942b381d103ea122c8cc8f191e0242a471e8577aa564ac22b3c5672742322c35890148acf2e6c5e58b77176a1af4acd4565a0724fd4230847d22e6069485c820f088e13240be909d09d64f74abd8f1d0856560c245937b29dd14fe0bf82028a6b2e6c4518b6089d71af435f8cd6899305f4077957a86d30da401c84c9154e13ac2ab8b3e89d714d456b84550bd613aa29ec0cd09a114d69d68aff0a6a2c440ed8ac127422d3229ac5eb08a613ae77986bd16990da601c855709920da421a84eb08aa30f4299cc31273e1a4c5f444eb9b1a10d423c87ff20524d2c6cc4369847a0da20edc5f303b50da62758368800b00144fc452d800a231a005c005001514a600287788a1700143b44507800a209a281c00510a51406002861889ff001442844fb800a1dd227bcbcb275a2e221b4c4c9154e11c401c83690da20ccc27b84f99b264eb467144f789ee17ac35e93ad1de6114c65244f7a7ae335a1b4c36909f23664277c4f708aa114c6034369954e0da46c980f11a350da62f78aa708e213bc9d090d7293e114c4018d3d1de60fc43ec84490d66472c05f8369191513e66cc84f389e613de21a84790ffe40a49a58d8c89e7114c2288b9b19f213a62268048899313246ba80390aae13a4278cd8d154e4e846cc44ef9a364e8468644ed987a4e8461844e9807213a4275c557007113a65ec8aa7179613a45b084970eca429c36a8b9b0206102a274d20f0202125c3b286d50816429c5cd440b8d7a41d4377840b080e40ca268d0171c2d13266ba83a9007112be3828748807300e46cb44778a4630a201cc0391689072ea299051039500e601c86211ae911ce22993e0807300e46cb44218e223d5a01cc421047a00e2210c039168a11845538421217245cc11d81011ce617147ad860910921e6412b854d0a9615a49ec8f4509a644ac78384c3026a122c045877103991086210847321e6350a239c5e7115a1272210c42108e61b549ec87170b6e182442288470f6a40a43bf89c720764f0c0b087052a9636643748b8b07e60f7c63b44738b6e182442487811b3241a4648442197b2556c42488470f021dfc210871709922dda210d3d90daa41a45bb43e3a7f2279a1d1c43b2afd0d5e6a5903f17b100e65538357007235ec1d18e2f1a310e8e5a580891a920f8c21a8c3b08aa11cc3fe87ff204640a4a5e91be80730d5c7178c35154e0e8c21084350072344a210c5e70932340a1d1cb33162210d401c435786ae365a1b6c0891a9236746709235192d0d5e553835706da17ec2108477064a3ab480e83a3169a2cfc35e8a0d0953040484f43a38842179c10685fb11d612a41d1860718ee356c42486930d7a4d5a23bc5fb08ee179c2fd84af2ae2181c62591b9108e1c5c3bf84c987e6422a257caa70842179c2fd84ae884317ec2108445064a179c3038845205241e48438ba91582407c4758bb4884317ec23b85e70bf613442648b890c0e429c4228489091623ac21084b7197d13462f385fb09922e243038843108a408c3da90d9243e32fc80f8cb2899355c46cc44c39ce6132224ed08717510db61ab8ad709860c942684357954e179c1b685fb093a0d5c106844709d2346c24f8607203a210c4228d0d204640a435e957f21b243c421d8cf90e0a33bc80f83f50686510472a44e991462a9a1abc49d0bf6179c4518b9b0882181c421884520461ed481490d90436487c81d8cf902c20d5c677436d95ae30f41b68b610986407461886bd17d2556caa792f689a32b5c2db84c98b8a3c62261cc3d11662fea1b6cc0715ae4c8c5fd844517d2022c1b68c1d07b609bcaad869310921f64151436da1e6556c1b68c12896f0d0c87744af91d612a2255d08718d50e8e2fd85e70c0e21148148843204655c422383f508420ab41d18101141a08cc35986bd080e4ee43a6870b1a7912a62f38447193248446b3808b0c0a0fcc422884720521ec484381e90fb6352c0c7816107ea0d0c252cc3f1101127e2fd88a32ae2329224ec8a31621126e8578f768933040c22d85b7275511de57f95711699119e5fd95711879108665984178bce4b644d34411a10e33ba05bc6bd0e1636e201dc70b0075024e9ae828500f647fa024c5f3257208940248467012602dc817413f93ba4d4405b813e82bf2774821935102fe175406f813f219a10840af8152858b105c36080d323da1044a2182c4880b0974a2892f306fe1b2c37d43ab888a39541fa80c904be509a1b6c34307ea54a21b5c7ff14010c360308105043b1ed4814821c860b1ff4421888308ee235439d9342843b001422085ef138e08749a58151006a4962170d4351c15088ea9489a6843f075ca784005843e0dac2528004843f0dac00284ab08de0c32002c36b060a17e410f800513b6088c255400586d60c142fc8005080a2862002c00506d60b8410f84ab08de104c3938609109e201c31789c2860b00141b585e90412127c24e921a84ff11a43938412843f087c002836b0bd2082424f849d0952486c2fc827f22be0db44fb8a19075615544f2427f86d600142f4849f093a0824254921b0bf2087c13f849b127625041d5892b0b7e0c121d5c36b0932126c34883ab09d112a610f827f0952457c49b44a9894a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1dee56f8785158d1de6630878517d91966174865905c51dde03789a48eeb534c2154771805214cc05e4477855e11da054ce530152167a3b6c56f29a6517c04b474ba67a1d2a25ec4bd1ec51dae6838f7718551da63a98ca68eaf1b54487475188924162389c4cf0e251c8635e8a488e2b11442298a7a8e2702aca0c804125e51bde3a986f68e1f17fc7174255869e0ae48b9859301663d1412e92051dea1f1c12a470da86e213a37ecb651eee2e7a37bc51d03c11bd639383c4897f17a45dd44bd89ae3d3a25ac18702d23b4a042c0470969019625f8fe7097a0194788866b1d8202147b646e98bf6181236ec45310751b662ff85688da71a8c7b146718da61b6426b86708db33d1c2728e428da73ce479e84df1c81084610894448d9f011c0288200860f06d418346c99a2e342c9d08b9886bb426c849916706ba3d0c94b8efe8c6f18dc071802882d3291c518816915191b1e15688b08d57115441d4229889a14cc45b817d04511a861a782b90c72097c77f825b11a200c47a185091c9d1a6617b8f068d1b17ec707466d98b6228c5f3427984f219b2343c5ff276519d68438c0c84f309e433a46838e2217fc33386798ece3dc233ac3f107ca2c5a337d0871a75070623793310e4e38a40e083c9a2860f22336c279164e0fac68f46678e1634b2332c711221a400a32fc5b71461196e388910d1ee1192e21392ee87930d0c1e446478d961b2404b46378c6e00a22a0d2fd0a81190ea12923b0a2915962b282b48c7b41ec304463581be18d231dd0c10086145209bc6090f3604da31bc8b723e118d607780b28c63175c05e462f994e167a315c88f100e280230bc1b30c2d14ce06f8532849711342ea857104960894077818882e316fc0b8462987ba343a312d30926da183a311c727036a220230ec6d5129518661de884a8c2f06a40144591835205dc10143e18b7e0f822c6c8b708550f86014821726e906fe17182e70c9a4b0a09ec3e113ba04f407581bf016622dc23b444f87c2113a2c4c77b0a01160e7398d968b031a4498244fb89f61f4a2bcce732b6114ce07780288a3317946c6400b8f5a002a0adc6fd02b615ca1f3c08b07ce07a227cce730b8a3f220c2d3f528b60612279c2ad0a310ed61da86ff229913c60d290cc89df3ddc81188430bf6382a276c61f23dd1346023820686d322ac6714197a58238da078c1970aae13c40cb836901e10dde348939e86d30ea45e840f1832e0da40788aa7047a35d42ab837709da115427743778aae0ddc5ec8b6106ea2f2a1bbd37309a230f46c98d4b08aa0dda268c43509a2115429944d1861e1342277d4831b1913462bc85eb1b1903c627c8197154e35d42688d1b17b203c42ab8d9289a32a9c2ab84d109de13cc9d08d8c89f3065c1b493730e2213dc19a8f20832f4ecc238819689ef1c2c6a144d189a213dc27c84eb28c115e601d8d3c8a6b11bc0938467889a5402208cbd92b262e221b6d05303eb450443c40e181c242420cbc1f508222a9c0cb836d01123524385832529ad065e2c0853506d20744553823d032e17ec61e8bfb26462d820cbc5e708ce181c2bc884508824e243da90290e9a421c4bf89c70e0a32cc0b0954b197e11644f9819703360014ab7453586d2083429a85f5240205dc28d91b92692178229ac581047a30d42fd85e70c0e211481485348b030da422283250b0208f42c185e70b1241e442286070c1217eca8c45898bce2d84a15849c8b070c9470e4581864a0ab41b4889d0a331b9c43f89188a0f1464283457997b255c45c4453599b6564c2028d92882338bc0fa44058bce388430343938f6a40820fac1f506d235d42028aa70822022468c95071b3a352438585350726338229ad323055253945eb4393954e02246a4870b087630ec68c810308b640745eb90650246220c444888d02c2408c3f4877f0f0608b470b818f017e0e4c1fc8203192e169c24fc69307d21d1a1c9c4451a3235941c9833b07a60a9c1af824f05c6122c6408c9688232a9c6cc8411093e301c5fd82a92646564c5b0888b21221f7c05f8878882311140e88aa7203a14d461a857907f2104225bc48b2a1a0f5a208c5e70bf6228c3038845205212dc20845798bce17ec4518607133a33e4422845913e61ed4814956f0336065c83280048a8348ec2a04577a3124e322b2c2a11cc910162028d9689573fb42bc9014880b0da485c84ab080a153407f44ab84ae118409390b9020240e4a4e91730bce2a9c8398f010aee12aca388f190aca16cc448855519a115965cd8bb504de2dda255c5651e26179c44884ab0aaa312c3518bb68aef3c042308127005606940e88445091a52fca388e3d1e32155485486a30aed10161b48aa709161224198825708c242e40809039293a159485c8127020210142558c911fda405413086b08957179c04080a3008a04d435187970f3240a4424903b0956182439d8b2c880b03cc0d684048acb2e6c5da8cfb16ed0b5616482d50855134626880cf019a2e22268ccd701962f2a0facaa703ea36746be8d1b1b26179c2688785187913465538d1b26ce338c2b28bd9019a4ec4268456588c215941b441f586d22a9c6ba81f508c616242c095070b0630d22c4d0730e223c8461a85832a0916062458581186a160c0448d4907d209a22c1c8a31a25160664b8c5d11462fa22bcc6530d61) (ReplayFast.packedGroup 6 0x111410684c908564d7c23b86170eea4aac38894f72af61a8c25982d705be198202bc68700ee111423190db0ebe189436f81e100ae1f0412f80650d0e03e43c98077241e246c336406580ee1b7c34384630ebe078422290db0f82097c31c834f00c9015e03b868708c6436c3128013088a0ae42ba820d085602a407780df03de263c02b84cf092208341eb919106ce3d3c36c8f710ce63b4c26284d306ba20620f7c68700ee436c23184450f8102a6343844508c6004c106842b0dbe01dc3af920f03c21c7c86d8625015253f412f8401069a428415a866c8153004c343844508c608342158077241e436c31280a90ebe1c7c86d8401069a428413840138846004c16582af084e096a02ac1f103de015430b425b80ee1a1c22284911d4a1b64760812f1c9e07dc0f89365042d004e141834f05920b2c158842300ee436c009863900cb0ae42ba8ea51dfe1b6401b84d3098e096c7a787c721da0192054c68700ee1114110908f13ba3a9476085d5025e393ca66958901510a0e211868700ee111486d87c080eb01fc1c4807484e301fc3364255864a13ca0a0c3250afa0a0c0a040778d0e01dc0d4c325294613ca03bc687088a095413886ad050a457c0d494f5292a15340808077098e16fc231860f20e653bc2b7830929ee17743ba910f0c86179c388863309061e14346845919ed120e3858c10861306cca5b93bd085509c6343825522be06a4a7a854d00ee16fc222848b090653849de90df0856120c24585bf22be19c430782850e4653bc33684ab0a22159416c825f04e106a603b82550b7e1a1c22281a906121da42aa915f08c612340f782250d9106a63438483091601dc12a85bf22be19c41428769036606a433684ab0a22028c10b8565116e0b5c9aa44819cae0b8a227d4f921d50956322854d04aa4cc49ae42558c8a153499884cd0d0e11143e584010d0e120432285470a9a01dc2aa84cd0bfe0954286844f219a179c78c85398b6e14e2227ce61089e1ea212ac6450a9a1a1c30780770aaa131c269866d01d6433408f844f0056164c32485b704aa3c1a322c0770aaa131c2668687088a118c2468713050a473480f83ad2662169432286e104963ac407c82888e27133434380770aaa1c4c907850d0f16407c393872922a11e2e286878b0ed11436287850d2a551e2e0c794cd2a5649ac78c85e70f72430a37bc72711e513363438483091601dc26686f70a9a183c9988e15095601b428894f90ac91dee287850d202909ee7958f070f2a0a5413d46f7899a01dc2aa84c70d0e120c24586f7050a1c9c9989197038649e42d28687241e1ca612586c88def12ac28785110aca53e40378768899b19b49ca82850d0e120c86680770916155438980eb041e151c2a684c709a6183c2c98599099a1782324cab115ce4e8457744cd82021a1c22282b90bfe13342fb93851e563d147838635089e481411087110f8e013c7ab86491de91b2e932830729490c2626385d506121d72364c5e70d921e145af8c39274230ba338c1b5073914ee22c868c8a73430c3c28b0e8a3b2f7c6cf8c52899b16dc57440f38baa1692071d2972a7101de079854d0a961a1c31b80770bfe118c998860f0d4615a4142871f0e461bdca9586470bce1334071821905ce19c412f923a899b1a8c8af90cd27d2164c2608c9484232dec56c8c8e81e71a1c222807701e602bc2ff85690a3608442a9875311ba1f2a108c5690a36380426694190a923764173851d0d9614e40e2860e81e701dc343920f1d62038e05f8687088a17fc35185690a3603cc071853b0a6e084401484cf0ce21ca4a95828500f611743569399075e1232394cc570e522f8a0fdc3df07d6318a03bc68700ee07ec31bd46322be02ba0fdc5ff0d0e15a403b854d0a3a0404351848b0c1e4cc470a81e1202a1b2c0fd856fa2be19b210ccc570f0a2f8a0fdc6a30bfe4fa431e8c890b96130203bc5ff0d0e15a410c80af0102483c351848b0bce01dc2d381f30faa04dc39280bf23f21d4c37085a50baa15bc323948b0aca1e2a03bc2190bfe1a1c2b4851b0fda01dc36585391b621bdc2f081fb0c1d01de34385ff0ad2086405786a3091601dc3bd86370e4a1d4c2d188ff00de4f24979463780e618da3f6c6870e27483c3364637a6c61c4a10cc6870bfe15a410c920f0d46120c24586370faa1c943a986e10fda12ac8a5943905b20b5c945946b0b491fb62d385e70f151f562c785490c1d18de1028207036606a431b81810ef71c4435242198d0e483c2ff8569203a120c24585cb043212ac93294a50e4a52e41ce4219a7d2179c72286091e563ae43bd8845025e077c04682188fa3563c3c2869118c11f3e22287cb88c61232091c70b02450e76998872707391f268438b8e8ed3131c2d187691ca51ee63c289f30b6e2c1a3d6c7530b491ea610793d90bee3aba075d0cd037203aa2d0c42b0eea53bc2d0476d8bba1db22b2cb2d0aca0a5ca6245659dee0a3c784407785920b5ca0c928b008a51ac8f886170b3d01d603a8077052e0a747be42b5856a159473b82991f4d01de03b8f928f4b02bc1eb8f631eb6526472747a388762eb23cdc325055a111497f8e82839b073471a8e3f03c639123cbc5dd0ee915462a891e28f2b3d4414b8f068f1b4b141734285a14a4d74984828526da47423c5cc5b1a3a2f9a3c3cded0441)) (q (ReplayFast.packedGroup 6 0x17ec86c901f1ac509867ce86191f3500fe2f2846318721af42db85b517f20aa4130932d26ee1b5444580690b9e1d8c41687810a561c5c37992850d2600fc60d83d110ed16d619580e90a4e55ec60d8c110796058499245a58b6618022bec18f2aa504ae22380e902565444abd4389908a093681495928287050c59e824d028616dc0098cd51b22096e5ed9592849b096ca938143049a543c12d8c030bf62c342db95590c0a33d4422902926d215f4675425b8bce096c0a1824d2a1e30ba12dc25b02862cf212dc5b7049a050c2d295590bf61814422946d2052564c0a1824d0bfe0e2465d832b04b63c621c4c18f0bfe1c9c1c493308b4b17ec2db86052ab251b44228d5f031e40a4393888108174da46a041438816050c1c3c0cf0bca0e1a0a1c40b02861692205c40b0286004c651440b849a050c2da93670b6a004c368840b0bbb16dc57e440b8bba11849078101219a337c35e840b1ea61b547c045dd8bca1e145fc45b58b3a1696996888d105e197c304459d802629ca2a8d32d14ed14fe89a8220889f11042274539a65a2ffa0ddc1bb2696305c4a18b648a3b17942fd822b056a436429c82f51721050e2ae8142844f11043d141c38b6630b20ddc4410aa1050e286853f0a1a09342ff851d2a1e1a8c0a1875303760004223820d08c615241c491530b9616747a885d522d248041138733226a484c8c88f2a8377111c2a48389038606ec2e581d70b3a175411341438d464cc4312886d06561b440a185cb0982345c2c6ceb90d323d522a8c43b16ad14ee9968b028943179415a87c909420bd4679451d8bfe09342e5851d06563c6228ec24d0bfe172ca87851d0d46182442286d10a7618942a8814b091605247a98f511c8a405474d88391e76128c352453b8bca0e740c7946d0a7515462ff886c8a3b1a8c2ff85cb0c12211481488432046179415a8d090aa215f428e85390d2a3d422bec4630e4e4cc437b83f524f215be37094388aa3182442290290bca30143e485b519d914ee81487b50a76150617a8b5e8a7f17fc841453b97fe47b45b245399816556467e450d8b6e16cc59c44ad86021a1a0eac1d5095913ce45b8770843f004410f44cf8bd224b20fdc3f303f50de61bc94ca899b0fec29f42dd8892192a145c4710515024622e82dc806300c404844c5802603c225bc3252241120675682ad08be0c946ec8445090112d61ef8742892710f47a4447788a6115460144318bce10c2123c5e7048d10c621a805887271af4a42435d8bd217945cb424d872609341ae802d0bf6549c303884f100e544c1f78ade86bb179c1c9824d0bf61c34303424d872609341ae8430889f22b49a544318c422b2a1aec393049a2b54229835c87af201c23940338d7a00ca1c9c5ff04fe0f5c1c94423a65a32e21ebc5e70bf6181c421902316620eb686c8d5087270934612438f8892100c0c643898aba15249cc4387880a4cb436285cf25910d9e597840515ed0936180824c81a7034c5374365889206321aec435061316dc1f8954c856b2ad417a8b14850b2bc48f68ab4850710c4ab6427b8d821bba138c1e707be0fcc63840b381664332130c43f20e9096e2ae85ca8307112c0c18220849b004c19990ff1e49092e81784230c622b82123c435038d06a622f8325055a06c42cf855106c9004e34381a900250636814818c83df113ca9540579faa3fea02ac711221a3d5a009c68700ae118c02a935f0026196a02bc68700aa004c22285ff14c6015c365862503de16fc1fc86ad2662188c2ea85db0d4647e48cb914b001a15a416b854080af1a1c02a82470b7e004c8af85e714ae19c402b8a97020227cc0c78768848f1a1c009805514c6118c22286a324a6091c24684ab0aca18dc022928b05b20b5ca0c80ab03661b64392946b0f59091e2458f1903fa54aa10cc4412afd01d61268fb680af2a5c29d8a5680ab01540098687088a015c142845d092208641fa824b0969015e02a80130aea17fc32f8a631e223d6c2e5916509a63d3c88e8819212601546fc868708c6436c249876100ea015c350840084330a1493291cd075a169203fca351536556452c407580260154343844521b61d7c3b0807f00ae428412380750431091e164825f225d086632f86651f523f6412f824680ab086493280130d0e189499887270d0250e43d688810e22092c02a42198d0e004c32f8a630432096c057850d1e31096e34380130cbe298c10c952b24d63c6210cc463091612ac057877b04f507be142926526621a04a1c87ac831b4bd41c94169a10e2a4203bd4ef0b1901560b48187221a3b3a009c68700ee4b54009805480ff436c31282b529fa01fa009c18d0aaa004a0c6c0770d0e118c22284910d0e063403b85e721b6457c35183fb096e3d8c3888f7103de393c0fe87371eb507be14c87d10431063603b85ff031a179c2e585391eb50636343846100ee111490784910bfe172c34386a300ee1e949ca935c80271a1c00980770319078678382931de902a630b94f680cb19541c340138a9a004a02bc463071d004e009805580ee124c34340138d0e015c0098077088a118c86d875f0dbe1c7c0f0806500aa533c9af8df9225d01569aa807721b61a1c231844500aa098412f86171bf202a436c4055a6aa01dc86d868708c61114175865709224d7c6fc86d900aa02a63ba94f680cb) (ReplayFast.packedGroup 6 0xecc8b994fb095507bea4e81ee85cb516c9ec41ef8766118c172823b03dd0ece53382f514710b9622483bd10960b9434e435794820bd454d417b85322e2a095c5e5154e16b42fc8605108a40a403f851d05ea28da02ad50f264201542f285ad0bf218144229029076604ac0ca81430656072476b412b98420bd45ac4055aa1e050c0bd8c3d089e2d8201fc169028600fc02a812b153a0d5c990867482570154553812b06af03a42269173127e14fa095cd530bca17fc61381af2ab101562f2864b0bf216b430288450f6a40a4267403f82d200fc02a8357025650742d685e500fe17942fc85ad0c0a2114814851d2966294228ec5f90bca449c203957e86af015432d92cf0bca17e42d6849d224e5564203957f1ac501560a18356807f05a40a1851d0d0200fc2d685ff0b8a015201fc5e50b5a17e430288470f62111423186990c4603a41e5822102c218dc01f8c048a3b050c0b486810cb6050c34083b32a1e12762f285ad0bf2181442290290f6a150424e43b38bca16b42fc8605108a40a442190230a2e14721b2cc3d16c2304c3f2854082f717ec297416982d205ec25b8a9d20a20c9c6ec417b82d2050c1b283b31aea2a742f2817b0b690ece1b2816902860ecc1d345b5984a145c68043b38bca16b42fc8605108a40a41a1844907660f245dd82d1a0521ed416843b38bca0ecc17a8d070a2e30aa1e4c44927460abc2348343041e517c12f825d019205b49ec83c904710ece5c9851716b50e9e5de844f1af90d960b48343089211a41fa83a706ca083434c94c108560abc1d587050cae17942d685f90c0a2114814868725ce29621d5c46908920d0c106842b055e517c1fa94c107562734440807b21890d960b483a7076611241fa85e50b5a17e4302884520520d0c34386a127460d9416483810e0a43bc3908748891f0fcc322436587ea16b40a1848f06ca29242da8a3886cb17942d685f90c0a0d9442246a1a1de28da343c5f90bca449c28b84072afe2a1a1d3c16902860ecc553437b888a0c946ec86c71d5a0e9c8dc4357a6422a9a0b4c14302d20d5c1bd868708d20f2c34c83f314c51a66195852686f71a041f58d2e86af05a41ab837b07d634b232bc16d22e50dee1e58469088a257c32d43578286195c1ab4169828605a41bd86878b5a17fc33385c5084119d62f285f90b5a181442290290cea145c1e18ce886f72a9c697837b0602309a1bdc5b70bca17ec1bd416982861a0433285e50b5a17e43028845205211a4531864502d119962ff86648d0317fc55386658656130a32dc5e50bf216b4302884520520f0c51f82f51521133e267903f29662f0232bcaa72a1e192e5de90f31a5d12765b2921f182d0d5eaad88450f6a40a41ab8c13207e2d821abc5fb06ae179410c849c8c8b211c3bf88490f021a4c8349487171518f633e83e287a30acc1e8417b81d211344ee8221077205ec45b93a28c7317e42298058881706542054023910223cc011807b226e36d231bc5ad292518c661388eb1aa5188e23080e9065655ec293823b0c3342fc86645cfa65a32a22dac3f30d263ec449a8fb283971b940e5452f8bca23ac6b3821917690da61b48bd8846f045c5e682368a574cb49b48cb28a2f116c89344818bce4c520a1c1290e1e050a0eec45108aa30620eac08b0c79071e2f395591a9d070e21985e90bf611540ee8605038e07547c3412986ce070c5a181430902004c57d95710bf604a4569448186ce070c2958afb02864b3c56985fb2ae22d0a205c08b07b607a20e1c143047a070c0098367081630cc4598bf688170d9c0a1840b0bf6070c00983672ab6210c81184810a2d102e2db85e72ab2528c6af41c386ce050c297812b0816070c619440b82860d9c297812b1b2217ecaad840b1086408c28bd5710a2d14be0a1811b06ce14bc619909f0387070c5fb452f8286046c2db83670bce17ec3028845205255640a1852f29462ec484f9053197514be2db85e70bf6181442295590a5e357a2cec389134d102e2db8609108a40a42f38329203e102cac99087195d14be5e78899179e250c6a0451797ee436465d4283850628aa190c451061d04a683f94a3237204a42c98599001e0c849078336899f34cc17a8ba286cf050c11e8366870f28ec90f8a6a86cf0d9c1c38ad48387564c446882f03850d9e1c383670bf610140098afc86cf0e1c267852b0bca17ec303884520520d9c1c9853a899f17ec29586d102860ca42f28607108a40a429d86bd1e390eb658191ed15890e1e28b8387075a004c2678bf88a2f133c1d680132ab62114814951e899f17ec2f285170c0e21243c08799108a20ac1d681430bfe14bc2678143075a004ca5185fb0bca181c421902321b232f2297c5e50bf6181ca5185b48a2f0eb42fd84050b39133e06786c10a5e04cc37785170ead0f46232911a875b18841e88c250bca17ec461862107a212040f1c5fb1086408c1d641dd8866078c26793a50f66077471341e3a02610cc26781e32749070e304855d03850f461e8848102860ca422f85270bfe046c8dc86e706421c8c2ae91a1217a172c3174481a946050a095c329055a04ac07484808b6b210c81190d91ac514ae9908142896f0fd425b43d182864c842db83290c12210c42290230f6a40a4996936907a22d4c5bf85fb21b2407c5c043d19c2e4f0c17a92bd0d5e))) (q (q (ReplayFast.packedGroup 6 0x504675431f9862105c69e42c98786303a111c03f0286179c1118d8d04e2210c422884f204640a4403831f177254f45ae820f05922f3cac990d7170a41445cb431f8bce050c01f82231b1a09c42fc831f06ae211481482d103de35ccac98cc485a30d0c1e4844905a10d5e2f38143007e088c6c68271108a1ed490f81ed1a550c7e2f38143007e088c6c684410bfe38bc1388843204617e418e8c2308ee016218ed53d0a2e33fa0f7c5b703dd088e2f3803f0286088c1388845063a22645e4431d8bce050c01f822304e221143da84690592487c6a0848f18cd088e0788bcb05b617ec8918d3d08860fd41a1822285b7543c61842c987862e92138c5f920d500fe310803e81371134074809a83df44c430241ed87e2375a0ddd32114950496228836f2ad901d621a863880e311249d1405588a600ca01fc05500ea00fc09685e5028617fc03885f90b5a180c4218831217208f4368812522e61b642e2818f09a63d4c2a6854b27b23d547a28717051a1a9c33585851e0e15ac1208fe71032206c28188650d761b6a038c12d02d1015602a84ad00e9015603a941d007e04b426285ad00ea050c2ff80552172049408f91730b8a3d6c36c854d0a96134c9ec8f45051a3c1c7f38819213601c449f93f5002a12e47648f3b22ce42747ab407189a611141c5807122ed01562f2803f025a13142d685f90c06211c3d888450f6a01d40f68055037607bc2f2812d098a16b42fc860310861fac237957f080e102424788bd16d907be6b1840b042106ee2f2812d098a16b42fc8603108e1ec442290290f6a06ec0f1870502c21d2435e87db042101562f2812d098a16b42fc8603108a01542f2812d098a16b42fc860310921e0442290290d7a52cc379869316d507b62f2803f025a13142d685f90c060c7c42241e3888a0f241fa9218837711141e483f5240501d601f8075025a05a461285ff0bca449c2038e2f0bca16b42fc86031086408cabf876a82d3050c0784075825a050c078807502d217e42028bf882d317942d685f90c06211481487b5108620c4811812d2796449c0c99241080e040470681690dce46e438b85870976154c3ae85230376111ca0141bb880a55fc5c64169aafe173a03fc08b249501d603a812d098a16b422281430bfe01fc2e28f5b0db201c408b866c80e304b40458e45134a01c42888f19091650ea03fc075041a11140a1807f055a1b1c37391b9076a246203fc5e5025a13142d685f90c0621243c08845205201fc0b494b30d7a4bdc5f04169a6d2305a03fc5e5025a13142d685f90c06211c3d8884320464f2c8938193080e55fc3bc83e719e501d609684c500ea01fc08bc4b704a901fe2f285ad0bf2180c4248781108a1ed4421902315b21bf4abf86bd080e4bdc8938b5080eb04b42f284c50b5a17e430188452052210c81181bb2796490425484a0807f00fc0a1807502d201d401f8143022e16b42f285f90c0a2114814932d17e601fc203912680ff55fc6654075807e01d403f85ad028617fc36885c51ea6543c48241cb862a0b9203fc1432a1e2a9a03ac075007e01fc2f285ad0bf218144229029028617fc36881cb0a721af42e28f5283971b442f285ad0bf218144229029028617fc89381930a2e101c0e589050e9d072e2e28f531dbe072480f83f506523cac1f98c610d82310203fc03f00fd046e2ff857880ff050c2ff86d11ce617147a986bd1b3101d601f814300ea01fc08d816982d217942fc85ad0c0a211481483012a7505a61808aa68237046c01f807500fe17fc7178674823700fc03a807f0286045e6138cc90bf6422203fc1430bfe01fc3688e730b8a3d4c180890480ff050c03f8aa70bca17e42d68605108a40a4a8f9127080e55fc2a8407f888e050c368807f022e0ca49a986e7023646e418e83af0801045e2d685ff022e1af47a9855d0b91045e2f285f90b5a181442290290a72145c1e18cf280ff050c03f85fb186901fe2db85e50c0a2114814852a80eb00fc2f2814300ea2a9c2fc85ad0c0a21143da9029265a0e1a03ac301007e17940a180750b5a17e4302884520521ed424e9127080e01fcabf805480ff487c35793c280eb0d941b485fb1c16211481482f5082101568149369175900fe0b4803f00aa01d454e8449028603a403f809ba2e642e449f809b044101fe0a1951b00fe17942fc860503c6309203ac169007e015403a8a9c812f0b2420e407583de11bc22485e5028616dc03a8327293a100c08b85f90c0a210c42380970fd61ec43bf81950396315422b84b503da09c20e5c3db03d2020425541179afa31fc247955a80eb07bc237820f028601d41568117039608e20f6c8bd02c21c1496340979aae123c638407583de52740a185b70bca17fc3b38e1b01fe516c9fa867d012e046437c86ff04720e9c2fc8605108a112420182db070607b403a42db871e2dba0f7c143264217942da807f8bca18c202ac449028617fc2318055041a04ac03f90b913ba45cc11d8963002a2684110817b85b6130a03fc5e5154e16b42fc86051086408c03f817b04aa2a0a0bdc5ad0bf21814423877f0a2e294c38e83df17161a4c525412b8286199202ac14300aa04aca0e814300aa04ac2f28aa70b5a17e430288470efe1ec4422902910861fac1ab819503de386c1d9871707b60e7c0bd81e883df527423181ef0916) (ReplayFast.packedGroup 6 0x1b446268c6d191a2fac62f8c9b296610fc10582a908b61c2c44180690fe60d4404d42398472090c14d829d1d11090e73a829f1fb508e67c48f910542396211bc1dd02cd088e7ed8e7505323e92018cf2f1c923b8c7b280311df1076e0e881da8423080c0ff80a50b8507be19586ac83d305d40ff41e78aba1a8a0f2c3f50686547434e91810cee23ca0eec48b0575076e2d8858281ab1e3c06a41cb884e0d1c18c41c783fe164c1034183841e42e42378e1b01fe4f7431e416782ce363a0bdc327055a24a2088c327055a05ea085c10b022206ac2794115822a00a20b3c1671aed05e6158852082cf059c0bc86bd1b3505ee2bf846b046d05e6990830102f230245f584350bd6114c1f7847482f311541b9416f868607920b3d05d0da201720b1c469218a49e42b7876282b305e40c08028821f0abc0874141848609143f9412b888210fc55941258876110455b40bb84ba00a204dc7111fc5020e2f591168017002c0d040799cf639f473c401b80362d1a035c7111ec9019638583e91f69006e00d80650da201ac5a18765261e2bea035c01b00ca1b443b293eb27da2c0a032c76500ca24f40358ad3088a118496a8b0d0922537c9078ae7092e39748a183b11e2209bc594406b8eca28bc24b92d5161a040c2a68ec080cb2d2402c86bd0eca3da46fc893d088a125c23188d30d52124416c82cd0d9a27b477f864d00f2192451140598eca397424b820d0be60ea47f585450b1500be3c6842700c9006e598801b168200bc447880721ae38bc589401b80362cf2002c1510009006e598801b0bd60164041806b013602ec58a8b0308a6445a05dc5eb086a4d2c187888d08a61e0c1428af11596060c0b783e51609026e2f592cf15b62b240b783ef158d01ae981932101362c5456d8ac508a601ac95a8b2480d70b443ff806a813710d49a5888f100e435c1dd8aca81070dd45a4406ba8ce2bba02ccb3100362d2421a934b111e201c86b862b00b255b45834059a59e2b3ca3983d5158d006e00d8b3c8093083422686c680372d2421a934b111a223c3c1880721ae0dd402c804900362b2c513947509d22ad2024c435269622343c185eb00d6288451291ed02de287c1f28049089628a2035c4352696223c403888d0f0651d49d68ab3159211ec02483e508962bca00dc37500365074510401b855a10d49a5888f100e22343c1947508f60a2c00d8449274608345574059886a4d2c447880721ae0164041809b00d60c84583409b86422bd2041d3ad050501ae21a934b111a1e0c35e85eb03b63bcc2288a2b28ea2ae202cc321159d00be5a795bf1669002601f80bb0bfe050c0048039005e01642f38271109e201c8088d6e80b318846a7402f83da118c2ff8143001202ec017820f00b242e48b9823b12c624fc00a89a12af605ec45f40598bfe050c0048039007e02ec01780590bce09c442387b10b5a01ac522840b16e501ae01f80bb001217fc0a18039005e01641ef85ad0bce09c442387b1032a07a4422902920764f0c32087b5138e058c70b80350efe210c3f5806b08160304041821112ae14a435a871d0e0e2e2c2808669073d01ae5528a610e3a422a02cc5e704e2211c3d885ad0bf22a54639808b23b6040411c818f00fd00be2ff8143001200e405d803f005e179c2d69559185d00be0e385ad1832179c28b89a7270233d442281012052427c035400983da02ec01f8143005e00246c6805908de026c8b990b9259e08ec4b1893f131202560e582b680b3179c02c4009805e02ec01f81430bfe04ac2f385b70b8a0b6c1388845205201ac0ca8edf0392258c49f90b9259e00240858159044501ae6b19593197500be09680bb007e050c04a816702820f7c0ca85e704e2213c40388470efe1ec44229029108620c43f585ad0bf2079c0f4802f096a049438e8bb9139e161c5c5839f27861c1c384806a828300fc05d85e7012a050c0b385f903de353a02cc5ad0bf2050421a81dd00b1059e6ad8bcb1ae211042288308812b543c2f38143007e02ec16d8271108e1dfc3d8884520521ed442188310fd616b42fc812d038e0b94aac892f16ba11044e3874d27861c741ef81670e0e1c241cf8587171607a4035c67300d6137c14c809510ba1e2435a850285cb179c138884520521ed460c8bb12786145c70b86b319ea02fc7418cbb0b3a357a16dcd5b0b6e556416d42c98e3a21da111c46f041e111cabd842b056e484c17241c7832a064c60c4141838e308a05dc223028207b40a180bb03060d0c10684690bfe47643b384f8830745cc1dc90b9036e075c0c1810a81770504111820d2172111c0f6834307ea024405d86571586060a0f6c1430bfe171401f85b70bce1c447ab84f704e22114814866e8283050401f8143059230c461185e703d90b262fd82c90bce449c22a8d6e859335c428c81ee828300fc617803f0446050423483f505920c7c18e86d11086408c712845b0b5a050c2ff83570b8a3644106846908960d0c88586e703a6547426043579a221674650431d875612dc382831c863f179c138431d9086211481190291c4a101c22d95270e990b2601f81430bfe03c46c986990b6e171427586d11ea505062f38143007e088c18f8141185e09c44219023007e17fc717831c82830c7c2f38271108a40a442190230592449c28b9241080e04043a783c30d5e)) (q (ReplayFast.packedGroup 6 0x17a49c687b5108a551a099c297006e00e40988ce9088e11842788c9d22be33bc107903922e6025c673842b19e61c741db834d0d7e13b47b3413182da3404230915f01e20fec09d815f2986024c1ae81310bf2118485c810102662a1c53f85ab0efa0bd2099c60723b621240408799095604cc0668c588277118409d416d9a0211848af80f107f640e49138131293a17e454085e9217204048ed80810956316a098c5f9173e2da45c885ab0e3a179c34980ff87ba03fa01cc297006e00e4a878d0081ff180443d8744807300dc6768287006e2c3c00484430bfe05b401c85ad04ae03fc2f38271108a211c3d88b9905a204c207fc5ff007203fc5438a69291e0e24aa340ff8bfe00e42d685f901fe058a0b6c0131d0a16dc5408609108a1ed40b1938d1945058e5cf825b16f904c65408cf70816316a07fd38b194500de180816301fe00dc29a84c50bf240e485c8101026217a4303884318d205b4691416381fe00dc0b18a6b05522a4481c90b91512040422b959311061f8417c826f14b9058e07f8037052e058c0d5915f217203c408081c12b5e32c20e0c5f916fe2eb42d5869e82632eb45d08b6b0b5604c20d6d3f527b106ae6568ba30bd24ec4448416388de03fc01b8297041e40e48b9949d034a06ac223809708560d3430f8627081a095c0be957b0082012c198869d1b66058a0d5ccad26ce0e1469541838e020d320b1cc4326ce319a07fc037163e03fc01b816308de131418f88450f6a060c4e38d47091e0e6a0c1c46f098a0c7c5d6848f16d5058e58f901d03d903fe01b816301fe00dc65885b704b6351a0b1c037163e00dc0f68257006e0a5c65688b31a6503fe5148b2515e64c8c55b403788de387c01b4097a17211bc9ee831508fa4f6201bc03708de17fc9b88163089203fc1fd903920e642e40af840d035a0974a28809706fe1bec9fa865527b21d442a7828a81ff058c14b803726e203c40af84bf0bfe551c42187e1089211bc1078767082603fc37083e3084e060c9c983f7035a30fa0c1c46f041e112420980ff0dc20f8c15386d51aa2115ca4b90b882db1c741254163806e11bc256813b866241ca098c693026104ae81c8182806f0c04143812b006d04c638e83dd049621ca095c12b0262004c22184c502760d0c1fa8098827704ac8b98013293a53ec23785ff0b8a39cc08d8ae91e32122c2554131a172047c237823b22e6004c22185ff13ba062c4d285c51ce626240b6957b293a0b2c1678f7f15d104ae0988443025611bc41e8008826313142d690b9023e11bc11d917300260ae422185ff0012149409d813107ea0f240f181b702c607942e288ff22320a3480a8e451dea52b479d4131a2e642e42ff893f29f600542e281cd0236122c261412ba91e1314138884502560b44523412b898a523c13888430fd62a5c0ca83df0e3a0bc453140998bf239cc2f38605108a43bc55f409587ba4c4a01bc287041e42e48b98101023e06ac04c8131012a28d450f8a251456564c09582090552115c441888911161f843f9877f0fbe1b5c17c8341067e0e3445c8879072a00dc061852d0d1e1c243a040958356523c10790b922e6047c04c846f0476110c2ff8a47038200e449f809504e21d64a9441c18882082485c810108de03ac32f8a7300560aa45558a972b261afc22b83df1106223ca3087f90fc2030c1a0833f0dae0be429683950e124d12098c28703560a7c1078287217245cc08f809908de06ac11d84430bfe179c0988039127e02542d682710eb254a40e0409988860d0c1fa80910132242c18a93dd057e503a0e0d0b9023e11bc11d91730bfe025415d83df289d04c685c810108de0704075802b053a04c499185dd03aa3122098c44119be0aa41428131271a032c85986c30d6e022c3d987b70fc21f7c160823f04b21f1c3838d6309fe115c13b82f8853b16dc15b41aba172047c237823b088604a441e818b03560fd414e429f85b6177416c829e85cb096c5ea42b788de2f5415b848f0c110b6e1668afd05b34c8c5a442cd9566096c56242bb9702096c6b142b784b63122158c3ad16850a2e2fb8344850f0a5c14380130bfe0a2a143c287066617fc2614287a2e60ccc23785ff1ad23c642c9841284971fac3f083dd082a0bcc143421f8846353a0d5c4610a4e110c90790cd0476047c0c5957b2b064864a4d41299d0a04a20a9ca492b2628ea08cc1191c3e449420c81a50356075c10f824b02a5042e242916908ce05dc2eb810a855f2c3c2d68d12853f16dc55f429d88de08ec8b9893f134242e42258d95012a27fa14cc5ab17a10a5e23884ac852b131453542938b562352147c5ab01e1060e209876728b6060a144c4c508a6179c2fc843505110a2e3b3811a851316ac86842858552124a141c56d02e5025610783a5012a10aa132d33504c61b447c14263888e542a122c43b06a9090e22a90d70ffa1ffc8118233061a08c211cc455046f17bc98a40318ab200c20b3cf9709163e22034c011001a073a018c30102ce0cac194823700d2052c0184223844608e414e828f1f5508e67c882971ef5088e7ed8f8905263e92018c1670656088c95d82370da24174194955d0cf650e4351918109a6193c0184223846e059c195905d0da20ca4034823904ca098c30d800d0512026e111809b052e0a84731409b9f560a547444069a0ba) (ReplayFast.packedGroup 6 0x17ec1058443014205141fd814919c60aa44558bd902fe4d4405f814a829303c470588452052237c17a8463171241cc0a49350828b14942fd803f169a237c57f40a1806e057c01980d9186a05b41fd84430142364c66b85e70382078c05f9351179502861fd845b0bf6069c07885e70386338c5ec80a10c0a169c0a285b31b11070e078812d034e0fec22d85fb038625fc5c480610b4e05142d98cd08387069c2f383fb0886078c5e8416d806e00cc06c816d1869069e99a80f082db06340b68cdb0386069a0f1c43d0552116c10590531106222c44687f30fbe1e0c19c88b91c22086a0d3c1a71b31070e2ff8582834f17a42fd848682db03c499a8bd082a71a4c0f6414ba65a10fc36281a681b3057c0e185e502961e142fd80330a4a0d9c1fd846306c603640a9907304e60cac0b681e31156330ca578c4e83c714943688b8d16f6358c36283dd1e5d05b622d85fb0bca382c3468845109240a43c082f50a4a1b440b68b670d7a4bda0b6c6c504f60bdc78541538026054c4228e0a82a7149448290292786054a0a5c0330386057c01b80d902da14941b383fb08c60d8c8398273065607a436886bd0292052c74f84ab296a2f720b6c01303c605b49b393a117fd078e51b936716a505b652682fb14b1036601981c30a4a0d9c0b683fb01b208620e1c03303c6070c0af823f07f603642ac8bc91b22179c125855d02e5092e096845b0bf6082c302884508821dcc03041d78b66361a072c5b3199d028642287b51086408c21e953f043602fc05040d9a49a05fc9a880d901ca075c30b809d03fd091e0028230847f00cc0f1801304330fec2218463066212320f1c1c30432078a10ec5550a1908662ac814283c700cc0af80130286179c22d85fb0aaa143468e8f870c0a063c42284a72052078cac98aaa83eb1d4c9bc41e3944a556453641c38066057c01b81e3038507b6435959283c7078c2ac83fb06c630645f28625295d07a661094af17d9078e61792270026078c2aa8a5717f250f49918c3883c7004c0eacbf904b630e20e1c033006e30e456a90c308c618242478be683830aa40fa9592834f220c44587f30fbe0ce4a2582c6831b002459f41738b6635fa0b7c4410bf64eac7c38605212e00120b6ce31098905a62f48b5e81af00245a6403580122b5a019c0331b32057c0b4803702da05bc0198d7508b617ec0968039086a11e43fe87ff100a408c3da87dd105e08cc3058e0b020a041c14c85e9038622847f78151006a05cc3ce87a10a161e4411f88b901ad01862f4845b0bf63e1c9d5860500c204144229029031900ce0af816f006e05a40b681a7006607042d9855d1b0d070622d85fb003a091c21883d9158a0d8c6b140338072434c01941ab8472090a019c45b035600cc5e441ab8aaa50f20d3cd790bf62eec2ac82191add0636829821c82df00dc0af8169184a30e42298559006630ba0b6c18d0bf605bc0b680531c62002459f8b331c16213c403946715d506360c68c34833711cc12687fe831b05bc0b6ce3102d905be2ff8767065e3c920b6c053028505a62ff80f100261c0a0afc02d19d905164ec80a502c215f410240a182c2028209dc4590bf6179c3028f87275621140cd87b5043a02d470b40958686112c0bf9351034e07a2016c02d012a00dc602815f027605120afc037005a0254602815f098a179caa3884320464c1c42283fb088605b40b48b9882db43bc1a18cf682d333dc0b1c17f041a0fec221845d0686227416a921882bf00dc60281458bf6328cab88d1682770cac8ac41338b7e276204ac037005a30142fd85e71a02115421a83052046182c11981330b56025421a81d11732265c689800506c61ed41d08cf6812b16ac2d38d13092a13145408ca3275a02546854133886a17ec22a83052046182c11985e7041600b40e88605048e21141e583d90f6a40a43b9800526861c145cc844b02fe4c7c67b400580c2001410d413187f6110c231848d065605fcabd816f29da051425540a187f6110c1188233031e04040ff81e9013a028421391f1134102562d985551a1100b66768037005a2c3c04a8009180a4cd42fd85b70886179caac8605108a04c41958cf707ea06345cc41318b6e17ec2f38605108a5564221813106860fd48778b9f0b3a2df204ac095001205a45658b15161a17e470585e5108621148119029260e2c1c09d82b50d7a12bc1d540958266110c04a8013098a0abc2fc815f02c62ad471695551086211438290230f6a4c1c4e38b0702c243da0b1c15f0266025400982af098a110c0c9816306860fd44d38845108e1ec48778a3d00fe2da20b1c193055e17fc0e48edf0aaa17220afc133012a13142fc8013055e2b2c5278b550c12555442288470e0a1ed43d889c717be0584205954b1801025622180950bf604ec2db85e7134e5564422813106860fd48778162826704cc00984c5055e17e42f38605108621148119029180a4c1c67b8b0f0bce449c203874d0e0a0eaa099c0950bf604cc09dcb152ae22bc2099c0951a2e16746514131993e167467e40959596302c4598bee805b00dc6808b0f005a301201cc5e7225900de1808037052e00e40988ce922be33bc0998b8f0bd2551c423877f0b56314481c8ce719e61c7404a4133806e0a5c01c813119d2159c14b8037007204c4674915f19de29e464e8133171e)))) (q (q (q (ReplayFast.packedGroup 6 0x116c2f48f87031e043401185ff136e045e1fd8210803b15d407185f9003a331a086c34f002200fc2fc8575006e0434a8c81172716295a08bc34f002200dc5fc410d8bd20d3c008803f0aea00b4011845b021a0d0c1fb811702360a3c7168f87108a213c0c787b5100e54dc2398161153a110c252411b8aee4f2a08bc5e90aea038c68e8a72821b116c2f48575021a0a3c7c3819f152d044e2d580a0821b17a407fc5ab1a3903ee1f78e8e800b220c44690230f0608c4811820b0466050400240e58a7230ca06bc20703fe169ca7540118046035c008409587ee0252071c5ab19b503762f38605212a05b206bd3330e1d02862fd8605108a082c220877302dd01767168b868023008c00880a101c605fc02e80dd0b4e035c9298a9d051e028c22f9043244e55ec26680fb0baa04e400782b310ad028602e80dd0022008c929810d051d017606e85a7002208f401180a1089605fc071870f07f6117c82192272af613340ba85d502720174007842710ad028600880dd0142039401185fb051e493407f93892879039601185ab01e20394086d24d01ff085c090855501f9028611e8bf916be4e343dd888f0141037606b801101ba03fc54e802302fe489cabd88870da2010448280ab0a1e3d4a07fc0dd291e035c0118a9d08860fec07f85fb0c0a21144278a470f6a385c814820b088243bc9e18339068629cc15e87f908b22a5a07fc23d14ae037600880dd0e1e008c0bf80812af602fc09b40e382fe112c1a183f702e9037607185fb0bce1814421902301ae004407f80dd260e03c4086938b05c9043606e802307f6110c2fd85e70c0a211408690ef02ea2d9c0fc9056821b109c1c585e708b24eac080845f043252c442b40dd80460fec22185fb0bce1814422902901ba4e2caa08705176601f4aa540dd8046037465e40ff998e4e2c5dd40e3847a075206ec34300fa05d206bc4710e1d0046011801107f61c3a05ed1a1043a463a03ec3431baa01ec0ac4011804600441038181040a11b4387844300fa1b9c8dc81a3216e0c8c21382b30c2e4fd484e942280fb008c1a18dd500f6056461f91b880bf017c40b9276802301f411e80230bfe0044913817f26a2221ca9781ff039e16fc2b440118e1e110c22f802320e601f411e80bd002208642df84ab231e1a8c18181b3229607fc3f183788023008c008818101ba491c7f6830b01ae460206ed14b202a508418580d7a7ea1f32008c1ff002201a47cc40bd8bfe01f42d3823d004602f407885bf0dce46e40e3858f03461c942b440bd8bf2179c3028843108a408c81481e9260e31ec622905316d901f601183431baa119403e844320e601ec0ac8343088619742328c3f13fe4314316830b03a501f62ff93de80f7084c1e8405da6a2489ca978887039d00468a5901500f6073c8c78011249d008e1a78039214e43fc011834f022e00e201ac023069e00e4004805d098a16b400985ff006a41442e28de680bb11b4a298449064e01746ec86c6806b0d3c01c85ff006a38ba02ec449055a0c9c07680bd02360ba432c8113005100d6011834f04aa00e2011c0ff03da050c00485e7006a17e4aa38845109e40a440380d7004605240e194a107262bea011c1ed0012179c07f80352a8e211481488432046035c98380dd07ea0174225820d0686050c1a780390bfe395415981e50046171461f80e303164ca48e0807d0a2a06bc59c405d83da00242f380ff006a551c42290290f6a1b442ff82b103c61af402e81ed0012179c07f80352a8e211481480d7108616ac811930701ba0d0c22183f503350376594932d15e9035e569932d159100d60048143006a2cfc06b8aff0bf6237a05ec2b3021a147c06e80bc8227044c0e541ed8ab207b210ec6850b45008e1a184430045086637187230c1d07b61a78039214e08741a780390dce07b419b848b0aaa17fc2e580af0d463cac7228f5105423224260916b0d4907b610e85ff1e3215542e541e981422f7203cce7b00f239f44918a0683c72bec8298abc8393179c3be90f0835f39ec2d48b44833743bc1664195862e51fca02411b864e0ab422493b481ff0d3c11e80388173179c34985ab0bf21c7407f40998b56018201cc15f007e00e405c819b006e046c1fa8343088615d404c411b835e0fd422e84430aea17fc99a86990bce2b542e28e73032a046c0f286d108b621147c39029031e22043a984c1038714ec5a141af832a210c8118ad5279628c20cdc0b9007e057c01b8ad508b6066a0d3d3072046210c96e419b8aea39cc2f38f87033e2caa0cac5f90aea39cc46a40b9807e00e40af8037017105b661c959317f102e60a280b882973ba476c848b1dad02e600484430bce09c4422884720521ec405080b906860fd48778bf916be16b499a941302c2295c3ed866c817315d42ff85c50b5a072460d81951dbd0286ac98c3880eb18b405c4039807e057c01b80a100ea2cc456a85ab007101d60b6814b028a05a403a416d829612fc28b8c248297407400440a1807e057c01b80a1028a028422d85f90aea05245a4848115f905262ff8b3715ee179cac9888d105e06bc30241458bce145a050c0a115a22b240cd8ada8143179c1388845109e40a440390d71856564c5f9403f8066036405084c5065645640a28525007e2d120a2c18d0ab21312050c15f006e00cc06c8c3508b6) (ReplayFast.packedGroup 6 0x1c2c9b4856311122ebc3bf85b3093e2db2076c10901ba002c01d844506560cec22b83d30bce10ec385936901c64be4441888902c21fac3eb87e90efe4ce4127816916e6042c076820b23d60b8a0b4c4570d2609bcaa882a30732169c040931082172d448af8b768213037406c800b007605cc5c88b970e164da41e988890ac61dfca9194891729037606c800b007605cc195815f01ba118c8398ba116d61af4349826f0c4a098206ec00b00760cac23190730ab22e9206cc00b007605cc12a40558ae202a201dc00b01b2042c718901d007630946bc85fb00aa0e8c6b740558bf634ac35e8e0b10921e042ae8d290de61a54632403b81b2002c8b485e325da036400580e9089a08840b091690bc638c4085803b27a2305a01dc00b22d2178c80e817b1c62042c06e803b00aa301206ec15f00aa303a06ccbbb01b236bc1808b5e81b32e9c06c85ff01ba00fc3b385e70016112422a816906860fdc084825f216a0e020b4c4551fd24c1c5d940d9801604445ab80dd007e00b406c85f908a605a421a94d521a100ee23b803a830710d498b40dda642002a03ec3f700f9003600680dc830306549ae417582860632094c447025103662ba80d882e711140f7416f82be33c20b6c2b9001500d60e8803480730d3c01c403f869e00fa0aec15d030500b61a7802c821f036c087400983a200220b3c63b03110596226878682a7109c1da4111822200da090d38715b1030e2d981808017030c0058bf90bf60044658810d8bce4b6430340d187d24182061c0d1021a002c00881210bf6054c0b285e7210e0f0c44480f10fd2030c64a41658022002c099812082a755c46a3412182423042091c6a30ac90436068801102464cd438886d104c604346a3956102d90436091801101a2043499a86d10e22054c0b2848b0d7e56a20b2d3350da21c4435f870b1f9d054e0a98c68821b03440919335002205d42d3810d0da21c44052820502ca351cab0870b0b563f8c6cc83d3036a358a0b2c1750b4e034408680a5040a048c2239353266a0044368871104c605942d581a3036a1afc91a870b18ea0f4c7f141658da2169c35785ab18d2350c365955c821b0344091933502ea00440b981d70d821b44098810d0796098c0e1825102ce0592086c17500220344091933502e6075c36086d10b56043422385a726a6098c35186cb0446070a098c5b31a69048e0ba80d10336069c09881c702460fe40d78d63192a4194385816e835f06bc099c5fb2ae1048e09981610245071e0eb85b3246a32120e1c5b3190906be0cd800b0241069e0cd81750b5636640d1d2351921066e0ba800b002216cc5d38c111a6a17ec17085551a750606348873f0c3a1baa0bac5e7001600440ba9369111a20bc374818081871c2c21f825107d248d4061835f1ac60ce41fc925683030044005812102eb179c0ba85fb090e351a0bacc1702a62f82050c45b014105be84280c282db325438582511f29059612882648293181409bd077108904c65ea923516e9048661c923517cd034606880110d05046e2fc85fb184d030e21b82510185046655594791a2d04362d98d8281a3034400595bb17f10346add800b0bfe1d9c853816d111e0f5c60240c3879e534204ad4a301e1002e9b885e7001603c42fc809526d22234417828f0c01002e08c8011060208f401b800b0236030c8af8bbb198e50249c640c3860208f408b8036801708f401b830103a2043400580c306e22e1a061c037018617a41f28a1a818700dc5cc847313ea1ffa005d0b9020215d401b822b291e29cc52388a515020f9422984730552472c45087fd01a2030c0b287e105fe0be436a93d926621c5c54b87ef04ea002a086c23d060203c42fc8037021a0a4a08dca8d153a457c08bc3c301e104361f2953081c716ac07140e5842e170a071c3d30591037600c86e701ee146c9bc40d785ea1af4815405b887e016a04ac23d006d01763498a62803b1ef49e54011869e004401f85f90aea00dc016805d2a32179c302884f100e007486b8c24803b0d3c0088037007e17e400e805d16be179c2ba95190c0a21148148023012a04c40f44095869e004401b8023007e17e400e805d16be05fcabd9227287e410c2f385752a3218144248781108a40a42ff8c2f01ca1b4435e8f530dde170c27a86d50eb901761a78011007e179c2d5805d01ae0d3c008802d08b6007401f85f9004618147c38845109e067c814880701ba05fc98c8095043e11cc65e40dd970e11cc5dd405d869e004401f85750bce0a3c1a78023002200b401f80d700ba0fdc1a1801d1a3a291c54e92230e0a254a06bc34f002200fc2d580d7069e008c2f38011005a116c00e803f0aea17fc7c3818f033e045c0bf8bb30bfe0d3c01f857507f622048729217013a08142ae85c281af0d3c2f38011007e035c2ba828e81af0d3c01183fb002200b422d801d1a3a3e1c523818f02fe489cabd84cd110e531c06b405d8bf201740d38a97113e354202ec1a7197900761a78011007e15d401b801d2a3217e406e401d869e004401f85ab003a0d3c008802d0552116c08685e9007e15d401185ff1c5a3e1c4218845109e063c0cf87e10f6a201ca9b847302c2045c6a883f708d253a41368767265e1d8200ec34f002200b401f805d08b6007202ec215069e004401f857501c6017442287b5005a)) (q (ReplayFast.packedGroup 6 0x63c0bf846907ee053c02d927880432d6c52184ef1771002600485e715a228b43c28b088027050c009800a801b008c0068021000a2cc2006c02d018e028400580050bfe0d3c1e180f104fe0ffc13c8268800b0284006800500260186192844523721b9c48c8dd902a61b1a006c0610022003400280990172179c04a91b911662fc44d385b7108e55643d88cab0e4e310c078819300fd025600680990172179c0088005182e16dc4d39559108e349c3d88c6f00fe064c04a40b9813200445488a510b3a29aa04cc00b00222bcc5928133159900360068061847a0012006c00d000a16dc1f58060801b031c006800b01710036006901d021a17ec06a400d801a026405cc143022d0266063800a801b001404c80b9001a2abc56d8a2126462b22006c0b90bf62d242f3834f000a0f0c0788219001a1554a518607108a40a4060842d20c503060028463080202bc8c7848d095604cc56e40b9800a002c04cc2ad064a111484f91b90dce246443f8dd90625021e008800b15e62c74566891f1451001600280090ab200140438023006d021e043815f000a074401c85e701321264608409994a22a44068859d0529021e0028023915a4da2002c0232a1e008c01b80c70009008e00280b90132008c00980c1010e057a060c0050132008c00980f1017200e4060802300260324078409981722c3c05c8039000a026409684c50183228c1e18acc8133030405c8039000a179c04c84c5163e4da4446882f01ae2b5204cc3c3156e2b34462809881930f0c51440c1969202e6002802d002603c42fc80c10172225c0af40b98bce118c016801301e217e406480d90f0a181c4248781203a0f0c5f392f701721af460c8163181d03662d58d1d1871032680e802d002603c42fc828f155603241fd817f20e6058c9a8816529da0b5c47e87050df60724a3486bd0aca2982064c3c31519030600280c102be00b4063c013022d030600280c9018200b400980f101b22d7a060c0c9005a001400980f10bf2179c09084410412036406d860704fa211435a86b90f6a40a470b89c72076031c06081610e0a0f0c07185f90bce181c424878110861a2c38380dc81c724743b9954b08ae248206ec5070a02174c3d3828281b7179c22283c32a8e305c421884507f61fac877833906862fb4610871d0c5103662f380fe819303240168a46819300b4002801301e2032406c83c314a20fec2f384452a8e2114877834314a602e452540d9805a0014009803301e10326016801301e22964019c45b078600ca02dc3430cba0324932822f02f100160028037001600442ff805b025217143888e730e163d5a02dc0050016016c58a8ab515e24c8ca878a2680b70014a87800b15fa001401b80d90016004409285e70d7e564c154888314625054ab8805b0ba217e436a92d11582183c3938ab881b3002c5818ac52542543c51a40058016001406a80d9162a04cc57840d98016008c4518a30800b002c06a8005161d03560058ad4800b002c2f380110bf6116c09280d5156e2bcc592800520a503560058011024a2bf422d85fb0416179c1548b49114655fc35f959303820914441888b111a1efc3f981410fbe1e0c119833d05860414083825306a6142caa280d480474cd401140d78bf618142ae850c81a3051452840c382a60922056cb83198902a61e98f3281431564011c02d0012050c05085fb015205d45a6802307462c82054c02d004600241e18b1e814300b4180800900462b340a183c315ad021e1e18b1080c351f443b403b807200dc56640338bd2044a016c55d00164c84043803b005a002c0b6812d00660cac0b9846320e601846908d39135a04c409d40618bf600ec2f490ab20c900ce0b680a102be02a44e58d6d1a5201842d580328153057c2fd93c50b5600fc69c89ad048502866d78d6a810f00b41808c2c805b002c990802d007617a40e885b3010e02a401d802d015a021e0058463065641cc01d80870222305cac780d70ab2303a043c5b300160cac2228463091a0f2c01d80a1018600ec21c85b300160cac2228463091a0f2c0b9820902da394419d84570e16419443b8e5f1106222438c871b02d605043f987e90efe0aac99c874701a2021c31f8588814316cc01d85e9077e0284061c6912595028660593711a3500b601d85e903a216cc061834f006600b41a5884f100e0284005834f02223094499803a818716cc01d812d0602030c9e280d902be34cc4d4806081b300ec056c5e90b6602b2061c5b30c12211481480c320ca3032061c84f100e04dc86b815e815b17ec0a440a98142057a01dc00b00760cac22280ad001600ec0b980c31ac6111419585e708c641cc5d682270676038c385936917b2220c444888d22be1fa44178b652672082c2fd8459049e1fcc153879705c6039c06d80a90b4a2f1a061c03b0016111419580c3015b02b40748221099205340bb810f0229030e005803b02e6037407680c326d21af4445878125ee2db2061c0ed0bca037401d833b07a6036438593690d7a4be44418889111605843f587d70efe1e040b480c30aba2dc206cc0dd07a60cec07685e50a4a0d3c06c800b007605cc222832b0f9210ec38580e30d7a220c444888b17361d2c3bf878122be030c1278b55172a082c22c80a516d218943f98633054e065a076c0dd001600ec0b980ed1762) (ReplayFast.packedGroup 6 0x14a6e4031800a00c200dc005003504360028c8682170014a834109800a5412083c00520b904160028b0081ff001454c40f9800a2a1207bc005155903ce00285ba81db00146cb40e9800a3492073c0051b0903960028d8e81c7001461b40dd800a2d1a06dc0051a2903660028b6281af001460f40d5800a3052068c005196903260028a8e818f001459140c3800a34c2060c00514e902ee0028bfc8173001457640a7800a31b2050c005189902660028bea812f00145df4095800a2eaa048c00516f102260028c8c810f0014532407f800a28ca03ec005173901ee0028d9a80ef1b3c259406181f24f2202fc5f32086005a02bc5570edd01563919490809b29fc5438a7b149e29f42f586bd08b23bca025c04b16ce033c5b9404b81960334623403d800a2f4a016d5251e31005e00b802d0d45005e00b800901e21c442de867107fa1a9201cc03900ae3f547ee8735200d00e6382883f1faa3ff439d8fde805b156c00b4019800a5414a6b4017800a5414388867880230064264800901e2113400b82ad08be00443cb879b01be185c0d4800901e216f402540178032016400b401f8e1631a200bc005009a00b400c84c9001203c42318727007a1c44a82801f03ba1134106859107c2005c03b401f801203c4393801908c609cc264901d089a083429383cb007201dc00f8054807300140d98039013e08043198161191a31e463685eb2615013600480f1009716fc01ec0050e22541401e403f836607e403980f3044900b60028019001203c423187112a0a00fc01e85bf02e200b48a8403d800a00f201fc005001203c42318763113a0fe40da83c5232e05c401ec6a3190e3d7a01cc4cb013e190a016c44d0baa15c41148796803300e415693b3001203c42de80a7089a002407881b300320834236802d0b4100e69d9800901e216f40538535005a17cc2de8615089a1c4411281612036029c0d9901d0ab64b940d8837d0e2e1d5439187530bb61e5c3b6937905a60b3ca70866107961a2401c804d0e1610bc3a0887510fa1f9c40383cd110a1aac60040399a5a199c80e874110ea40a401f402d83660e72009c00518f21a4c6b14009800a00249b9805e801300b402c802d0aae00e40098009007a012c11e804d982211546a3830f1a75012e8a78d2b1a660ddc694403f9ade52cc6bc403d8ab600b2004c00900b200b2004c02d0e22004c0048914807300b400980098aea083422680a708ce1b1c00c8008805b00146a28005005a1c44a8284470072542c01980232a0e00dc1288f85091600f201cc013005a15d40304037800a324a019c00519b900b67178013805a00cc009937319d9004e0198059006600b400990390be64dcc0e89173217211bca4e8535034a0ccc08e83850ab600ac0be86d10d5e0e448d28f9d1f8204e4026804b0ce639b47de8f83052200e2009c033005a00dc01f843526e6004c608403f806600b49b98d2c806f00cc9b9802d151900ce002802d006605bc03a8a84806700b401f9173217211bc019803720e604fc19840378a6a00da019c03f08de42e48b985750066112c09f812a80670014019803f800a00b401f8d45186e2aa46b092270206363c6cd939d0d7a1f0c3c092f7192501d60028088807f0014016820d007e111c6a2817f02c602448c393511b363374153870529c500fe002802d007e017e044802280b700146bb403f800a34c40028435151e004c60a403b800a351201bc005196a2a3ca828d4d05524d9c71d93f11a7d00b6016803703b240e41a781d1217211bca4e853506660e142ad8127072200ac0be91a50272012c02687110e1639bc7cf8fc30c663efc339803989b2017a01bc0051a2a0014016834f0067083481c917308de0694011945904ae111c0198535012e4174368842b29de1c747b34033800a35749b38535198100b601b802d0066156c1f2870b1872301461686dd0b5e160201bc037006611542fe843b12da51e42f581191a16536480e8ca2806f00cc016855b0e160f945558aa10b5e1a443a3877f1502200436e4033805a0164016834f0cce1c4418d843b203a35e46b7939f0d22156c6b5402d800a34540028023186e0014a8381030ece118c0198447069e15d41068037005a17d48488871240205740bb842b00ea15ca016c005005a220c811939d1ac100de198889c8067116c2fe820b203a00b44418889111e408c3f087e9273a08d40c78033006b00146b04033800a111c385843b0aea08341fc840f0ff20a9c2158349006605841b083e9192500ceabd820303fe037c072402d800a505c8434023800a2aa2010c45327824f2a009c5fd28f10046192889c801b1b9c2369480801711241fb807b00fa0d0c90c8dd50175002607b800a800b0024002870e801746e437380c2801302840048621001a057c004801100760a240054011801a00240af8011098a4b74386815e802317ec008800b15e6227c5144009801200b401c800d000a34b2004c00d02be00dc0028009006a303424d8a8a801300340af8037000a004c00480331849004e0068005007e13140058b1880130024006815f006e00140098b5b148612fc3c24013801a00dc80e8098801300340af8037000a021c01084c5000a003401b80090bce551c42190230026046c9f38c25089a1314006815f000a116c4519307275608c45458a930202))) (q (q (ReplayFast.packedGroup 6 0x422002c075042a074400289c6809301e4003c049000d002ea29800a8093039c2af80491786014c0738aa115b2155c6bf405381ce125c36a87b70f0232148348d868093001c02c80e6800f35ac07385571b0e001c2298092800f001c684401188f21ff410481410bde0dc43ff87b52046368c0489026800f039c029855701ce001c024847100aa17bc2f58bc31b22017c196801100360644a518d5880ab012422a8007262a2aac9d68d9080a7014c2ac8d7e80a7012422a8083000d012611e8c2c800f333c029823d01662f0c616845500920ce423880e7025a017c21a84790ffa1ffc81187eb0fce001c00d91b92a7a1c5c07883f12946529c6ac400780921134106846d055a504c07a8155016e4fe416e80070c8e015407840b782c20ce482292e329b634d2059c0b300a5001e22a8e25260e3564003800b15c902ce07382150aae0382029c053199e039c9818aa080a72f0c219823d01661ffc029945714a9014e11e805326422fd2029cbc301ce4c840298cd281672f0c05980b72642334a05bc0b3047a4c84073805317e902ce81480e7155656fc2ab8a9e80e302cc8048071201d02ce059872b0e6e4012059d00b0e5a3ffa038c7312005001e1f78d5920a208345e1807121ea361c0388d590ffe41441068bc3000e1acc2ef85d908920ab43da8e1706ea02fc6bf8ce505d501c66ac82ad00e230b204dc0cf1792032c66a400581ba001401d4093861e35fa03fd28b2a8501b6245941e80cb4cc42de8549060d00460788011033e3562029c455086a11e411c87ff205256fc2ab8ccc80230044032806d062211543fe87ff204640a4a9e95bf178a36049818cd100a61afc7eb8d3680db115455d809b26062c6ca6c8af880cb03c46d180288023004407880b3005100fe81187fd299100a62ab801a8023115411b85ef025a00444678b3b15f217f40608dd903562c2c828896d163500461b58435205256fc1f890250aae3602006c011007e00dc014810d020e0194006807b0d263c6ca0d95a6801b01b40b782ad001901b6074846305de09bc1398f0080cb008c001848b064a019406a8d0501d1019603d83e9008b1a4c0434011807e00dc0148011021a0fe41bd8045266203c40328003004601fc344806d07d2021a03fc02300fe0fa4036c09500da035203fd54900f50196011807b00ca01fc34983e91f6501fe03f802280cb506c032807f812a03540b7806da7961efc81480da808b041c014803707f21d4c03d82b90002011434486a321fa506c90686530ca201b439a872f1eae3bec289829b1c9501b603f8f2f1dde02dc793404580021a4c796872f0e223d7a01fd039007e0c94083848b006e024c23084ab081a028c0228122807f118401b8107088a1ab424690b929fe0604082401d803a4192014c10d009d004608684c9020e1114008800902fe4d4482183fb01e2037c2eb924d0c2e00a426681ff007e01b40fa410782160434011410588c6122c08740ff8e16351a07cc5bd0401025e04b80c30866025204bc42f0872025a07bc0d5002a025205cc0f707d60fa405c40f7814e0fcc06340ef830e1c440028ece81d703ac35f86bd188d03ae6c886c5189d02b606780ad01962ee2070cbc31afe4e846c340db821240ea067c0cd019e2e1a064cd6f019a2eea017c44905ce00bc17140c18aba0cac2af8112816710cca16409ba6e6014c00d40918bfa091a043c70b00ff3ccca0d8f2c8007036c0438037064a00cc03a803b00fe000c83e408781b60ca4011407f865201fa001c329000601fe245806b8216008a001c325000601ec35f8032800701fc085832500d645249a08489257e48c405980032a164aec043809101963a7a043ce491e5e0a847ae4003a68237ac91892bf25760284082809b03fe4fdc181800280ff0c94194807f01821afc07b407f80d60ca40648087064a4b3491892bf25764d0404d93f7060601fc7f28ed506b6403203fcdeb091202cc00181ff00fd01ae194804f80ea008a020d02b2785005600a81d92a1e008a00ac01503b20104085844708c2433431a8221025a06e48af82570036483c9ca80eb027a013c08487110ad2152c2a6860f0b26059c0df848b03f63cca020c1d90216095c0ec81070da200548af82570036118411d920f03b2047c07580410166062c084806a8167046c2458f1c8083010c020957a802b543c078800901c2537c4b180b30232111c12b88bf002a0882059c0e12a1e03c40048461022e543c0788009203a006c11e80e103b203bc04994df12c602cc07f80f9289a021a059c01503b202ccabd40ef888e118407080ef2a1e0764059802282330384a8780f10012118408bc93f219903be11d80ee81c31184866950f01e200240db81bd20de543c0788009036e06f4070801b03b20464abd85330272045a08dcf2f1c92077c76641178b8a07341fa8116823306f4a8780f1001206dc070801b03b2047c0c5811681df1864110401588c2483c00a90cc816703d406f846101de02cc09680f10012006c03a81178b8a076c0848420821b15740868112822b0294089c76702290436086832b0f9d043608b810d03ce1c442ae8112821b0fec08b81e70ece3f342ae810c822f0cac3b3855d022b1a8c0868f62822704340848fca822310d423a40f389c2202441b80f2821f3c0471e952b05221ac43298eec800b) (ReplayFast.packedGroup 6 0x8e2f88002803b00747dc810d1cd1007606781071ccd00662ab8002802b157c00140138ab6000a006c5150091001602c800380f600dc0028003004600cc87440058006079c0114003a8b2004c0018035008a0d3c388810928b2042c00c848b0151000ea2c803d002a0034022834f025a001402780190006007403280f0803b00740224015802a00a2027c07b264602ea022c0752956030c00a80c7001a034403d9323002600f200ad4590026074403a80530129004e02c812d009e01140438015013201ec096806b014e1c2c21d901d01121af49a588832046022c00180cb0025022e80e8f1d25823c82043c07b014e1c2c06c90ad0141011609684470032036480e806b001a006c24580130172022c3bb8e3e802708548b9848b00060bbc03d803300460cc4027901d001a02e400d814b0026021c04c804501ed021e08181931d6603c437a91432661004e05c821505de189404e819101d2004c043409d8132035ca2380f681373dd470b406580ca16fc076406580ca037c02780df004609fc00683f926e206d400c80030136040c03d93310dea1b5413682fd0fc221a404e40df84fe0fe401986ad0836495a06ec01f021e03fa06dc0cf000e3fca04bc0971d0d0366019920b0005016e5558aa305ea222c3c086bd0046156c02d405d95562a8c17a888b0f021af401184970daa0174376409383220414a8440058602008c0499039000903563b294ba80fb4dc481c807d2171032e22d90d4818b041472240c18c2600c205ec3c1003d003e8d0800f0b3d00ce2af8032816b332c35f955e816739140708e428123391c0488e44814b3a6c74b81071d39023e0478e46800b0eec01e8023000a00a204dc0bb000601ec059809b01b102560028094813b02dc37840298052037204dc0cb05520db204bce8b020e39fa048c1071c810206000913b0e6a1ccc7a84009801203c2031c0630101020e75b80ef1d7502067208e4701b6390a03ec46f077a156c2a681ad0d35019e018805109a1018e0318f3d01be3d1a031c0ef021a3ce2026ce9901de3a72020c0e3008230945f3806714ae018c0488ad507da022c0268bf9187210d498e87ff100240a43d8934b185e504c0b081eb0ac20412031cb5f01c6019c61c8a572742018a026cc3900ce295c5f38041184a038c0268ad5012203ec5af404d808230945f3806714ae30e498e826710050106071876518722f9c0338a5700822b5404580e3009a2d7c72793a1015e1584617404d80b2038a020cc3917ce01345fc869301c648d435f8c1126e601045af404d81c61d940718be725aa01346028c1b04de118c9b7827309061c447d740678abe038a031c557185d002e232800a80c30f64088405b816e1bca019c0c1006600dc21f807b0d261afc02d935901c9016e02d80c100f600dc01986bf0d264cd4020803c80b70304019807b0d7e00dc18080e300b60fbc22a81110bd61564072404d888a4ada00bc0170ab600ae0fe81f1002e0084015849705da15241ac402b802e155c01080170eca00aa01dc0b7155500ae0fe802107f648e435180310e221a8c1e380708043008403e8dc7005607c40fe81f70796074401d8ecb1ea23b840a8803b010230945f394671006200478d87d90efe020c15282a305de019c02680f50341013603381510f561ebc3cf87d31c0a1d041cb8280805f4d84974402b80fa00ac00b8557247100ae03e81fd005e00c4700802a805f01f4351402b805e01f400b81f103fa157c01883c7000203c404b854b005615ec0838eda805701cc055802b078e00048208edf1d723c1c05e8e9b0332067405a824109f6018a018c09d1e8e3d4406a8f3c805f01f43518031002e07f42ab9239014a01340968061009a04b400b807d03fa155c91c86a301363d4479e80d5005e3d1a04dc04d025a005c03e81fd0aae48e4351809d005f50640e881f703fa15d40628113002e155c01881f1073a18442a1854907fa1654041802f013503167468e9b1d3a03cc74b404d802e157c0fb81fd00fa1a8c00b8557247208ac01881f1155601348ea872707fa0d3c05b8ecb1ea23b847848f3d0482019c8d6855700c23a7452380c51545044e6e08ddf1bd203cc6f3404d8aae168c8dc839d0a9615248d080830cc60132052cf5b1e86041c7b1409d813a03840838f38813b3d1406d8f3a812f3d442bd8ee080fb156c00b403b817e02dc5f64031802e017c0fb8147234900860f89172802f00c481c803107ee00ec01883f900b60dc404e80a500460f2c0fe803107ee0fe400b809701b203b407880211c5e01f2076c4c7060d02f6820941903c1027601b803107f209fc05e803107ee07f405f871102121a8c7fd403183fa044c01180a5022a0fec018809d0e2204247e380bd81ea03b204ec113004602943518113004607c40fe809d017a04541fd8031006e003491890ea822b044c08a80228227044c1fd80190916042a089c07507f9001e2718006821f1a54003410d89ca001a083c4e1000d023e0478006820b16e400340f58b5e001a077c4df000d039e26e800681c3136c00340df89b2001a06dc4d7000d035626a8006819f139c00340bf8d2e001a05bc691000d02ce00a80e281270054a2c4091825a017a046c59902b5020e19780c1066901e6046800680ab001c25e8f4280a704240774005800a1eec447903b00ea)) (q (ReplayFast.packedGroup 6 0xbc00e400d8016000401c8215006a00f2005c003003600e4005800d064a1a8c72380b7017e36446308025007500360058003003600e471e400b800600aa000c00100220262000c013007e002c85382ad2372528c373846d0002040419190b7234200dc317400188aa4f1c11685cd031e10cca6487ff10061ed43cc821b004e058401c80010035002e009800d002a00940058d91016e1a8c75d401588aa00cc685400d8456003400d8031020a00e40488e44801b005425980070d46152c023800c802310cc008400b9136002a01ec09b001500ee29e800a807301e400540358192002a019d4830015005600a9494806300543e2402fa742002a016d323001500ae00a80ae804f04d400540258206002a011c0cd0015008600a80fc803f002c00a8079015e393c01b80c48017002c00a800500320174523400b802a2a7400a80190016006c5558aa3218e56fa005c015001640e400f823d0e29007e00f8015001640e454b401f802a0f6400c8aa3003e17b40c18aaa803f0054005903908e2017c00c8aa31556290422886bd003d002e00a847100be2aac00c8aa300160dd451b400b802a00645518aab058a29cc2f695bf111e201ca3395b321ae002c01081bb12da2972010c0151556006455195bf111e201c86b8a4f12da29e2005c0150042002c52d4021802a297a00fc01500322a8c2f580608003000404a401d800635ba00bc0150006017a007c015015a025c5514009878e00c42e3800780921a8c004804f0a9200dc0034009806e0024024800f1c9d00260f98008800f009c01b80330a861524003400f9ec603bc7a740078eb600940c240018026003c25d804320820f1c00b80090032001c00e80730cfe40f400091b9003e3b7c2608f070a960e5c2c68cfc803f003c25d8043002a03d40784017802e0f12007c6a3000e002400c80770115002601b8007a14e00540038023006600242a48dc70026011a004d173000e00cc00180210406004c9b1946300e61d72003c009007a01646e380070eb6009c27e93f5001d001e2a48006801f441402480548013013c021807b09760d62003c02b00a9000e0038045000601240048dc7005a0152004c00900060124003802d00c500260408002800f000c02486a300060124003820f29be003c90740078006012400f8045001200e43888015006a48949458007083e01440ff8069005e003e00c8084800f000c024801f008a002401c8711002a00d4912928b001e001c24892b7084a01440ff8dcf00d200ba01cc44300fd00be727802f2a6a0134041812f221900d6001802b803200ea00fc3fb00061c4400a803509160124015801f01ba3dc200fc7110d4600e400f808f221900e63519008806b000c1fc8007006601d4a2d806527ea014c31385451bb20712017cf5f1e9603bc727400f800600dc853400988363552001c035005e001c00780150012005c0228053011201ac00191f91b8e008c2228038808f48e40184039802a03f436892310072088c02580a0807315940754035800e005400480890046016a017c00f002e0232007c013001e00b62a48052801f001c00c800f001a022401a84a30962015c10383f927ea01c2003c007001f004c35140078026001c00780430976011a007c0190a0a48e2003c03907f6001ca6b8007009e00b2003c03907f6001c91d83f9009e122c03d85d5001e02f401c83fb00d9001e01c8067012a4b84017800709163dc2003c04f0026001a017c03907f6007c033809500720fe4027800d23420feca9583c1091611fc95f8087005e4d1c16a4067809e00342cd80748073027401c8023013e01ea01cc04f040e08140d9809d02b2084c00990bb00ce00e204ec04f040a081c00c871100261dbc04e800c813f00640278207040a06cc0ac82130026019e85d8067001901be0378e471ea2039c7a34099802a03c204bc0d31485004622a8010810b151c042405b80b6291a048c0371c9d023602280b081030124351405180661dbc02885370a624a442f0861f0102055c0278572810b00cc2f091130c3e12c2040c05102ae3f4ca9640698066455c2a188928077142491c4039812e036c7ff810d1fe1007600a86d1003a1a8c01c8037276e00342a582df0d4602440528081013e04bc01d401d8d4600e401b93b7000f00747dd8fc5000e39aa01cc0150d4600dc03480a3015e00ac6f1808d007101a60518037010a1a8c01880af005612ec2a180430132083c214842526b601a2051c0af00560214351803704064d8c0398030813f3d440038f3c80df02cc06780ef1e8901a603780690155020675a8eb9020e3aea033c0350b2d011e02780308087010c023804f00e6027c35180308087013c00b80a70086080c05180670b361a8c040406781461a8c00b80a3009e019a053c015002602aa023c047002a029c00b8f28808f09ac00a80a71e8e1cf4135804f002a029c0238ff50a0a458439c8ff6814f011c039898a81433aa4753873d1d5502762cd8038800703540014099915e000a03ec07d0005025607c800281170304001402f805e000a044c2ed0005017e02f8002810f38ac001407ba5d2000a02bc057000501d672e800280d74dbc0014065a2da000a02cd1450005014e24b8002809f16f400140498b82000a022c765000500f630a8002806f184c00140358c22000a019c60d0005) (q (ReplayFast.packedGroup 3 0x49b88002800b00040018019000a001c00593f52172004c03e854b09620024037400b800242e4237854d0ec5001e0019039000100160038003800a00a2000c0410026000400b80030051001600980028003004c000800383a2007a000c001000a2afc0018bbb08aa00641878bc8800b00040028b49002e2f52002c00117aa00141f88da32a26026440188010f321ec400980390126358ca518d17004a009a002c0051af1000600080130032002c10a8021008a1b4c05b8d9100463a92005c00d08aa00cc005400d9ade1b4410a800f00423a7c01780b4801736440168cd48003004c00c800b000235e4000800d0036) (ReplayFast.packedGroup 0 0xa)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30491 : (runProg 6 (evenMask 217) (s30491,get4 s30491 0) p30491).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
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
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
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
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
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
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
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
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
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
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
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
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4021 := (m.poolC true [7, 41] [16] 0 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4069 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4201 := (m.poolC true [14, 25] [16] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4205 := (m.poolC true [14, 26] [16] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4217 := (m.poolC true [14, 37] [16] 0 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4393 := (m.poolC true [22, 41] [16] 0 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4397 := (m.poolC true [22, 42] [16] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4425 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4429 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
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
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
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
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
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
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [12] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6337 := (m.poolC false [15, 57] [12] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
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
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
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
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h16 h24 h42 h60 h62 h64 h80 h84 h103 h104 h106 h120 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u40 := (R u104 Z2030 104)
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u127 (R u109 (R u103 Z2422 103) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u63 := (R u127 Z3211 127)
  have good : Claims4 f s30491 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3616,Z7830,(R u1 Z3 1)⟩,⟨(R Z613 u80 80),(R Z4608 u120 120),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R (R Z1463 u84 84) u124 124),Z5223,(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,⟨(R (R Z2456 u40 40) u64 64),Z6374,(R (R Z2456 u40 40) u64 64),(R (R Z2456 u40 40) u64 64)⟩⟩,⟨⟨Z141,Z3868,Z141,Z141⟩,⟨Z962,(R (R Z4819 u42 42) u106 106),Z962,Z962⟩,⟨Z1639,(R Z5368 u84 84),Z1639,Z1639⟩,⟨(R u113 Z2614 113),Z6849,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z300,(R (R Z4162 u42 42) u106 106),Z300,Z300⟩,⟨(R Z1173 u24 24),Z4961,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R u104 Z1855 104),(R (R Z5535 u42 42) u106 106),(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨(R u113 Z2939 113),(R (R (R Z7411 u16 16) u24 24) u80 80),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z499,Z4346,Z499,Z499⟩,⟨Z1355,Z5090,Z1355,Z1355⟩,⟨Z2210,Z5755,Z2210,Z2210⟩,⟨Z3335,(R Z7506 u24 24),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3651,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z718 u80 80),Z4734,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u93 Z1489 93),(R Z5254 u120 120),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u113 Z2509 113),Z6546,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z178,Z4014,Z178,Z178⟩,⟨Z1009,(R (R Z4861 u42 42) u106 106),Z1009,Z1009⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5422,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R (R Z2678 u84 84) u124 124),(R (R Z6943 u16 16) u80 80),(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩⟩,⟨⟨(R u103 Z342 103),Z4205,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1199,Z4985,Z1199,Z1199⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5588,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u127 Z3038 127),(R (R (R Z7431 u16 16) u24 24) u80 80),(R u127 Z3038 127),(R u127 Z3038 127)⟩⟩,⟨⟨Z534,Z4400,Z534,Z534⟩,⟨Z1385,Z5115,Z1385,Z1385⟩,⟨(R Z2238 u111 111),Z5974,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨Z3415,(R (R Z7577 u24 24) u64 64),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3756,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4756,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u62 (R u29 Z1510 29) 62),(R Z5313 u84 84),(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u49 Z2527 49),(R (R Z6783 u16 16) u80 80),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z249,Z4066,Z249,Z249⟩,⟨(R Z1116 u24 24),Z4915,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R Z1788 u39 39),Z5449,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2750,(R (R (R Z7081 u16 16) u64 64) u80 80),Z2750,Z2750⟩⟩,⟨⟨(R u104 Z386 104),(R Z4239 u120 120),(R u104 Z386 104),(R u104 Z386 104)⟩,⟨(R u29 Z1267 29),Z5024,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z1975,(R Z5621 u120 120),Z1975,Z1975⟩,⟨(R (R u60 Z3074 60) u64 64),(R (R Z7451 u16 16) u80 80),(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨Z557,(R (R Z4486 u42 42) u106 106),Z557,Z557⟩,⟨Z1408,(R Z5144 u120 120),Z1408,Z1408⟩,⟨Z2286,(R (R Z6174 u16 16) u80 80),Z2286,Z2286⟩,⟨Z3463,(R Z7655 u24 24),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3818,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z928,(R Z4790 u84 84),Z928,Z928⟩,⟨(R u93 Z1582 93),(R (R Z5336 u84 84) u120 120),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2574,Z6812,Z2574,Z2574⟩⟩,⟨⟨Z282,Z4123,Z282,Z282⟩,⟨Z1140,(R Z4939 u84 84),Z1140,Z1140⟩,⟨Z1832,Z5494,Z1832,Z1832⟩,⟨(R u127 (R u103 Z2830 103) 127),(R (R Z7301 u16 16) u80 80),(R u127 (R u103 Z2830 103) 127),(R u127 (R u103 Z2830 103) 127)⟩⟩,⟨⟨Z459,(R Z4294 u84 84),Z459,Z459⟩,⟨Z1330,Z5067,Z1330,Z1330⟩,⟨(R u104 Z2067 104),(R (R Z5688 u42 42) u106 106),(R u104 Z2067 104),(R u104 Z2067 104)⟩,⟨(R u127 (R (R Z3261 u111 111) u125 125) 127),(R (R Z7477 u16 16) u80 80),(R u127 (R (R Z3261 u111 111) u125 125) 127),(R u127 (R (R Z3261 u111 111) u125 125) 127)⟩⟩,⟨⟨Z580,(R (R Z4563 u42 42) u106 106),Z580,Z580⟩,⟨Z1424,(R Z5195 u84 84),Z1424,Z1424⟩,⟨(R (R (R u109 Z2328 109) u111 111) u125 125),(R (R Z6313 u16 16) u80 80),(R (R (R u109 Z2328 109) u111 111) u125 125),(R (R (R u109 Z2328 109) u111 111) u125 125)⟩,⟨Z3536,(R Z7722 u64 64),Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3620,(R Z7841 u64 64),(R u1 Z16 1)⟩,⟨(R u45 (R u29 Z628 29) 45),(R (R Z4654 u42 42) u106 106),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1469 29),Z5230,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R (R (R Z2460 u16 16) u40 40) u64 64),Z6414,(R (R (R Z2460 u16 16) u40 40) u64 64),(R (R (R Z2460 u16 16) u40 40) u64 64)⟩⟩,⟨⟨Z152,Z3876,Z152,Z152⟩,⟨(R Z985 u84 84),Z4826,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1647,(R (R Z5378 u84 84) u120 120),Z1647,Z1647⟩,⟨Z2628,Z6869,Z2628,Z2628⟩⟩,⟨⟨(R Z323 u39 39),Z4168,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1180,Z4968,Z1180,Z1180⟩,⟨Z1859,(R (R Z5544 u42 42) u106 106),Z1859,Z1859⟩,⟨(R u62 (R u60 Z2957 60) 62),(R (R Z7417 u16 16) u80 80),(R u62 (R u60 Z2957 60) 62),(R u62 (R u60 Z2957 60) 62)⟩⟩,⟨⟨(R Z509 u106 106),(R Z4356 u120 120),(R Z509 u106 106),(R Z509 u106 106)⟩,⟨Z1359,Z5096,Z1359,Z1359⟩,⟨Z2217,(R Z5775 u120 120),Z2217,Z2217⟩,⟨Z3352,Z7517,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3671,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z722,Z4738,Z722,Z722⟩,⟨(R u93 Z1494 93),Z5263,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u113 Z2513 113),Z6638,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z189,(R (R Z4023 u42 42) u106 106),Z189,Z189⟩,⟨(R u29 Z1044 29),(R (R Z4884 u42 42) u106 106),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1735,(R Z5427 u120 120),Z1735,Z1735⟩,⟨(R u113 Z2708 113),(R Z7021 u64 64),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u103 Z346 103),Z4212,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1235,Z4993,Z1235,Z1235⟩,⟨Z1943,Z5598,Z1943,Z1943⟩,⟨(R Z3049 u124 124),(R (R Z7435 u16 16) u80 80),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z542,Z4425,Z542,Z542⟩,⟨Z1391,Z5121,Z1391,Z1391⟩,⟨Z2247,Z6006,Z2247,Z2247⟩,⟨Z3422,(R Z7617 u64 64),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3761,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z4764 u120 120),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1531 93),(R (R (R Z5320 u42 42) u84 84) u106 106),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2531 49),(R (R Z6788 u16 16) u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z259,Z4074,Z259,Z259⟩,⟨Z1122,Z4922,Z1122,Z1122⟩,⟨(R u103 Z1798 103),Z5458,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨Z2770,(R (R Z7195 u16 16) u80 80),Z2770,Z2770⟩⟩,⟨⟨(R u104 Z395 104),(R Z4258 u84 84),(R u104 Z395 104),(R u104 Z395 104)⟩,⟨(R u93 Z1292 93),(R (R (R Z5038 u42 42) u106 106) u120 120),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u104 (R u103 Z2009 103) 104),Z5638,(R u104 (R u103 Z2009 103) 104),(R u104 (R u103 Z2009 103) 104)⟩,⟨(R (R u62 (R Z3179 u61 61) 62) u64 64),(R (R Z7456 u16 16) u80 80),(R (R u62 (R Z3179 u61 61) 62) u64 64),(R (R u62 (R Z3179 u61 61) 62) u64 64)⟩⟩,⟨⟨Z561,(R Z4498 u120 120),Z561,Z561⟩,⟨Z1412,(R (R Z5158 u42 42) u106 106),Z1412,Z1412⟩,⟨(R Z2293 u124 124),Z6190,(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨Z3489,(R (R Z7672 u24 24) u64 64),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3826,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z933 u84 84),Z4799,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u127 (R u93 Z1592 93) 127),(R (R (R Z5345 u42 42) u84 84) u106 106),(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,⟨(R u49 Z2579 49),(R Z6822 u24 24),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z287,Z4130,Z287,Z287⟩,⟨Z1145,(R (R (R Z4945 u42 42) u84 84) u106 106),Z1145,Z1145⟩,⟨(R Z1839 u40 40),Z5510,(R Z1839 u40 40),(R Z1839 u40 40)⟩,⟨Z2841,(R (R (R Z7306 u16 16) u64 64) u80 80),Z2841,Z2841⟩⟩,⟨⟨Z471,Z4314,Z471,Z471⟩,⟨Z1341,(R Z5074 u84 84),Z1341,Z1341⟩,⟨(R (R u104 Z2082 104) u120 120),(R Z5698 u120 120),(R (R u104 Z2082 104) u120 120),(R (R u104 Z2082 104) u120 120)⟩,⟨Z3317,(R (R (R Z7482 u16 16) u64 64) u80 80),Z3317,Z3317⟩⟩,⟨⟨(R Z590 u16 16),(R Z4574 u120 120),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u60 Z1428 60),(R Z5202 u84 84),(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u45 Z2333 45),(R (R Z6326 u16 16) u80 80),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3566,(R Z7731 u64 64),Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3637,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u109 (R u93 Z663 93) 109),(R (R (R Z4659 u42 42) u106 106) u120 120),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1474 29),(R (R Z5240 u42 42) u106 106),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u104 Z2475 104),(R Z6458 u24 24),(R u104 Z2475 104),(R u104 Z2475 104)⟩⟩,⟨⟨Z162,Z3881,Z162,Z162⟩,⟨Z992,(R Z4834 u120 120),Z992,Z992⟩,⟨(R Z1655 u80 80),(R (R (R Z5397 u42 42) u84 84) u106 106),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u60 Z2645 60),(R (R Z6933 u16 16) u80 80),(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨Z331,(R Z4176 u120 120),Z331,Z331⟩,⟨Z1184,Z4973,Z1184,Z1184⟩,⟨(R u104 Z1863 104),(R Z5555 u120 120),(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R (R (R Z2995 u106 106) u124 124) u126 126),(R (R (R Z7422 u16 16) u64 64) u80 80),(R (R (R Z2995 u106 106) u124 124) u126 126),(R (R (R Z2995 u106 106) u124 124) u126 126)⟩⟩,⟨⟨Z518,Z4378,Z518,Z518⟩,⟨Z1369,Z5103,Z1369,Z1369⟩,⟨Z2224,(R (R (R Z5798 u42 42) u106 106) u120 120),Z2224,Z2224⟩,⟨Z3375,Z7552,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3716,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z747 u16 16),(R (R Z4744 u42 42) u106 106),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u29 Z1502 29),Z5279,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2517 113),Z6694,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R Z193 u84 84),(R Z4034 u120 120),(R Z193 u84 84),(R Z193 u84 84)⟩,⟨(R u93 Z1077 93),(R Z4905 u84 84),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1759 u106 106),(R (R Z5436 u42 42) u106 106),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R Z2731 u125 125),(R (R (R Z7070 u16 16) u24 24) u80 80),(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z4218,(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨(R (R Z1250 u84 84) u120 120),(R (R Z5005 u42 42) u106 106),(R (R Z1250 u84 84) u120 120),(R (R Z1250 u84 84) u120 120)⟩,⟨(R u104 Z1951 104),Z5603,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u60 Z3060 60),(R (R Z7440 u16 16) u80 80),(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨Z546,(R (R Z4442 u42 42) u106 106),Z546,Z546⟩,⟨Z1396,Z5129,Z1396,Z1396⟩,⟨(R u60 Z2252 60),(R Z6054 u24 24),(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨Z3434,(R Z7636 u24 24),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3765,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z894,Z4771,Z894,Z894⟩,⟨(R u29 Z1554 29),(R Z5327 u84 84),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2551 113),Z6793,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z264,Z4086,Z264,Z264⟩,⟨Z1128,Z4926,Z1128,Z1128⟩,⟨Z1815,Z5467,Z1815,Z1815⟩,⟨(R (R Z2784 u120 120) u126 126),(R (R Z7200 u16 16) u80 80),(R (R Z2784 u120 120) u126 126),(R (R Z2784 u120 120) u126 126)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4270 u84 84),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1309,(R Z5057 u84 84),Z1309,Z1309⟩,⟨(R u103 Z2022 103),(R (R Z5656 u42 42) u106 106),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u62 (R Z3183 u61 61) 62),(R (R Z7468 u16 16) u80 80),(R u62 (R Z3183 u61 61) 62),(R u62 (R Z3183 u61 61) 62)⟩⟩,⟨⟨Z565,Z4518,Z565,Z565⟩,⟨Z1416,(R (R Z5172 u42 42) u106 106),Z1416,Z1416⟩,⟨(R u45 Z2305 45),Z6270,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3500,Z7702,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3854,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z944,Z4804,Z944,Z944⟩,⟨Z1606,(R Z5352 u84 84),Z1606,Z1606⟩,⟨(R u49 Z2590 49),(R (R Z6828 u24 24) u64 64),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z291,Z4143,Z291,Z291⟩,⟨Z1160,Z4952,Z1160,Z1160⟩,⟨Z1847,Z5516,Z1847,Z1847⟩,⟨(R (R (R Z2865 u24 24) u40 40) u64 64),(R (R Z7401 u16 16) u80 80),(R (R (R Z2865 u24 24) u40 40) u64 64),(R (R (R Z2865 u24 24) u40 40) u64 64)⟩⟩,⟨⟨(R Z482 u42 42),Z4327,(R Z482 u42 42),(R Z482 u42 42)⟩,⟨Z1346,(R Z5078 u84 84),Z1346,Z1346⟩,⟨(R u109 Z2122 109),Z5719,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z3321,(R (R (R Z7487 u16 16) u64 64) u80 80),Z3321,Z3321⟩⟩,⟨⟨Z599,(R (R Z4595 u42 42) u106 106),Z599,Z599⟩,⟨(R u60 Z1432 60),Z5209,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u109 Z2357 109),(R (R Z6338 u16 16) u80 80),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3577,(R Z7753 u64 64),Z3577,Z3577⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3644,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z693 u16 16),(R Z4679 u120 120),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u93 Z1484 93),Z5249,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u49 Z2505 49),Z6510,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z166,Z3984,Z166,Z166⟩,⟨Z999,Z4844,Z999,Z999⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5404 u84 84) u120 120),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2651,(R (R Z6937 u16 16) u80 80),Z2651,Z2651⟩⟩,⟨⟨(R u103 Z335 103),Z4196,(R u103 Z335 103),(R u103 Z335 103)⟩,⟨Z1195,Z4980,Z1195,Z1195⟩,⟨(R Z1894 u39 39),Z5572,(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨(R u60 Z3003 60),(R (R (R Z7427 u16 16) u24 24) u80 80),(R u60 Z3003 60),(R u60 Z3003 60)⟩⟩,⟨⟨Z525,(R (R Z4394 u42 42) u106 106),Z525,Z525⟩,⟨Z1381,(R (R Z5108 u42 42) u106 106),Z1381,Z1381⟩,⟨Z2231,(R (R (R Z5839 u42 42) u106 106) u120 120),Z2231,Z2231⟩,⟨Z3395,(R Z7571 u24 24),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3729,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z772 u80 80) u111 111),(R Z4752 u84 84),(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,⟨(R u29 Z1506 29),(R (R (R Z5294 u42 42) u106 106) u120 120),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨Z2522,(R (R Z6779 u16 16) u80 80),Z2522,Z2522⟩⟩,⟨⟨(R u65 Z226 65),Z4054,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1095,Z4909,Z1095,Z1095⟩,⟨(R Z1763 u106 106),Z5443,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u62 Z2745 62),(R (R Z7075 u16 16) u80 80),(R u62 Z2745 62),(R u62 Z2745 62)⟩⟩,⟨⟨Z380,(R (R Z4228 u42 42) u106 106),Z380,Z380⟩,⟨Z1254,(R (R Z5014 u42 42) u106 106),Z1254,Z1254⟩,⟨(R u104 Z1964 104),(R Z5613 u120 120),(R u104 Z1964 104),(R u104 Z1964 104)⟩,⟨(R u60 Z3067 60),(R (R Z7444 u16 16) u80 80),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨Z551,(R Z4454 u120 120),Z551,Z551⟩,⟨Z1403,Z5139,Z1403,Z1403⟩,⟨(R u60 Z2262 60),Z6114,(R u60 Z2262 60),(R u60 Z2262 60)⟩,⟨Z3456,(R Z7645 u24 24),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3794,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z907,(R Z4780 u120 120),Z907,Z907⟩,⟨(R u29 Z1565 29),(R Z5331 u84 84),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2555 113),Z6801,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z275,(R (R Z4096 u42 42) u106 106),Z275,Z275⟩,⟨Z1134,Z4932,Z1134,Z1134⟩,⟨Z1822,Z5476,Z1822,Z1822⟩,⟨Z2794,(R (R Z7296 u16 16) u80 80),Z2794,Z2794⟩⟩,⟨⟨(R u65 Z446 65),(R Z4278 u84 84),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1322,Z5061,Z1322,Z1322⟩,⟨(R u104 (R u103 Z2060 103) 104),(R (R Z5665 u42 42) u106 106),(R u104 (R u103 Z2060 103) 104),(R u104 (R u103 Z2060 103) 104)⟩,⟨(R u127 Z3255 127),(R (R Z7472 u16 16) u80 80),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z573,(R (R Z4528 u42 42) u106 106),Z573,Z573⟩,⟨(R u60 Z1420 60),(R Z5179 u120 120),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u109 Z2317 109),(R (R (R Z6302 u16 16) u24 24) u80 80),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3512,(R Z7717 u64 64),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3861,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z957,Z4813,Z957,Z957⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),(R Z5358 u84 84),(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2604 113),Z6839,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z295,Z4148,Z295,Z295⟩,⟨(R Z1169 u24 24),Z4956,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R u104 Z1851 104),Z5526,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u113 Z2921 113),(R (R Z7406 u16 16) u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z488,(R (R Z4342 u42 42) u106 106),Z488,Z488⟩,⟨Z1350,(R Z5083 u84 84),Z1350,Z1350⟩,⟨Z2198,(R (R (R Z5734 u42 42) u106 106) u120 120),Z2198,Z2198⟩,⟨Z3327,Z7495,Z3327,Z3327⟩⟩,⟨⟨Z606,Z4600,Z606,Z606⟩,⟨Z1445,(R (R Z5215 u42 42) u106 106),Z1445,Z1445⟩,⟨(R u45 Z2383 45),(R (R (R Z6346 u16 16) u64 64) u80 80),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3596,(R Z7781 u64 64),Z3596,Z3596⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3617,(R Z7831 u64 64),(R u1 Z5 1)⟩,⟨(R Z614 u80 80),(R (R Z4650 u42 42) u106 106),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R (R Z1464 u84 84) u124 124),Z5226,(R (R Z1464 u84 84) u124 124),(R (R Z1464 u84 84) u124 124)⟩,⟨(R (R Z2457 u16 16) u40 40),Z6378,(R (R Z2457 u16 16) u40 40),(R (R Z2457 u16 16) u40 40)⟩⟩,⟨⟨Z146,Z3873,Z146,Z146⟩,⟨Z979,Z4820,Z979,Z979⟩,⟨Z1641,(R Z5373 u84 84),Z1641,Z1641⟩,⟨(R u113 Z2615 113),Z6850,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z308,(R (R Z4163 u42 42) u106 106),Z308,Z308⟩,⟨Z1175,(R Z4962 u120 120),Z1175,Z1175⟩,⟨(R u104 Z1856 104),Z5536,(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R Z2942 u125 125),(R (R Z7412 u16 16) u80 80),(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨Z502,Z4347,Z502,Z502⟩,⟨Z1356,Z5091,Z1356,Z1356⟩,⟨Z2211,(R (R Z5768 u42 42) u106 106),Z2211,Z2211⟩,⟨Z3337,(R Z7507 u24 24),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3654,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z719 u80 80),(R Z4735 u84 84),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u93 Z1490 93),Z5259,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u113 Z2510 113),Z6574,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z182,Z4016,Z182,Z182⟩,⟨(R Z1014 u24 24),(R (R Z4869 u42 42) u106 106),(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5424 u42 42) u106 106),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R (R (R Z2679 u84 84) u120 120) u124 124),(R (R Z6944 u16 16) u80 80),(R (R (R Z2679 u84 84) u120 120) u124 124),(R (R (R Z2679 u84 84) u120 120) u124 124)⟩⟩,⟨⟨Z343,Z4206,Z343,Z343⟩,⟨Z1200,Z4986,Z1200,Z1200⟩,⟨(R u109 (R u103 Z1912 103) 109),(R (R Z5591 u42 42) u106 106),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u127 Z3042 127),(R (R (R Z7432 u16 16) u24 24) u80 80),(R u127 Z3042 127),(R u127 Z3042 127)⟩⟩,⟨⟨Z536,Z4402,Z536,Z536⟩,⟨Z1388,Z5116,Z1388,Z1388⟩,⟨(R Z2240 u111 111),Z5978,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨Z3417,Z7582,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3758,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4757,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1527 93),(R Z5314 u84 84),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2528 49),(R (R Z6784 u16 16) u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z255,Z4068,Z255,Z255⟩,⟨(R Z1117 u24 24),Z4916,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1789,(R Z5450 u120 120),Z1789,Z1789⟩,⟨(R u62 Z2752 62),(R (R (R Z7190 u16 16) u24 24) u80 80),(R u62 Z2752 62),(R u62 Z2752 62)⟩⟩,⟨⟨(R u104 Z389 104),(R Z4240 u120 120),(R u104 Z389 104),(R u104 Z389 104)⟩,⟨(R u93 Z1281 93),(R Z5025 u120 120),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u104 (R u103 Z2004 103) 104),(R (R Z5632 u42 42) u106 106),(R u104 (R u103 Z2004 103) 104),(R u104 (R u103 Z2004 103) 104)⟩,⟨(R (R u60 Z3075 60) u64 64),(R (R (R Z7452 u16 16) u64 64) u80 80),(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨Z558,(R (R Z4487 u42 42) u106 106),Z558,Z558⟩,⟨Z1409,(R (R Z5150 u42 42) u106 106),Z1409,Z1409⟩,⟨(R (R Z2289 u106 106) u124 124),Z6178,(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,⟨Z3464,(R Z7657 u24 24),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3820,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z930 u84 84),(R (R (R Z4792 u42 42) u84 84) u106 106),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u127 (R u93 Z1583 93) 127),(R Z5340 u84 84),(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,⟨Z2575,Z6813,Z2575,Z2575⟩⟩,⟨⟨Z283,Z4124,Z283,Z283⟩,⟨Z1142,(R Z4941 u84 84),Z1142,Z1142⟩,⟨Z1833,(R Z5495 u120 120),Z1833,Z1833⟩,⟨(R u127 Z2831 127),(R (R Z7302 u16 16) u80 80),(R u127 Z2831 127),(R u127 Z2831 127)⟩⟩,⟨⟨Z460,(R Z4296 u84 84),Z460,Z460⟩,⟨Z1335,Z5068,Z1335,Z1335⟩,⟨(R u104 Z2069 104),(R (R (R Z5689 u42 42) u106 106) u120 120),(R u104 Z2069 104),(R u104 Z2069 104)⟩,⟨(R u127 (R (R Z3263 u111 111) u125 125) 127),(R (R (R Z7478 u16 16) u64 64) u80 80),(R u127 (R (R Z3263 u111 111) u125 125) 127),(R u127 (R (R Z3263 u111 111) u125 125) 127)⟩⟩,⟨⟨Z581,(R (R Z4564 u42 42) u106 106),Z581,Z581⟩,⟨Z1425,(R Z5198 u84 84),Z1425,Z1425⟩,⟨Z2329,(R (R Z6314 u16 16) u80 80),Z2329,Z2329⟩,⟨Z3538,Z7724,Z3538,Z3538⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3632,(R Z7842 u64 64),(R u1 Z18 1)⟩,⟨(R u45 (R u29 Z634 29) 45),(R (R Z4655 u42 42) u106 106),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1470 29),(R Z5231 u120 120),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R (R (R Z2461 u16 16) u40 40) u64 64),Z6422,(R (R (R Z2461 u16 16) u40 40) u64 64),(R (R (R Z2461 u16 16) u40 40) u64 64)⟩⟩,⟨⟨Z158,Z3877,Z158,Z158⟩,⟨(R Z986 u84 84),Z4827,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1650,(R Z5384 u84 84),Z1650,Z1650⟩,⟨(R u60 Z2633 60),(R Z6873 u64 64),(R u60 Z2633 60),(R u60 Z2633 60)⟩⟩,⟨⟨Z328,Z4170,Z328,Z328⟩,⟨Z1181,Z4969,Z1181,Z1181⟩,⟨Z1860,(R (R Z5552 u42 42) u106 106),Z1860,Z1860⟩,⟨(R u62 (R u60 Z2959 60) 62),(R (R Z7418 u16 16) u80 80),(R u62 (R u60 Z2959 60) 62),(R u62 (R u60 Z2959 60) 62)⟩⟩,⟨⟨(R Z510 u106 106),Z4370,(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1360,Z5097,Z1360,Z1360⟩,⟨Z2218,(R Z5779 u120 120),Z2218,Z2218⟩,⟨Z3357,Z7519,Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z35,Z3672,Z35,Z35⟩,⟨Z724,Z4739,Z724,Z724⟩,⟨(R (R u93 Z1499 93) u125 125),(R Z5264 u120 120),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u113 Z2514 113),Z6658,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R Z190 u84 84),(R (R Z4024 u42 42) u106 106),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u29 Z1057 29),(R (R (R Z4885 u42 42) u106 106) u120 120),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R Z1736 u42 42),Z5431,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u113 Z2713 113),(R Z7026 u64 64),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z347,Z4215,Z347,Z347⟩,⟨Z1241,(R (R Z4995 u42 42) u106 106),Z1241,Z1241⟩,⟨(R Z1945 u40 40),Z5599,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u60 Z3054 60),(R (R Z7437 u16 16) u80 80),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨Z543,Z4426,Z543,Z543⟩,⟨Z1392,Z5122,Z1392,Z1392⟩,⟨(R u60 Z2248 60),Z6018,(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨Z3424,Z7618,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3762,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z4768 u84 84),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1532 93),(R Z5321 u84 84),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u49 Z2532 49),(R (R Z6790 u16 16) u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z261,Z4078,Z261,Z261⟩,⟨Z1124,Z4923,Z1124,Z1124⟩,⟨Z1800,(R Z5460 u120 120),Z1800,Z1800⟩,⟨Z2779,(R (R Z7196 u16 16) u80 80),Z2779,Z2779⟩⟩,⟨⟨(R u104 Z398 104),(R Z4260 u84 84),(R u104 Z398 104),(R u104 Z398 104)⟩,⟨(R u93 Z1293 93),Z5042,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u104 (R u103 Z2010 103) 104),(R Z5639 u120 120),(R u104 (R u103 Z2010 103) 104),(R u104 (R u103 Z2010 103) 104)⟩,⟨(R (R u62 (R Z3180 u61 61) 62) u64 64),(R (R Z7458 u16 16) u80 80),(R (R u62 (R Z3180 u61 61) 62) u64 64),(R (R u62 (R Z3180 u61 61) 62) u64 64)⟩⟩,⟨⟨Z562,Z4513,Z562,Z562⟩,⟨Z1413,Z5159,Z1413,Z1413⟩,⟨(R (R Z2294 u106 106) u124 124),Z6210,(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,⟨Z3495,(R Z7675 u24 24),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3827,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z934,Z4800,Z934,Z934⟩,⟨(R u93 Z1593 93),(R Z5346 u84 84),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2587 49),(R Z6823 u24 24),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z288,Z4132,Z288,Z288⟩,⟨Z1146,(R Z4946 u84 84),Z1146,Z1146⟩,⟨(R Z1840 u40 40),Z5512,(R Z1840 u40 40),(R Z1840 u40 40)⟩,⟨(R (R Z2861 u40 40) u64 64),(R (R Z7398 u16 16) u80 80),(R (R Z2861 u40 40) u64 64),(R (R Z2861 u40 40) u64 64)⟩⟩,⟨⟨Z476,Z4318,Z476,Z476⟩,⟨Z1342,(R Z5075 u84 84),Z1342,Z1342⟩,⟨(R u45 Z2095 45),(R (R Z5710 u42 42) u106 106),(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨Z3318,(R (R Z7484 u16 16) u80 80),Z3318,Z3318⟩⟩,⟨⟨(R Z591 u16 16),(R Z4575 u120 120),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u60 Z1429 60),(R Z5203 u84 84),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u62 (R u45 Z2337 45) 62),(R (R Z6330 u16 16) u80 80),(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,⟨Z3572,Z7734,Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3639,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u109 (R u93 Z664 93) 109),(R (R (R Z4660 u42 42) u106 106) u120 120),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1475 29),Z5241,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u104 Z2478 104),(R Z6466 u24 24),(R u104 Z2478 104),(R u104 Z2478 104)⟩⟩,⟨⟨Z163,Z3974,Z163,Z163⟩,⟨Z993,Z4838,Z993,Z993⟩,⟨(R Z1656 u80 80),(R (R (R Z5398 u42 42) u84 84) u106 106),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u60 Z2646 60),(R (R (R Z6934 u16 16) u24 24) u80 80),(R u60 Z2646 60),(R u60 Z2646 60)⟩⟩,⟨⟨Z332,(R Z4190 u84 84),Z332,Z332⟩,⟨Z1186,Z4974,Z1186,Z1186⟩,⟨Z1864,(R (R Z5566 u42 42) u106 106),Z1864,Z1864⟩,⟨(R (R Z2996 u106 106) u124 124),(R (R (R Z7423 u16 16) u24 24) u80 80),(R (R Z2996 u106 106) u124 124),(R (R Z2996 u106 106) u124 124)⟩⟩,⟨⟨Z519,Z4384,Z519,Z519⟩,⟨Z1374,Z5104,Z1374,Z1374⟩,⟨Z2225,(R Z5803 u120 120),Z2225,Z2225⟩,⟨Z3382,(R Z7556 u64 64),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3718,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z748 u16 16),Z4746,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u29 Z1503 29),(R Z5281 u120 120),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u113 Z2518 113),(R (R Z6716 u16 16) u80 80),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z194,(R Z4036 u120 120),Z194,Z194⟩,⟨(R u93 Z1082 93),Z4906,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z1760 u106 106),Z5437,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2734,(R (R Z7071 u16 16) u80 80),Z2734,Z2734⟩⟩,⟨⟨(R (R (R Z377 u16 16) u24 24) u40 40),Z4220,(R (R (R Z377 u16 16) u24 24) u40 40),(R (R (R Z377 u16 16) u24 24) u40 40)⟩,⟨(R Z1251 u120 120),Z5006,(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨(R u104 Z1961 104),(R Z5604 u120 120),(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨(R u60 Z3061 60),(R (R Z7441 u16 16) u80 80),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨Z547,(R (R Z4443 u42 42) u106 106),Z547,Z547⟩,⟨Z1400,(R (R Z5131 u42 42) u106 106),Z1400,Z1400⟩,⟨(R u60 Z2259 60),Z6058,(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨Z3451,(R Z7637 u24 24),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3767,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z900,Z4772,Z900,Z900⟩,⟨(R u29 Z1555 29),(R Z5328 u84 84),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2552 113),(R Z6794 u24 24),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z267,Z4088,Z267,Z267⟩,⟨Z1131,Z4928,Z1131,Z1131⟩,⟨Z1818,(R Z5469 u120 120),Z1818,Z1818⟩,⟨(R (R Z2786 u120 120) u126 126),(R (R (R Z7201 u16 16) u64 64) u80 80),(R (R Z2786 u120 120) u126 126),(R (R Z2786 u120 120) u126 126)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4274 u84 84),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1315,Z5058,Z1315,Z1315⟩,⟨(R (R u103 Z2029 103) u111 111),Z5657,(R (R u103 Z2029 103) u111 111),(R (R u103 Z2029 103) u111 111)⟩,⟨(R u127 Z3242 127),(R (R Z7469 u16 16) u80 80),(R u127 Z3242 127),(R u127 Z3242 127)⟩⟩,⟨⟨Z567,Z4519,Z567,Z567⟩,⟨(R u60 Z1417 60),(R (R Z5173 u42 42) u106 106),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R (R u45 Z2312 45) u61 61),(R (R Z6294 u16 16) u80 80),(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨Z3505,Z7712,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3858,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z945,(R (R Z4806 u42 42) u106 106),Z945,Z945⟩,⟨(R (R Z1627 u16 16) u24 24),(R Z5354 u84 84),(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u49 Z2591 49),Z6833,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z292,Z4144,Z292,Z292⟩,⟨Z1161,Z4953,Z1161,Z1161⟩,⟨Z1848,(R Z5517 u120 120),Z1848,Z1848⟩,⟨(R (R (R Z2866 u24 24) u40 40) u64 64),(R (R Z7402 u16 16) u80 80),(R (R (R Z2866 u24 24) u40 40) u64 64),(R (R (R Z2866 u24 24) u40 40) u64 64)⟩⟩,⟨⟨(R Z483 u42 42),Z4332,(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1347,(R Z5079 u84 84),Z1347,Z1347⟩,⟨(R Z2133 u106 106),(R Z5721 u120 120),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z3323,(R (R (R Z7488 u16 16) u64 64) u80 80),Z3323,Z3323⟩⟩,⟨⟨Z600,(R (R Z4596 u42 42) u106 106),Z600,Z600⟩,⟨(R u60 Z1433 60),Z5211,(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨(R u109 Z2359 109),(R (R Z6341 u16 16) u80 80),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3589,(R Z7758 u64 64),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3645,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z694 u16 16),(R Z4680 u120 120),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1485 93),(R (R Z5251 u42 42) u106 106),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u113 Z2506 113),Z6518,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z167,(R Z3986 u84 84),Z167,Z167⟩,⟨Z1003,(R Z4845 u120 120),Z1003,Z1003⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5408 u84 84) u120 120),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R (R Z2675 u120 120) u124 124),(R (R Z6939 u16 16) u80 80),(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨(R u103 Z336 103),Z4200,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1196,Z4981,Z1196,Z1196⟩,⟨(R u109 (R u103 Z1899 103) 109),(R Z5573 u120 120),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u60 Z3008 60),(R (R (R Z7428 u16 16) u24 24) u80 80),(R u60 Z3008 60),(R u60 Z3008 60)⟩⟩,⟨⟨Z529,(R (R Z4396 u42 42) u106 106),Z529,Z529⟩,⟨Z1382,Z5109,Z1382,Z1382⟩,⟨Z2235,(R (R (R Z5843 u42 42) u106 106) u120 120),Z2235,Z2235⟩,⟨Z3399,(R Z7572 u24 24),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3733,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z773 u80 80) u111 111),Z4753,(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,⟨(R u62 (R u29 Z1507 29) 62),Z5298,(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u49 Z2524 49),(R (R Z6780 u16 16) u80 80),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u65 Z232 65),Z4056,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1101,Z4911,Z1101,Z1101⟩,⟨Z1765,Z5445,Z1765,Z1765⟩,⟨Z2746,(R (R Z7076 u16 16) u80 80),Z2746,Z2746⟩⟩,⟨⟨Z382,Z4231,Z382,Z382⟩,⟨(R u29 Z1255 29),Z5015,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u104 Z1965 104),(R (R Z5618 u42 42) u106 106),(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨(R u60 Z3068 60),(R (R Z7446 u16 16) u80 80),(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨Z554,Z4470,Z554,Z554⟩,⟨Z1404,(R (R Z5141 u42 42) u106 106),Z1404,Z1404⟩,⟨(R Z2264 u42 42),(R Z6122 u24 24),(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨Z3458,(R Z7646 u24 24),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3799,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z908,(R Z4785 u84 84),Z908,Z908⟩,⟨(R u29 Z1567 29),(R (R (R Z5333 u42 42) u84 84) u106 106),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2556 113),(R Z6805 u64 64),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z276,(R Z4106 u120 120),Z276,Z276⟩,⟨Z1135,(R Z4933 u120 120),Z1135,Z1135⟩,⟨Z1826,(R (R Z5488 u42 42) u106 106),Z1826,Z1826⟩,⟨(R (R Z2808 u39 39) u63 63),(R (R Z7297 u16 16) u80 80),(R (R Z2808 u39 39) u63 63),(R (R Z2808 u39 39) u63 63)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4280 u84 84),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1323,Z5062,Z1323,Z1323⟩,⟨(R u104 (R u103 Z2061 103) 104),Z5674,(R u104 (R u103 Z2061 103) 104),(R u104 (R u103 Z2061 103) 104)⟩,⟨(R u127 (R (R Z3258 u111 111) u125 125) 127),(R (R (R Z7473 u16 16) u64 64) u80 80),(R u127 (R (R Z3258 u111 111) u125 125) 127),(R u127 (R (R Z3258 u111 111) u125 125) 127)⟩⟩,⟨⟨Z574,Z4531,Z574,Z574⟩,⟨Z1421,(R Z5183 u120 120),Z1421,Z1421⟩,⟨(R u109 Z2322 109),(R (R Z6306 u16 16) u80 80),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3527,Z7718,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3863,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z958,Z4814,Z958,Z958⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R Z5359 u84 84) u120 120),(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2605 113),Z6841,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z296,Z4151,Z296,Z296⟩,⟨(R Z1170 u24 24),Z4957,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1852,Z5527,Z1852,Z1852⟩,⟨(R u113 Z2928 113),(R (R Z7408 u16 16) u80 80),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z491,(R (R Z4343 u42 42) u106 106),Z491,Z491⟩,⟨Z1351,(R (R Z5084 u84 84) u120 120),Z1351,Z1351⟩,⟨Z2199,Z5738,Z2199,Z2199⟩,⟨Z3328,Z7496,Z3328,Z3328⟩⟩,⟨⟨Z607,Z4602,Z607,Z607⟩,⟨Z1451,Z5216,Z1451,Z1451⟩,⟨(R u45 Z2386 45),Z6350,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3613,Z7820,Z3613,Z3613⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3618,(R Z7832 u64 64),(R u1 Z7 1)⟩,⟨(R Z616 u80 80),(R (R Z4651 u42 42) u106 106),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R (R Z1465 u84 84) u124 124),(R (R Z5228 u42 42) u106 106),(R (R Z1465 u84 84) u124 124),(R (R Z1465 u84 84) u124 124)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6386,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨Z147,Z3874,Z147,Z147⟩,⟨(R Z983 u84 84),Z4821,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1643,(R (R (R Z5375 u42 42) u84 84) u106 106),Z1643,Z1643⟩,⟨(R u113 Z2616 113),Z6863,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z314,(R (R Z4164 u42 42) u106 106),Z314,Z314⟩,⟨Z1177,Z4966,Z1177,Z1177⟩,⟨(R u104 Z1857 104),Z5537,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨Z2946,(R (R Z7414 u16 16) u80 80),Z2946,Z2946⟩⟩,⟨⟨(R Z507 u106 106),Z4350,(R Z507 u106 106),(R Z507 u106 106)⟩,⟨Z1357,Z5093,Z1357,Z1357⟩,⟨Z2212,(R (R Z5769 u42 42) u106 106),Z2212,Z2212⟩,⟨Z3339,(R Z7509 u24 24),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3656,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z720 u80 80),Z4736,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u93 Z1491 93),(R (R Z5261 u42 42) u106 106),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u113 Z2511 113),Z6578,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z185,(R (R Z4021 u42 42) u106 106),Z185,Z185⟩,⟨(R Z1015 u24 24),(R Z4872 u120 120),(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5425,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R (R (R Z2680 u84 84) u120 120) u124 124),(R (R (R Z6945 u16 16) u64 64) u80 80),(R (R (R Z2680 u84 84) u120 120) u124 124),(R (R (R Z2680 u84 84) u120 120) u124 124)⟩⟩,⟨⟨(R u103 Z344 103),Z4208,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1229,(R Z4987 u120 120),Z1229,Z1229⟩,⟨Z1924,Z5593,Z1924,Z1924⟩,⟨(R u127 Z3043 127),(R (R (R (R Z7433 u16 16) u24 24) u64 64) u80 80),(R u127 Z3043 127),(R u127 Z3043 127)⟩⟩,⟨⟨Z539,Z4404,Z539,Z539⟩,⟨Z1389,Z5118,Z1389,Z1389⟩,⟨(R Z2241 u111 111),Z5986,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3418,Z7583,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3759,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4759,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1528 93),(R Z5315 u84 84),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2529 49),(R (R Z6786 u16 16) u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z256,Z4069,Z256,Z256⟩,⟨(R Z1119 u24 24),(R Z4917 u120 120),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R Z1791 u39 39),Z5455,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u62 Z2754 62),(R (R Z7191 u16 16) u80 80),(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨Z391,(R Z4254 u84 84),Z391,Z391⟩,⟨(R u93 Z1286 93),(R (R Z5036 u42 42) u106 106),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u104 (R u103 Z2006 103) 104),(R (R Z5633 u42 42) u106 106),(R u104 (R u103 Z2006 103) 104),(R u104 (R u103 Z2006 103) 104)⟩,⟨(R (R u60 Z3077 60) u64 64),(R (R Z7454 u16 16) u80 80),(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨Z559,Z4494,Z559,Z559⟩,⟨Z1410,Z5151,Z1410,Z1410⟩,⟨(R (R Z2291 u106 106) u124 124),Z6182,(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩,⟨Z3467,(R Z7667 u24 24),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3821,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z931 u84 84),(R Z4794 u84 84),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u93 Z1590 93),(R Z5341 u84 84),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2576 49),(R Z6817 u64 64),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z284,(R Z4126 u84 84),Z284,Z284⟩,⟨Z1143,(R Z4942 u84 84),Z1143,Z1143⟩,⟨Z1834,(R Z5499 u120 120),Z1834,Z1834⟩,⟨(R u103 Z2832 103),(R (R Z7303 u16 16) u80 80),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z465,(R (R Z4298 u84 84) u120 120),Z465,Z465⟩,⟨Z1336,(R Z5069 u120 120),Z1336,Z1336⟩,⟨(R u104 Z2071 104),Z5693,(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨(R u127 Z3300 127),(R (R Z7480 u16 16) u80 80),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨Z585,Z4567,Z585,Z585⟩,⟨(R u60 Z1426 60),(R Z5199 u84 84),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u45 Z2331 45),(R (R Z6321 u16 16) u80 80),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3540,(R Z7726 u64 64),Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3633,(R Z7847 u64 64),(R u65 Z19 65)⟩,⟨(R u109 (R u93 Z654 93) 109),(R (R Z4656 u42 42) u106 106),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1471 29),Z5236,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u104 Z2472 104),Z6426,(R u104 Z2472 104),(R u104 Z2472 104)⟩⟩,⟨⟨Z159,Z3878,Z159,Z159⟩,⟨Z988,(R (R Z4831 u42 42) u106 106),Z988,Z988⟩,⟨(R Z1653 u80 80),(R Z5385 u84 84),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u60 Z2637 60),(R (R Z6902 u16 16) u80 80),(R u60 Z2637 60),(R u60 Z2637 60)⟩⟩,⟨⟨Z329,Z4171,Z329,Z329⟩,⟨Z1182,Z4970,Z1182,Z1182⟩,⟨(R u104 Z1861 104),Z5553,(R u104 Z1861 104),(R u104 Z1861 104)⟩,⟨(R (R (R Z2993 u106 106) u124 124) u126 126),(R (R Z7419 u16 16) u80 80),(R (R (R Z2993 u106 106) u124 124) u126 126),(R (R (R Z2993 u106 106) u124 124) u126 126)⟩⟩,⟨⟨(R Z511 u106 106),Z4374,(R Z511 u106 106),(R Z511 u106 106)⟩,⟨Z1362,(R Z5098 u120 120),Z1362,Z1362⟩,⟨Z2219,(R (R Z5796 u42 42) u106 106),Z2219,Z2219⟩,⟨Z3359,(R Z7521 u64 64),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3675,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z745 u16 16),Z4740,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨Z1500,(R (R Z5270 u42 42) u106 106),Z1500,Z1500⟩,⟨(R u113 Z2515 113),Z6666,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R Z191 u84 84),Z4028,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R u93 Z1070 93),(R Z4894 u120 120),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z1737 u42 42),Z5432,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u113 Z2714 113),(R (R Z7053 u16 16) u80 80),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z353,Z4216,Z353,Z353⟩,⟨(R Z1248 u84 84),Z4997,(R Z1248 u84 84),(R Z1248 u84 84)⟩,⟨(R Z1946 u40 40),(R (R Z5601 u42 42) u106 106),(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R u60 Z3055 60),(R (R Z7438 u16 16) u80 80),(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨Z544,Z4429,Z544,Z544⟩,⟨Z1394,(R Z5123 u120 120),Z1394,Z1394⟩,⟨Z2249,Z6022,Z2249,Z2249⟩,⟨Z3427,(R Z7622 u64 64),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3763,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4769,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1534 93),(R Z5322 u84 84),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2549 113),(R (R Z6791 u16 16) u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z262,Z4080,Z262,Z262⟩,⟨Z1125,Z4924,Z1125,Z1125⟩,⟨(R u103 Z1808 103),Z5464,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R (R Z2781 u120 120) u126 126),(R (R Z7197 u16 16) u80 80),(R (R Z2781 u120 120) u126 126),(R (R Z2781 u120 120) u126 126)⟩⟩,⟨⟨(R Z400 u80 80),(R Z4262 u84 84),(R Z400 u80 80),(R Z400 u80 80)⟩,⟨Z1304,(R Z5043 u120 120),Z1304,Z1304⟩,⟨(R u104 (R u103 Z2013 103) 104),(R Z5643 u120 120),(R u104 (R u103 Z2013 103) 104),(R u104 (R u103 Z2013 103) 104)⟩,⟨(R (R u62 (R Z3181 u61 61) 62) u64 64),(R (R Z7459 u16 16) u80 80),(R (R u62 (R Z3181 u61 61) 62) u64 64),(R (R u62 (R Z3181 u61 61) 62) u64 64)⟩⟩,⟨⟨Z563,Z4516,Z563,Z563⟩,⟨Z1414,Z5160,Z1414,Z1414⟩,⟨(R u45 Z2297 45),(R (R Z6234 u16 16) u80 80),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3496,(R (R Z7677 u24 24) u64 64),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3829,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z936,Z4801,Z936,Z936⟩,⟨(R u127 (R u93 Z1594 93) 127),(R Z5347 u84 84),(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,⟨(R u49 Z2588 49),(R Z6824 u24 24),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z289,Z4134,Z289,Z289⟩,⟨Z1147,(R Z4947 u84 84),Z1147,Z1147⟩,⟨(R u104 Z1845 104),(R (R Z5514 u42 42) u106 106),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R (R Z2862 u24 24) u64 64),(R (R (R Z7399 u16 16) u24 24) u80 80),(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩⟩,⟨⟨Z480,Z4322,Z480,Z480⟩,⟨Z1344,(R Z5076 u84 84),Z1344,Z1344⟩,⟨(R u45 Z2096 45),(R Z5713 u120 120),(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨Z3319,(R (R (R Z7485 u16 16) u64 64) u80 80),Z3319,Z3319⟩⟩,⟨⟨Z593,(R Z4576 u120 120),Z593,Z593⟩,⟨Z1430,(R (R Z5204 u84 84) u120 120),Z1430,Z1430⟩,⟨(R u45 Z2338 45),(R (R Z6334 u16 16) u80 80),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3574,Z7735,Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3641,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z671,Z4674,Z671,Z671⟩,⟨(R u29 Z1477 29),Z5242,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R (R Z2484 u80 80) u111 111),Z6494,(R (R Z2484 u80 80) u111 111),(R (R Z2484 u80 80) u111 111)⟩⟩,⟨⟨Z164,Z3976,Z164,Z164⟩,⟨Z997,Z4840,Z997,Z997⟩,⟨(R Z1657 u80 80),(R (R (R (R Z5399 u42 42) u84 84) u106 106) u120 120),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨Z2647,(R (R Z6935 u16 16) u80 80),Z2647,Z2647⟩⟩,⟨⟨(R u103 Z333 103),(R Z4192 u84 84),(R u103 Z333 103),(R u103 Z333 103)⟩,⟨Z1190,(R Z4975 u120 120),Z1190,Z1190⟩,⟨Z1868,(R (R Z5567 u42 42) u106 106),Z1868,Z1868⟩,⟨(R (R (R Z2998 u106 106) u124 124) u126 126),(R (R (R Z7424 u16 16) u24 24) u80 80),(R (R (R Z2998 u106 106) u124 124) u126 126),(R (R (R Z2998 u106 106) u124 124) u126 126)⟩⟩,⟨⟨Z522,Z4386,Z522,Z522⟩,⟨Z1375,Z5105,Z1375,Z1375⟩,⟨Z2229,(R Z5807 u120 120),Z2229,Z2229⟩,⟨Z3385,Z7558,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3719,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z750,(R Z4747 u120 120),Z750,Z750⟩,⟨(R u62 (R u29 Z1504 29) 62),(R (R Z5292 u42 42) u106 106),(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R u113 Z2519 113),(R (R Z6749 u16 16) u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u1 Z195 1),Z4050,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u93 Z1083 93),Z4907,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1761,Z5438,Z1761,Z1761⟩,⟨(R u62 Z2736 62),(R (R Z7072 u16 16) u80 80),(R u62 Z2736 62),(R u62 Z2736 62)⟩⟩,⟨⟨(R (R (R Z378 u16 16) u24 24) u40 40),(R (R Z4226 u42 42) u106 106),(R (R (R Z378 u16 16) u24 24) u40 40),(R (R (R Z378 u16 16) u24 24) u40 40)⟩,⟨(R (R Z1252 u84 84) u120 120),Z5007,(R (R Z1252 u84 84) u120 120),(R (R Z1252 u84 84) u120 120)⟩,⟨(R u104 Z1962 104),(R (R Z5610 u42 42) u106 106),(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R u60 Z3062 60),(R (R Z7442 u16 16) u80 80),(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨Z548,Z4446,Z548,Z548⟩,⟨Z1401,Z5132,Z1401,Z1401⟩,⟨Z2260,Z6078,Z2260,Z2260⟩,⟨Z3452,(R Z7640 u24 24),Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z87,Z3773,Z87,Z87⟩,⟨Z904,Z4774,Z904,Z904⟩,⟨(R u29 Z1556 29),(R Z5329 u84 84),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2553 113),Z6795,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z269,(R (R Z4094 u42 42) u106 106),Z269,Z269⟩,⟨Z1132,(R (R Z4930 u42 42) u106 106),Z1132,Z1132⟩,⟨Z1820,(R (R Z5474 u42 42) u106 106),Z1820,Z1820⟩,⟨Z2787,(R Z7286 u64 64),Z2787,Z2787⟩⟩,⟨⟨(R u65 Z440 65),(R Z4275 u84 84),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1316,Z5059,Z1316,Z1316⟩,⟨(R u104 (R u103 Z2057 103) 104),Z5658,(R u104 (R u103 Z2057 103) 104),(R u104 (R u103 Z2057 103) 104)⟩,⟨(R u127 Z3244 127),(R (R Z7470 u16 16) u80 80),(R u127 Z3244 127),(R u127 Z3244 127)⟩⟩,⟨⟨Z568,(R (R Z4526 u42 42) u106 106),Z568,Z568⟩,⟨Z1418,(R (R (R Z5174 u42 42) u106 106) u120 120),Z1418,Z1418⟩,⟨(R u109 Z2314 109),(R (R Z6298 u16 16) u80 80),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3506,Z7715,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3859,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z953,Z4808,Z953,Z953⟩,⟨(R (R Z1628 u24 24) u64 64),(R (R (R Z5356 u42 42) u84 84) u106 106),(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u113 Z2602 113),Z6834,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z293,Z4146,Z293,Z293⟩,⟨Z1166,Z4954,Z1166,Z1166⟩,⟨(R u104 Z1849 104),Z5523,(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨Z2893,(R (R Z7404 u16 16) u80 80),Z2893,Z2893⟩⟩,⟨⟨(R Z485 u42 42),Z4334,(R Z485 u42 42),(R Z485 u42 42)⟩,⟨Z1348,(R (R (R Z5081 u42 42) u84 84) u106 106),Z1348,Z1348⟩,⟨Z2189,(R (R Z5732 u42 42) u106 106),Z2189,Z2189⟩,⟨Z3325,(R Z7489 u24 24),Z3325,Z3325⟩⟩,⟨⟨Z601,Z4598,Z601,Z601⟩,⟨Z1440,Z5212,Z1440,Z1440⟩,⟨(R u109 Z2364 109),(R (R Z6342 u16 16) u80 80),(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3591,Z7776,Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3647,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z695 u16 16),(R Z4694 u120 120),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1486 93),Z5252,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u113 Z2507 113),Z6534,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z172,(R Z3988 u84 84),Z172,Z172⟩,⟨Z1004,(R (R Z4852 u42 42) u106 106),Z1004,Z1004⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5418,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R (R (R Z2676 u84 84) u120 120) u124 124),(R (R Z6940 u16 16) u80 80),(R (R (R Z2676 u84 84) u120 120) u124 124),(R (R (R Z2676 u84 84) u120 120) u124 124)⟩⟩,⟨⟨Z340,Z4201,Z340,Z340⟩,⟨Z1197,Z4982,Z1197,Z1197⟩,⟨(R u109 Z1905 109),(R Z5577 u120 120),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u60 Z3009 60),(R (R (R Z7429 u16 16) u24 24) u80 80),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨Z530,Z4397,Z530,Z530⟩,⟨Z1383,Z5110,Z1383,Z1383⟩,⟨(R Z2236 u111 111),(R Z5853 u120 120),(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨Z3412,(R Z7573 u24 24),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3735,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z774 u80 80) u111 111),Z4754,(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,⟨(R u29 Z1508 29),(R Z5299 u120 120),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u49 Z2525 49),(R (R (R Z6781 u16 16) u24 24) u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z244,(R Z4058 u84 84),Z244,Z244⟩,⟨Z1105,Z4912,Z1105,Z1105⟩,⟨(R Z1786 u39 39),(R (R Z5447 u42 42) u106 106),(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u62 Z2748 62),(R (R Z7077 u16 16) u80 80),(R u62 Z2748 62),(R u62 Z2748 62)⟩⟩,⟨⟨(R u104 Z383 104),Z4232,(R u104 Z383 104),(R u104 Z383 104)⟩,⟨(R u29 Z1260 29),(R (R Z5022 u42 42) u106 106),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R u104 Z1966 104),Z5619,(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R u60 Z3072 60),(R (R Z7447 u16 16) u80 80),(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨Z555,Z4472,Z555,Z555⟩,⟨Z1406,Z5142,Z1406,Z1406⟩,⟨Z2275,Z6126,Z2275,Z2275⟩,⟨Z3460,(R Z7647 u24 24),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3800,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z926,(R Z4786 u84 84),Z926,Z926⟩,⟨(R u93 Z1580 93),(R Z5334 u84 84),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2557 113),(R Z6806 u24 24),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z277,(R Z4108 u120 120),Z277,Z277⟩,⟨Z1136,(R Z4937 u84 84),Z1136,Z1136⟩,⟨Z1827,(R (R Z5489 u42 42) u106 106),Z1827,Z1827⟩,⟨(R Z2810 u39 39),(R (R Z7298 u16 16) u80 80),(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R u65 Z452 65),(R (R (R Z4286 u42 42) u84 84) u106 106),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1327,Z5064,Z1327,Z1327⟩,⟨(R u104 (R u103 Z2063 103) 104),Z5675,(R u104 (R u103 Z2063 103) 104),(R u104 (R u103 Z2063 103) 104)⟩,⟨(R u127 (R Z3259 u125 125) 127),(R (R Z7474 u16 16) u80 80),(R u127 (R Z3259 u125 125) 127),(R u127 (R Z3259 u125 125) 127)⟩⟩,⟨⟨Z575,Z4536,Z575,Z575⟩,⟨(R u60 Z1422 60),(R Z5193 u84 84),(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R u109 Z2324 109),(R (R Z6309 u16 16) u80 80),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3528,Z7720,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3864,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z959,Z4815,Z959,Z959⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),(R Z5363 u84 84),(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2612 113),Z6842,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z297,Z4152,Z297,Z297⟩,⟨(R Z1171 u24 24),(R (R Z4959 u42 42) u106 106),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z1853,(R Z5528 u120 120),Z1853,Z1853⟩,⟨(R u113 Z2933 113),(R (R Z7409 u16 16) u80 80),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z496,(R (R Z4344 u42 42) u106 106),Z496,Z496⟩,⟨Z1353,Z5088,Z1353,Z1353⟩,⟨Z2203,(R Z5739 u120 120),Z2203,Z2203⟩,⟨Z3331,(R Z7500 u64 64),Z3331,Z3331⟩⟩,⟨⟨Z611,Z4603,Z611,Z611⟩,⟨(R (R Z1461 u84 84) u124 124),Z5217,(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,⟨(R u45 Z2395 45),Z6358,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3614,Z7821,Z3614,Z3614⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3619,Z7840,(R u1 Z12 1)⟩,⟨(R Z617 u80 80),(R (R Z4652 u42 42) u106 106),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u29 Z1468 29),Z5229,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R (R (R Z2459 u16 16) u40 40) u64 64),Z6406,(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R (R Z2459 u16 16) u40 40) u64 64)⟩⟩,⟨⟨Z148,Z3875,Z148,Z148⟩,⟨(R Z984 u84 84),(R Z4822 u120 120),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1645,(R Z5377 u84 84),Z1645,Z1645⟩,⟨(R u113 Z2617 113),(R Z6868 u64 64),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z317,Z4167,Z317,Z317⟩,⟨Z1179,Z4967,Z1179,Z1179⟩,⟨Z1858,(R Z5538 u120 120),Z1858,Z1858⟩,⟨(R u62 (R u60 Z2947 60) 62),(R (R Z7416 u16 16) u80 80),(R u62 (R u60 Z2947 60) 62),(R u62 (R u60 Z2947 60) 62)⟩⟩,⟨⟨(R Z508 u106 106),(R Z4354 u120 120),(R Z508 u106 106),(R Z508 u106 106)⟩,⟨Z1358,(R (R Z5095 u42 42) u106 106),Z1358,Z1358⟩,⟨Z2214,(R (R (R Z5770 u42 42) u106 106) u120 120),Z2214,Z2214⟩,⟨Z3351,Z7516,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3668,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z721 u80 80),Z4737,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u93 Z1493 93),Z5262,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2512 113),Z6630,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R Z188 u84 84),(R (R Z4022 u42 42) u106 106),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1042,(R (R Z4883 u42 42) u106 106),Z1042,Z1042⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5426,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2682 49),(R Z6991 u64 64),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u103 Z345 103),Z4210,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1230,Z4991,Z1230,Z1230⟩,⟨Z1930,(R Z5594 u120 120),Z1930,Z1930⟩,⟨(R u127 Z3044 127),(R (R Z7434 u16 16) u80 80),(R u127 Z3044 127),(R u127 Z3044 127)⟩⟩,⟨⟨Z541,Z4422,Z541,Z541⟩,⟨Z1390,(R (R Z5120 u42 42) u106 106),Z1390,Z1390⟩,⟨Z2242,Z6002,Z2242,Z2242⟩,⟨Z3420,(R Z7587 u64 64),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3760,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R Z4761 u42 42) u106 106),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1529 93),(R Z5318 u84 84),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u49 Z2530 49),(R (R Z6787 u16 16) u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z258,Z4070,Z258,Z258⟩,⟨Z1120,(R Z4921 u84 84),Z1120,Z1120⟩,⟨(R u103 Z1796 103),(R (R Z5457 u42 42) u106 106),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨Z2757,(R (R Z7192 u16 16) u80 80),Z2757,Z2757⟩⟩,⟨⟨(R u104 Z392 104),(R Z4256 u84 84),(R u104 Z392 104),(R u104 Z392 104)⟩,⟨(R u93 Z1287 93),(R (R Z5037 u42 42) u106 106),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u104 (R u103 Z2007 103) 104),(R (R (R Z5634 u42 42) u106 106) u120 120),(R u104 (R u103 Z2007 103) 104),(R u104 (R u103 Z2007 103) 104)⟩,⟨(R (R u60 Z3078 60) u64 64),(R (R Z7455 u16 16) u80 80),(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨Z560,Z4496,Z560,Z560⟩,⟨Z1411,(R Z5153 u120 120),Z1411,Z1411⟩,⟨(R (R Z2292 u106 106) u124 124),(R Z6186 u24 24),(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,⟨Z3488,(R Z7670 u24 24),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3823,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z932 u84 84),(R (R Z4795 u84 84) u120 120),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u93 Z1591 93),(R Z5343 u84 84),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2578 49),(R Z6819 u24 24),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z285,(R Z4128 u84 84),Z285,Z285⟩,⟨Z1144,(R Z4943 u84 84),Z1144,Z1144⟩,⟨Z1838,Z5509,Z1838,Z1838⟩,⟨(R u127 (R u103 Z2833 103) 127),(R (R Z7305 u16 16) u80 80),(R u127 (R u103 Z2833 103) 127),(R u127 (R u103 Z2833 103) 127)⟩⟩,⟨⟨Z470,(R (R Z4300 u84 84) u120 120),Z470,Z470⟩,⟨Z1337,(R Z5073 u84 84),Z1337,Z1337⟩,⟨(R u104 Z2074 104),(R Z5694 u120 120),(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨(R (R (R Z3316 u120 120) u124 124) u126 126),(R (R Z7481 u16 16) u80 80),(R (R (R Z3316 u120 120) u124 124) u126 126),(R (R (R Z3316 u120 120) u124 124) u126 126)⟩⟩,⟨⟨(R Z588 u16 16),Z4568,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1427,(R (R (R Z5201 u42 42) u84 84) u106 106),Z1427,Z1427⟩,⟨(R u62 (R u45 Z2332 45) 62),(R (R Z6322 u16 16) u80 80),(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,⟨Z3564,Z7730,Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3635,(R Z7852 u64 64),(R u65 Z20 65)⟩,⟨(R u109 (R u93 Z660 93) 109),(R (R (R Z4658 u42 42) u106 106) u120 120),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1473 29),Z5238,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2473,Z6434,Z2473,Z2473⟩⟩,⟨⟨Z160,Z3879,Z160,Z160⟩,⟨Z991,Z4833,Z991,Z991⟩,⟨Z1654,(R (R Z5386 u84 84) u120 120),Z1654,Z1654⟩,⟨(R u60 Z2639 60),(R (R Z6932 u16 16) u80 80),(R u60 Z2639 60),(R u60 Z2639 60)⟩⟩,⟨⟨(R u103 Z330 103),Z4172,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1183,(R (R Z4972 u42 42) u106 106),Z1183,Z1183⟩,⟨(R u104 Z1862 104),Z5554,(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨(R (R Z2994 u124 124) u126 126),(R (R Z7421 u16 16) u80 80),(R (R Z2994 u124 124) u126 126),(R (R Z2994 u124 124) u126 126)⟩⟩,⟨⟨Z512,Z4376,Z512,Z512⟩,⟨Z1368,Z5102,Z1368,Z1368⟩,⟨Z2223,(R (R Z5797 u42 42) u106 106),Z2223,Z2223⟩,⟨Z3372,(R Z7551 u64 64),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3677,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z746 u16 16),Z4742,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u29 Z1501 29),(R (R Z5278 u42 42) u106 106),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2516 113),Z6690,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R Z192 u84 84),Z4032,(R Z192 u84 84),(R Z192 u84 84)⟩,⟨(R u93 Z1076 93),Z4904,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1750,Z5434,Z1750,Z1750⟩,⟨(R u113 Z2720 113),(R (R Z7069 u16 16) u80 80),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z354,Z4217,Z354,Z354⟩,⟨(R (R Z1249 u84 84) u120 120),Z5003,(R (R Z1249 u84 84) u120 120),(R (R Z1249 u84 84) u120 120)⟩,⟨(R Z1948 u40 40),Z5602,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u60 Z3056 60),(R (R Z7439 u16 16) u80 80),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨Z545,Z4434,Z545,Z545⟩,⟨Z1395,Z5128,Z1395,Z1395⟩,⟨(R u60 Z2250 60),(R (R Z6042 u16 16) u80 80),(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨Z3428,(R Z7631 u64 64),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3764,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z883,Z4770,Z883,Z883⟩,⟨Z1553,(R (R Z5323 u84 84) u120 120),Z1553,Z1553⟩,⟨(R u113 Z2550 113),(R (R (R Z6792 u16 16) u64 64) u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z263,Z4081,Z263,Z263⟩,⟨Z1127,Z4925,Z1127,Z1127⟩,⟨(R u103 Z1809 103),(R (R Z5466 u42 42) u106 106),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R (R Z2782 u120 120) u126 126),(R (R Z7199 u16 16) u80 80),(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩,⟨⟨Z406,(R Z4266 u84 84),Z406,Z406⟩,⟨Z1307,(R Z5047 u120 120),Z1307,Z1307⟩,⟨(R u103 Z2019 103),Z5654,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R (R u62 (R Z3182 u61 61) 62) u64 64),(R (R (R Z7460 u16 16) u64 64) u80 80),(R (R u62 (R Z3182 u61 61) 62) u64 64),(R (R u62 (R Z3182 u61 61) 62) u64 64)⟩⟩,⟨⟨Z564,Z4517,Z564,Z564⟩,⟨Z1415,(R Z5161 u120 120),Z1415,Z1415⟩,⟨(R u45 Z2303 45),Z6238,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3498,(R Z7679 u24 24),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3830,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z941,Z4802,Z941,Z941⟩,⟨(R u127 (R u93 Z1595 93) 127),(R (R Z5348 u84 84) u120 120),(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,⟨(R u49 Z2589 49),(R Z6826 u24 24),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z290,Z4135,Z290,Z290⟩,⟨Z1148,(R (R Z4948 u84 84) u120 120),Z1148,Z1148⟩,⟨Z1846,Z5515,Z1846,Z1846⟩,⟨(R (R (R Z2864 u24 24) u40 40) u64 64),(R (R Z7400 u16 16) u80 80),(R (R (R Z2864 u24 24) u40 40) u64 64),(R (R (R Z2864 u24 24) u40 40) u64 64)⟩⟩,⟨⟨(R Z481 u42 42),Z4326,(R Z481 u42 42),(R Z481 u42 42)⟩,⟨Z1345,(R Z5077 u84 84),Z1345,Z1345⟩,⟨(R u109 Z2121 109),(R (R Z5718 u42 42) u106 106),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z3320,(R (R Z7486 u16 16) u80 80),Z3320,Z3320⟩⟩,⟨⟨Z594,(R (R Z4594 u42 42) u106 106),Z594,Z594⟩,⟨(R u60 Z1431 60),Z5208,(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u62 (R u45 Z2339 45) 62),(R (R Z6337 u16 16) u80 80),(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩,⟨Z3575,Z7748,Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3642,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z692 u16 16),(R Z4678 u120 120),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R (R u29 Z1483 29) u61 61),(R Z5243 u120 120),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u49 Z2493 49),Z6506,(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨Z165,Z3980,Z165,Z165⟩,⟨Z998,(R (R Z4842 u42 42) u106 106),Z998,Z998⟩,⟨(R Z1658 u80 80),(R Z5403 u84 84),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u60 Z2648 60),(R (R Z6936 u16 16) u80 80),(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨Z334,Z4194,Z334,Z334⟩,⟨Z1193,Z4979,Z1193,Z1193⟩,⟨Z1871,(R (R (R Z5568 u42 42) u106 106) u120 120),Z1871,Z1871⟩,⟨Z2999,(R (R (R Z7425 u16 16) u24 24) u80 80),Z2999,Z2999⟩⟩,⟨⟨Z524,(R (R Z4393 u42 42) u106 106),Z524,Z524⟩,⟨Z1380,Z5106,Z1380,Z1380⟩,⟨Z2230,(R (R Z5838 u42 42) u106 106),Z2230,Z2230⟩,⟨Z3393,(R Z7560 u64 64),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3726,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z771 u80 80),Z4751,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u29 Z1505 29),(R (R Z5293 u42 42) u106 106),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2521 113),(R (R Z6764 u16 16) u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u65 Z221 65),Z4052,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1091,Z4908,Z1091,Z1091⟩,⟨(R Z1762 u106 106),(R Z5439 u120 120),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u62 Z2743 62),(R (R Z7073 u16 16) u80 80),(R u62 Z2743 62),(R u62 Z2743 62)⟩⟩,⟨⟨(R (R (R Z379 u16 16) u24 24) u40 40),(R (R Z4227 u42 42) u106 106),(R (R (R Z379 u16 16) u24 24) u40 40),(R (R (R Z379 u16 16) u24 24) u40 40)⟩,⟨(R (R Z1253 u84 84) u120 120),(R Z5008 u120 120),(R (R Z1253 u84 84) u120 120),(R (R Z1253 u84 84) u120 120)⟩,⟨(R u104 Z1963 104),Z5611,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u60 Z3066 60),(R (R (R Z7443 u16 16) u64 64) u80 80),(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨Z550,Z4452,Z550,Z550⟩,⟨Z1402,Z5133,Z1402,Z1402⟩,⟨(R u60 Z2261 60),(R (R Z6110 u16 16) u80 80),(R u60 Z2261 60),(R u60 Z2261 60)⟩,⟨Z3455,(R (R Z7642 u24 24) u64 64),Z3455,Z3455⟩⟩⟩,⟨⟨⟨Z88,Z3774,Z88,Z88⟩,⟨Z906,(R (R Z4777 u42 42) u106 106),Z906,Z906⟩,⟨(R u29 Z1564 29),(R Z5330 u84 84),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2554 113),Z6800,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z270,(R (R Z4095 u42 42) u106 106),Z270,Z270⟩,⟨Z1133,Z4931,Z1133,Z1133⟩,⟨Z1821,Z5475,Z1821,Z1821⟩,⟨Z2791,(R (R (R Z7295 u16 16) u24 24) u80 80),Z2791,Z2791⟩⟩,⟨⟨(R u65 Z441 65),(R Z4277 u84 84),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1321,Z5060,Z1321,Z1321⟩,⟨(R u104 (R u103 Z2058 103) 104),(R Z5659 u120 120),(R u104 (R u103 Z2058 103) 104),(R u104 (R u103 Z2058 103) 104)⟩,⟨(R u127 Z3246 127),(R (R Z7471 u16 16) u80 80),(R u127 Z3246 127),(R u127 Z3246 127)⟩⟩,⟨⟨Z569,(R (R Z4527 u42 42) u106 106),Z569,Z569⟩,⟨Z1419,Z5178,Z1419,Z1419⟩,⟨(R u109 Z2315 109),(R (R (R Z6301 u16 16) u24 24) u80 80),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3510,Z7716,Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3860,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z954,(R Z4809 u120 120),Z954,Z954⟩,⟨(R (R Z1629 u16 16) u64 64),(R Z5357 u84 84),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2603 113),(R Z6838 u64 64),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z294,Z4147,Z294,Z294⟩,⟨Z1167,Z4955,Z1167,Z1167⟩,⟨(R u104 Z1850 104),(R (R Z5525 u42 42) u106 106),(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R u49 Z2902 49),(R (R Z7405 u16 16) u80 80),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z486,Z4336,Z486,Z486⟩,⟨Z1349,(R Z5082 u84 84),Z1349,Z1349⟩,⟨Z2197,(R (R Z5733 u42 42) u106 106),Z2197,Z2197⟩,⟨Z3326,Z7490,Z3326,Z3326⟩⟩,⟨⟨Z605,Z4599,Z605,Z605⟩,⟨Z1442,Z5213,Z1442,Z1442⟩,⟨(R (R Z2381 u106 106) u126 126),(R (R (R Z6345 u16 16) u64 64) u80 80),(R (R Z2381 u106 106) u126 126),(R (R Z2381 u106 106) u126 126)⟩,⟨Z3594,Z7779,Z3594,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3649,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z714,Z4733,Z714,Z714⟩,⟨(R u93 Z1487 93),Z5253,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u113 Z2508 113),Z6542,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z176,Z3998,Z176,Z176⟩,⟨Z1005,Z4859,Z1005,Z1005⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5419,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R (R Z2677 u84 84) u120 120),(R (R Z6941 u16 16) u80 80),(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩⟩,⟨⟨(R u103 Z341 103),Z4202,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1198,(R (R Z4984 u42 42) u106 106),Z1198,Z1198⟩,⟨(R u109 Z1906 109),Z5587,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u127 Z3037 127),(R (R (R Z7430 u16 16) u24 24) u80 80),(R u127 Z3037 127),(R u127 Z3037 127)⟩⟩,⟨⟨Z531,Z4399,Z531,Z531⟩,⟨Z1384,(R Z5111 u120 120),Z1384,Z1384⟩,⟨(R Z2237 u111 111),(R (R Z5970 u16 16) u80 80),(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨Z3413,(R Z7575 u24 24),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3739,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4755,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u62 (R u29 Z1509 29) 62),(R Z5303 u120 120),(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u49 Z2526 49),(R (R Z6782 u16 16) u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z247,Z4062,Z247,Z247⟩,⟨Z1114,(R (R Z4914 u42 42) u106 106),Z1114,Z1114⟩,⟨(R Z1787 u39 39),Z5448,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u62 Z2749 62),(R (R Z7080 u16 16) u80 80),(R u62 Z2749 62),(R u62 Z2749 62)⟩⟩,⟨⟨Z385,(R Z4238 u120 120),Z385,Z385⟩,⟨(R u29 Z1266 29),Z5023,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z1969,Z5620,Z1969,Z1969⟩,⟨(R (R u60 Z3073 60) u64 64),(R (R Z7450 u16 16) u80 80),(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩,⟨⟨Z556,Z4478,Z556,Z556⟩,⟨Z1407,Z5143,Z1407,Z1407⟩,⟨Z2277,Z6146,Z2277,Z2277⟩,⟨Z3462,(R Z7649 u24 24),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3813,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z927,(R Z4787 u84 84),Z927,Z927⟩,⟨(R u93 Z1581 93),(R Z5335 u84 84),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2558 113),Z6807,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z281,Z4122,Z281,Z281⟩,⟨Z1137,(R Z4938 u84 84),Z1137,Z1137⟩,⟨Z1828,(R (R (R Z5490 u42 42) u106 106) u120 120),Z1828,Z1828⟩,⟨(R u127 (R u103 Z2827 103) 127),(R (R Z7300 u16 16) u80 80),(R u127 (R u103 Z2827 103) 127),(R u127 (R u103 Z2827 103) 127)⟩⟩,⟨⟨Z455,(R (R (R Z4288 u42 42) u84 84) u106 106),Z455,Z455⟩,⟨Z1329,(R (R Z5066 u42 42) u106 106),Z1329,Z1329⟩,⟨(R u104 (R u103 Z2065 103) 104),(R Z5676 u120 120),(R u104 (R u103 Z2065 103) 104),(R u104 (R u103 Z2065 103) 104)⟩,⟨(R u127 (R (R Z3260 u111 111) u125 125) 127),(R (R Z7476 u16 16) u80 80),(R u127 (R (R Z3260 u111 111) u125 125) 127),(R u127 (R (R Z3260 u111 111) u125 125) 127)⟩⟩,⟨⟨Z579,(R Z4538 u120 120),Z579,Z579⟩,⟨(R u60 Z1423 60),(R Z5194 u84 84),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u109 Z2326 109),(R (R Z6310 u16 16) u80 80),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3531,Z7721,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3866,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z960,Z4817,Z960,Z960⟩,⟨Z1637,(R Z5367 u84 84),Z1637,Z1637⟩,⟨(R u113 Z2613 113),(R Z6847 u64 64),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z299,Z4154,Z299,Z299⟩,⟨(R Z1172 u24 24),Z4960,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1854,Z5533,Z1854,Z1854⟩,⟨(R u113 Z2934 113),(R (R (R Z7410 u16 16) u64 64) u80 80),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z497,Z4345,Z497,Z497⟩,⟨Z1354,Z5089,Z1354,Z1354⟩,⟨Z2209,(R (R Z5754 u42 42) u106 106),Z2209,Z2209⟩,⟨Z3333,(R Z7505 u24 24),Z3333,Z3333⟩⟩,⟨⟨(R Z612 u80 80),Z4604,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R Z1462 u124 124),(R Z5218 u120 120),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨Z2435,Z6366,Z2435,Z2435⟩,⟨Z3615,(R Z7822 u64 64),Z3615,Z3615⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30491 ok30491)
