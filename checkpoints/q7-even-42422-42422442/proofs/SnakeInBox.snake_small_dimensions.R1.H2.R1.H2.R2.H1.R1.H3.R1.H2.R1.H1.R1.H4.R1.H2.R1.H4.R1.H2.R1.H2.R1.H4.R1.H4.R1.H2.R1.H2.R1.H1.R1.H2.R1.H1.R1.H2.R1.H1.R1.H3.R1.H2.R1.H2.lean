import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1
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
private def s24332 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 10469531676) (lf 57349) (lf 57349)) (node (lf 15637880999) (lf 117658213859356) (lf 15637880999) (lf 15637880999)) (node (lf 57729796874249) (lf 1130534359360454692) (lf 57729796874249) (lf 57729796874249)) (lf 139104127639757)) (node (node (lf 110511187370117) (lf 112155421147203) (lf 110511187370117) (lf 110511187370117)) (node (lf 16308936883) (lf 100067101294636) (lf 16308936883) (lf 16308936883)) (node (lf 44535523123217) (lf 81373255860236) (lf 44535523123217) (lf 44535523123217)) (lf 14020088513050675216444)) (node (node (lf 29138736029715) (lf 94565516541968) (lf 29138736029715) (lf 29138736029715)) (node (lf 106115288719513) (lf 12080234548) (lf 106115288719513) (lf 106115288719513)) (node (lf 1007709) (lf 114360215797796) (lf 1007709) (lf 1007709)) (lf 3457327)) (node (node (lf 828746454143238280) (lf 100065759117336) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1581121) (lf 138546787516494) (lf 1581121) (lf 1581121)) (node (lf 1990887) (lf 8707908139066776682552) (lf 1990887) (lf 1990887)) (lf 3416479))) (node (node (node (lf 7158066364012550996100) (lf 810742501865848876) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11611234443) (lf 7895990176750040891422) (lf 11611234443) (lf 11611234443)) (node (lf 5302231115) (lf 1130537660177088582) (lf 5302231115) (lf 5302231115)) (lf 16040935598)) (node (node (lf 24740152582149) (lf 13087146062) (lf 24740152582149) (lf 24740152582149)) (node (lf 103916265447573) (lf 1008900882047959084) (lf 103916265447573) (lf 103916265447573)) (node (lf 15034097864) (lf 9002893890470824935436) (lf 15034097864) (lf 15034097864)) (lf 3187075)) (node (node (lf 12147957909) (lf 105558351282192) (lf 12147957909) (lf 12147957909)) (node (lf 1548459) (lf 12214452278) (lf 1548459) (lf 1548459)) (node (lf 2056395) (lf 127555697705016) (lf 2056395) (lf 2056395)) (lf 3506497)) (node (node (lf 990878240020267148) (lf 9298122867041077215256) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 614467) (lf 891797947497889800) (lf 614467) (lf 614467)) (node (lf 7852564517) (lf 8560226107782356140102) (lf 7852564517) (lf 7852564517)) (lf 1335312))) (node (node (node (lf 13221666949) (lf 13087653934) (lf 13221666949) (lf 13221666949)) (node (lf 11611234445) (lf 105563719991326) (lf 11611234445) (lf 11611234445)) (node (lf 114912724082885) (lf 108860778528776) (lf 114912724082885) (lf 114912724082885)) (lf 8389566517)) (node (node (lf 918828892453707914) (lf 917571) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 30239992635415) (lf 7896125293534955274286) (lf 30239992635415) (lf 30239992635415)) (node (lf 120960373522580) (lf 7674674275065304383502) (lf 120960373522580) (lf 120960373522580)) (lf 3457297)) (node (node (lf 118208171548823) (lf 1135030259721961488) (lf 118208171548823) (lf 118208171548823)) (node (lf 4362575901) (lf 105560633098304) (lf 4362575901) (lf 4362575901)) (node (lf 1810589) (lf 129755660517446) (lf 1810589) (lf 1810589)) (lf 3457359)) (node (node (lf 303139) (lf 7895981168451274506268) (lf 303139) (lf 303139)) (node (lf 13758931077) (lf 16845553686) (lf 13758931077) (lf 13758931077)) (lf 6912794663) (lf 963853888912908312))) (node (node (node (lf 13355835527) (lf 918839882200670272) (lf 13355835527) (lf 13355835527)) (node (lf 16040452267) (lf 1008893185466564638) (lf 16040452267) (lf 16040452267)) (node (lf 8707854109071898083468) (lf 8707745983091911983112) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 974965)) (node (node (lf 783713206178758790) (lf 810733698323546128) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 9076653869361651826838) (lf 7896071253637961613364) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 999917328870719638) (lf 135249863294996) (lf 999917328870719638) (lf 999917328870719638)) (lf 3522847)) (node (node (lf 7896026205551422750854) (lf 774702704026288152) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 16980091053) (lf 13422690376) (lf 16980091053) (lf 16980091053)) (node (lf 141302345490641) (lf 130857722298476) (lf 141302345490641) (lf 141302345490641)) (lf 3309923)) (node (node (lf 12148056197) (lf 7896071240443822080028) (lf 12148056197) (lf 12148056197)) (node (lf 57729259987013) (lf 15973179502) (lf 57729259987013) (lf 57729259987013)) (lf 128108541542600) (lf 918823944650850332)))) (node (node (node (node (lf 1204357) (lf 819744752982736926) (lf 1204357) (lf 1204357)) (node (lf 15637880997) (lf 10469900316) (lf 15637880997) (lf 15637880997)) (node (lf 110514274869385) (lf 1130537658029604902) (lf 110514274869385) (lf 110514274869385)) (lf 139104127393965)) (node (node (lf 1006739467) (lf 1008918479804039244) (lf 1006739467) (lf 1006739467)) (node (lf 1482805) (lf 105564659515436) (lf 1482805) (lf 1482805)) (node (lf 62127843418185) (lf 101164465455116) (lf 62127843418185) (lf 62127843418185)) (lf 141304224719037)) (node (node (lf 10182836929063844724740) (lf 864786790262095888) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 12416622745) (lf 123157382692916) (lf 12416622745) (lf 12416622745)) (node (lf 1827037) (lf 134151425392676) (lf 1827037) (lf 1827037)) (lf 3391797)) (node (node (lf 253979) (lf 105563317338136) (lf 253979) (lf 253979)) (node (lf 175926223028284) (lf 123159664394326) (lf 175926223028284) (lf 175926223028284)) (node (lf 1925315) (lf 9003074058645175894072) (lf 1925315) (lf 1925315)) (lf 3383707))) (node (node (node (lf 4630585349) (lf 94568939372588) (lf 4630585349) (lf 4630585349)) (node (lf 15771984011) (lf 7379508364282998194206) (lf 15771984011) (lf 15771984011)) (node (lf 1053954476615417994) (lf 1130534364192292972) (lf 1053954476615417994) (lf 1053954476615417994)) (lf 62129856913489)) (node (node (lf 42334217805837) (lf 1597518) (lf 42334217805837) (lf 42334217805837)) (node (lf 134702859460757) (lf 138550008840236) (lf 134702859460757) (lf 134702859460757)) (node (lf 1728659) (lf 82472901722126) (lf 1728659) (lf 1728659)) (lf 3416479)) (node (node (lf 12147925125) (lf 12885426192) (lf 12147925125) (lf 12147925125)) (node (lf 1564843) (lf 123157516910646) (lf 1564843) (lf 1564843)) (node (lf 6510321741) (lf 135252279214136) (lf 6510321741) (lf 6510321741)) (lf 3195205)) (node (node (lf 1302559) (lf 123155503644696) (lf 1302559) (lf 1302559)) (node (lf 1663171) (lf 1130537656016338952) (lf 1663171) (lf 1663171)) (node (lf 15638241477) (lf 1153049061244076102) (lf 15638241477) (lf 15638241477)) (lf 711652308504789016))) (node (node (node (lf 1543577607) (lf 963869287243235380) (lf 1543577607) (lf 1543577607)) (node (lf 15906349229) (lf 9298059819944828796958) (lf 15906349229) (lf 15906349229)) (node (lf 112713566560397) (lf 130851011411976) (lf 112713566560397) (lf 112713566560397)) (lf 139104664461493)) (node (node (lf 25840603766799) (lf 16913031292) (lf 25840603766799) (lf 25840603766799)) (node (lf 101717107957911) (lf 1008901980485697582) (lf 101717107957911) (lf 101717107957911)) (node (lf 134155184144532) (lf 8781541969884674048014) (lf 134155184144532) (lf 134155184144532)) (lf 3408153)) (node (node (lf 100615985488019) (lf 16912449552) (lf 100615985488019) (lf 100615985488019)) (node (lf 8389107765) (lf 1008911877164236864) (lf 8389107765) (lf 8389107765)) (node (lf 1826911) (lf 17181491270) (lf 1826911) (lf 1826911)) (lf 3391835)) (node (node (lf 1351843) (lf 7895990175650529263644) (lf 1351843) (lf 1351843)) (node (lf 98531217785703672605851654) (lf 16845684774) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 16577847527) (lf 10200834072))) (node (node (node (lf 1122313) (lf 1008913531800387648) (lf 1122313) (lf 1122313)) (node (lf 16040583343) (lf 138549069316126) (lf 16040583343) (lf 16040583343)) (node (lf 61029271330887) (lf 8560181037701221892104) (lf 61029271330887) (lf 61029271330887)) (lf 974905)) (node (node (lf 44531361882121) (lf 774706000279355408) (lf 44531361882121) (lf 44531361882121)) (node (lf 3825655861) (lf 7896107282434980642868) (lf 3825655861) (lf 3825655861)) (node (lf 9076798001593970114710) (lf 101165136543766) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3326245)) (node (node (lf 1677910025) (lf 7895990173451506008088) (lf 1677910025) (lf 1677910025)) (node (lf 4362592303) (lf 13690847308) (lf 4362592303) (lf 4362592303)) (node (lf 140752589668572) (lf 134156391448686) (lf 140752589668572) (lf 140752589668572)) (lf 3162479)) (node (node (lf 56628540203047) (lf 918820091125661724) (lf 56628540203047) (lf 56628540203047)) (node (lf 44535120453641) (lf 16509747227) (lf 44535120453641) (lf 44535120453641)) (lf 16040943819) (lf 85767142006812)))) (node (node (node (node (lf 1204359) (lf 89620801503262) (lf 1204359) (lf 1204359)) (node (lf 1044936279761125512) (lf 7527046288075924013086) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 114912455598217) (lf 1130537659237564472) (lf 114912455598217) (lf 114912455598217)) (lf 1135037413930401964)) (node (node (lf 11476787339) (lf 13691543628) (lf 11476787339) (lf 11476787339)) (node (lf 64325255864341) (lf 8265060173910305767468) (lf 64325255864341) (lf 64325255864341)) (node (lf 62127843418129) (lf 127552744914956) (lf 62127843418129) (lf 62127843418129)) (lf 141304224555201)) (node (node (lf 99516339626131) (lf 864790088797028368) (lf 99516339626131) (lf 99516339626131)) (node (lf 499755) (lf 8265006136212335362102) (lf 499755) (lf 499755)) (node (lf 1810587) (lf 114360350015526) (lf 1810587) (lf 1810587)) (lf 3424567)) (node (node (lf 1269899) (lf 8265060162915189489688) (lf 1269899) (lf 1269899)) (node (lf 141300197744825) (lf 15033303136) (lf 141300197744825) (lf 141300197744825)) (node (lf 8929278100447367282850) (lf 8707755023276515573828) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 13086867472))) (node (node (node (lf 2483200005) (lf 11544059948) (lf 2483200005) (lf 2483200005)) (node (lf 59927477723173) (lf 9297969747952281223198) (lf 59927477723173) (lf 59927477723173)) (node (lf 59928820162573) (lf 76974940848136) (lf 59928820162573) (lf 59928820162573)) (lf 1657386792527921232)) (node (node (lf 112710479093899) (lf 14362001475) (lf 112710479093899) (lf 112710479093899)) (node (lf 9002857885867424759956) (lf 100067235512366) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 16443400389) (lf 108861181181966) (lf 16443400389) (lf 16443400389)) (lf 3383707)) (node (node (lf 47830836387863) (lf 112155421147152) (lf 47830836387863) (lf 47830836387863)) (node (lf 2056371) (lf 109964048269376) (lf 2056371) (lf 2056371)) (node (lf 6241755165) (lf 127556503011396) (lf 6241755165) (lf 6241755165)) (lf 3293511)) (node (node (lf 10551960982613777399822) (lf 6346391615862070296604) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 11953940559313576148996) (lf 10403020812) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16443547845) (lf 1153049061915164752) (lf 16443547845) (lf 16443547845)) (lf 810731500307120152))) (node (node (node (lf 2617368583) (lf 12080930868) (lf 2617368583) (lf 2617368583)) (node (lf 1433647) (lf 9298077834343338311710) (lf 1433647) (lf 1433647)) (node (lf 130306960629957) (lf 7305649318299359805448) (lf 130306960629957) (lf 130306960629957)) (lf 2023543)) (node (node (lf 43433863667727) (lf 783709901133381648) (lf 43433863667727) (lf 43433863667727)) (node (lf 135802102669463) (lf 117659421818926) (lf 135802102669463) (lf 135802102669463)) (node (lf 5839052823) (lf 1153035863346249742) (lf 5839052823) (lf 5839052823)) (lf 3473693)) (node (node (lf 118208171532423) (lf 9297861658262689251352) (lf 118208171532423) (lf 118208171532423)) (node (lf 12953559221) (lf 138551351017536) (lf 12953559221) (lf 12953559221)) (node (lf 6376054863) (lf 134154378182736) (lf 6376054863) (lf 6376054863)) (lf 3318163)) (node (node (lf 1351717) (lf 7527082315773431414812) (lf 1351717) (lf 1351717)) (node (lf 1035945575462789314) (lf 16845930564) (lf 1035945575462789314) (lf 1035945575462789314)) (lf 15503777959) (lf 734173611149213724))) (node (node (node (lf 79791760533807327459983364) (lf 12886237248) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 12953444525) (lf 95669054717996) (lf 12953444525) (lf 12953444525)) (node (lf 100949364581849158054887438) (lf 8781587002582412951560) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (lf 1024123)) (node (node (lf 1225023080250834952) (lf 1008893184392282128) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 35737953542169) (lf 8265060178308352278580) (lf 35737953542169) (lf 35737953542169)) (node (lf 5839069209) (lf 130851950936086) (lf 5839069209) (lf 5839069209)) (lf 3309867)) (node (node (lf 3825410057) (lf 6715425574329711493144) (lf 3825410057) (lf 3825410057)) (node (lf 4228243487) (lf 1008918474234003532) (lf 4228243487) (lf 4228243487)) (node (lf 843877) (lf 17181868148) (lf 843877) (lf 843877)) (lf 3457393)) (node (node (lf 10847144912192639614982) (lf 112160655638556) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 5436416069) (lf 2097179) (lf 5436416069) (lf 5436416069)) (lf 68727060930667) (lf 963877533110681628)))) (node (node (node (node (lf 1335435) (lf 10940039198) (lf 1335435) (lf 1335435)) (node (lf 7181017131) (lf 774706004842872862) (lf 7181017131) (lf 7181017131)) (node (lf 1044945627757707400) (lf 1044942876092203076) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 13503516619794991923246)) (node (node (lf 1155085) (lf 117653516173379) (lf 1155085) (lf 1155085)) (node (lf 93091568025198314593337364) (lf 1135001672419491884) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 62128917192721) (lf 135249326424076) (lf 62128917192721) (lf 62128917192721)) (lf 141304157438144)) (node (node (lf 99516339658901) (lf 12080021520) (lf 99516339658901) (lf 99516339658901)) (node (lf 417835) (lf 109963377180726) (lf 417835) (lf 417835)) (node (lf 1826971) (lf 135251071254566) (lf 1826971) (lf 1826971)) (lf 3375425)) (node (node (lf 10478164998020038606868) (lf 83570400542744) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 17248559289) (lf 16845438984) (lf 17248559289) (lf 17248559289)) (node (lf 7047258149) (lf 8781587035567761784900) (lf 7047258149) (lf 7047258149)) (lf 7516741648))) (node (node (node (lf 13221568645) (lf 864786796906020910) (lf 13221568645) (lf 13221568645)) (node (lf 11068532857727317475340) (lf 7527136360068471586846) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 100344827885064449117683724) (lf 1153003977105915912) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 16309182643)) (node (node (lf 112711552966797) (lf 15033172035) (lf 112711552966797) (lf 112711552966797)) (node (lf 1499191) (lf 8265006131814288850990) (lf 1499191) (lf 1499191)) (node (lf 14832672917) (lf 130851414065166) (lf 14832672917) (lf 14832672917)) (lf 3326217)) (node (node (lf 100615582834835) (lf 7516831760) (lf 100615582834835) (lf 100615582834835)) (node (lf 9224227824150015983770) (lf 9298077853035035983936) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 16980386013) (lf 135253084520516) (lf 16980386013) (lf 16980386013)) (lf 3490125)) (node (node (lf 999886538786652302) (lf 8264852999531353325596) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 112713432342661) (lf 16845488142) (lf 112713432342661) (lf 112713432342661)) (node (lf 7047274535) (lf 1153055660595642472) (lf 7047274535) (lf 7047274535)) (lf 918817891968114712))) (node (node (node (lf 10134560903) (lf 12215148598) (lf 10134560903) (lf 10134560903)) (node (lf 11142328842320922066958) (lf 86868935426078) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 8117504253868195217548) (lf 1153022668803866632) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 135805928259798)) (node (node (lf 86871016292486) (lf 83570400100368) (lf 86871016292486) (lf 86871016292486)) (node (lf 7010591510958326464662) (lf 7084369478396991160372) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 135804116164759) (lf 1153003977911222292) (lf 135804116164759) (lf 135804116164759)) (lf 3408159)) (node (node (lf 7895918115861830975622) (lf 7895918115857467949080) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12685058221) (lf 13422411848) (lf 12685058221) (lf 12685058221)) (node (lf 15101321375) (lf 130857453863016) (lf 15101321375) (lf 15101321375)) (lf 3490145)) (node (node (lf 10773348927598900822020) (lf 98966515908636) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1035945575395639430) (lf 15570526312) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 7584161865) (lf 819744752848519196))) (node (node (node (lf 9740205143287027277828) (lf 109962102440008) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 1466419) (lf 810742498443296812) (lf 1466419) (lf 1466419)) (node (lf 62127843434573) (lf 1153049057083326472) (lf 62127843434573) (lf 62127843434573)) (lf 2056435)) (node (node (lf 14161191059) (lf 810742494416699408) (lf 14161191059) (lf 14161191059)) (node (lf 106115288719541) (lf 963869282075787316) (lf 106115288719541) (lf 106115288719541)) (node (lf 794649) (lf 91270471270436) (lf 794649) (lf 794649)) (lf 3506477)) (node (node (lf 101715094462601) (lf 9297969744653746339864) (lf 101715094462601) (lf 101715094462601)) (node (lf 12819292335) (lf 138552156323916) (lf 12819292335) (lf 12819292335)) (node (lf 1990885) (lf 7674728341350577111096) (lf 1990885) (lf 1990885)) (lf 3187075)) (node (node (lf 1368229) (lf 1134992876326469660) (lf 1368229) (lf 1368229)) (node (lf 4899512329) (lf 1130504672546062372) (lf 4899512329) (lf 4899512329)) (lf 62129722466349) (lf 107212853608476))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 13087506460) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1515685) (lf 1008892085954936860) (lf 1515685) (lf 1515685)) (node (lf 7047028745) (lf 1130537657895387172) (lf 7047028745) (lf 7047028745)) (lf 139104127639725)) (node (node (lf 13490004101) (lf 112163272900684) (lf 13490004101) (lf 13490004101)) (node (lf 12282388627) (lf 864785691690139692) (lf 12282388627) (lf 12282388627)) (node (lf 62128917192783) (lf 8707529812508821061644) (lf 62128917192783) (lf 62128917192783)) (lf 14020088513050138345532)) (node (node (lf 29139004465171) (lf 1135001672419213328) (lf 29139004465171) (lf 29139004465171)) (node (lf 12416639129) (lf 963869283820683316) (lf 12416639129) (lf 12416639129)) (node (lf 778315) (lf 127554355527716) (lf 778315) (lf 778315)) (lf 3506479)) (node (node (lf 101165338640520) (lf 7527136356769936703512) (lf 101165338640520) (lf 101165338640520)) (node (lf 1441187619047702584) (lf 917582) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1892547) (lf 9003056044246666379320) (lf 1892547) (lf 1892547)) (lf 3473789))) (node (node (node (lf 872488965) (lf 819749701120606252) (lf 872488965) (lf 872488965)) (node (lf 15772000427) (lf 8264925058224903012382) (lf 15772000427) (lf 15772000427)) (node (lf 15772262603) (lf 1130537662458789992) (lf 15772262603) (lf 15772262603)) (lf 16040902830)) (node (node (lf 24740957921293) (lf 138551552344142) (lf 24740957921293) (lf 24740957921293)) (node (lf 134702859493557) (lf 9298167914032467279916) (lf 134702859493557) (lf 134702859493557)) (node (lf 1728595) (lf 8707800028486463782924) (lf 1728595) (lf 1728595)) (lf 3260675)) (node (node (lf 99516339626117) (lf 1008911876090232848) (lf 99516339626117) (lf 99516339626117)) (node (lf 1548443) (lf 117659958689846) (lf 1548443) (lf 1548443)) (node (lf 1663131) (lf 129754720993336) (lf 1663131) (lf 1663131)) (lf 3522881)) (node (node (lf 990895282651873428) (lf 117657945423896) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 680003) (lf 1130512367248523272) (lf 680003) (lf 680003)) (node (lf 6778560549) (lf 9002947965552190685254) (lf 6778560549) (lf 6778560549)) (lf 548880))) (node (node (node (lf 13221798021) (lf 864790095440904244) (lf 13221798021) (lf 13221798021)) (node (lf 15906218155) (lf 900806792127774750) (lf 15906218155) (lf 15906218155)) (node (lf 130306155323595) (lf 114358336749576) (lf 130306155323595) (lf 130306155323595)) (lf 16980549875)) (node (node (lf 918828892453707908) (lf 1597552) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 65424633159703) (lf 918829989012013102) (lf 65424633159703) (lf 65424633159703)) (node (lf 134155184259220) (lf 7674728318260832927758) (lf 134155184259220) (lf 134155184259220)) (lf 3490065)) (node (node (lf 100615582834823) (lf 15033171984) (lf 100615582834823) (lf 100615582834823)) (node (lf 8389140541) (lf 1135012667535769664) (lf 8389140541) (lf 8389140541)) (node (lf 16980353229) (lf 130855172161606) (lf 16980353229) (lf 16980353229)) (lf 3490127)) (node (node (lf 319523) (lf 9297933718055750565916) (lf 319523) (lf 319523)) (node (lf 8412634141899923931268) (lf 11007123492) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 16040927463) (lf 1008913529116033048))) (node (node (node (lf 13355901063) (lf 105564055650368) (lf 13355901063) (lf 13355901063)) (node (lf 11745419407) (lf 123155906297886) (lf 11745419407) (lf 11745419407)) (node (lf 61028331806791) (lf 9002893888271801679880) (lf 61028331806791) (lf 61028331806791)) (lf 7986913337)) (node (node (lf 9346855575561) (lf 864776894657298448) (lf 9346855575561) (lf 9346855575561)) (node (lf 1515577) (lf 9298023803242437673012) (lf 1515577) (lf 1515577)) (node (lf 1108007568553951382) (lf 17181081620) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3178789)) (node (node (lf 1253401) (lf 7895981166252251250712) (lf 1253401) (lf 1253401)) (node (lf 16980091037) (lf 138551887888456) (lf 16980091037) (lf 16980091037)) (node (lf 141302345474257) (lf 134156257230956) (lf 141302345474257) (lf 141302345474257)) (lf 3178857)) (node (node (lf 99517413499013) (lf 105563585773596) (lf 99517413499013) (lf 99517413499013)) (node (lf 40136939708425) (lf 16846274670) (lf 40136939708425) (lf 40136939708425)) (lf 16040960235) (lf 918820090991370268)))) (node (node (node (node (lf 1335429) (lf 864780749256523806) (lf 1335429) (lf 1335429)) (node (lf 1515657) (lf 138548935098396) (lf 1515657) (lf 1515657)) (node (lf 128107132035271) (lf 1130538757541249062) (lf 128107132035271) (lf 128107132035271)) (lf 1135037413930598604)) (node (node (lf 9597722763) (lf 112157702848579) (lf 9597722763) (lf 9597722763)) (node (lf 29140480991253) (lf 109962706092076) (lf 29140480991253) (lf 29140480991253)) (node (lf 44535388905489) (lf 107761535320076) (lf 44535388905489) (lf 44535388905489)) (lf 9445872513900345000124)) (node (node (lf 86321931657363) (lf 95662746484752) (lf 86321931657363) (lf 86321931657363)) (node (lf 12953526425) (lf 1135006070466281524) (lf 12953526425) (lf 12953526425)) (node (lf 1810643) (lf 135250937036836) (lf 1810643) (lf 1810643)) (lf 3424565)) (node (node (lf 1286299) (lf 109961363914776) (lf 1286299) (lf 1286299)) (node (lf 175926223028280) (lf 14362214486) (lf 175926223028280) (lf 175926223028280)) (node (lf 1925283) (lf 9076897063737167347768) (lf 1925283) (lf 1925283)) (lf 112161125400592))) (node (node (node (lf 1409392645) (lf 1008900885470511148) (lf 1409392645) (lf 1409392645)) (node (lf 8633859947400709554314) (lf 810734799580200990) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1679437) (lf 1108016358472204398) (lf 1679437) (lf 1679437)) (lf 62129722695761)) (node (node (lf 81000834017446539126980612) (lf 117658683834454) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 134702322458773) (lf 98967723868206) (lf 134702322458773) (lf 134702322458773)) (node (lf 16309215443) (lf 7674521152677973508110) (lf 16309215443) (lf 16309215443)) (lf 3482023)) (node (node (lf 6641530511650192507012) (lf 109956397858832) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 2056383) (lf 12214730806) (lf 2056383) (lf 2056383)) (node (lf 8389402717) (lf 17181376568) (lf 8389402717) (lf 8389402717)) (lf 3293509)) (node (node (lf 10551816850382935736334) (lf 1134990677303492632) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 1728707) (lf 1130538755527983112) (lf 1728707) (lf 1728707)) (node (lf 15638241445) (lf 8781713137456840015942) (lf 15638241445) (lf 15638241445)) (lf 774708756306296856))) (node (node (node (lf 2617319431) (lf 1008913530995081268) (lf 2617319431) (lf 2617319431)) (node (lf 15906218125) (lf 109961766567966) (lf 15906218125) (lf 15906218125)) (node (lf 130306155323589) (lf 134149546344456) (lf 130306155323589) (lf 130306155323589)) (lf 16980549813)) (node (node (lf 43432789811215) (lf 702645106632753168) (lf 43432789811215) (lf 43432789811215)) (node (lf 135802102669491) (lf 95665028448302) (lf 135802102669491) (lf 135802102669491)) (node (lf 1761367) (lf 8560226076996030562318) (lf 1761367) (lf 1761367)) (lf 3375389)) (node (node (lf 118208171532435) (lf 6346382606463792283672) (lf 118208171532435) (lf 118208171532435)) (node (lf 4094009373) (lf 9298167925027583557696) (lf 4094009373) (lf 4094009373)) (node (lf 6510338135) (lf 127557308317776) (lf 6510338135) (lf 6510338135)) (lf 3473755)) (node (node (lf 1368227) (lf 8264925057125391384604) (lf 1368227) (lf 1368227)) (node (lf 98531217821732469624815622) (lf 12349038648) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 16040911047) (lf 10939990040))) (node (node (node (lf 13745036271621) (lf 105564055928896) (lf 13745036271621) (lf 13745036271621)) (node (lf 16040452239) (lf 6715398563727063498796) (lf 16040452239) (lf 16040452239)) (node (lf 61028197523471) (lf 9002902895471056437256) (lf 61028197523471) (lf 61028197523471)) (lf 958569)) (node (node (lf 1224988445433233416) (lf 864777994168942608) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 35737953558553) (lf 109963242962996) (lf 35737953558553) (lf 35737953558553)) (node (lf 794711) (lf 108861718052886) (lf 794711) (lf 794711)) (lf 3162407)) (node (node (lf 3825410071) (lf 8264925054926368129048) (lf 3825410071) (lf 3825410071)) (node (lf 4362592287) (lf 8265105227498765598796) (lf 4362592287) (lf 4362592287)) (node (lf 1153045214564942032) (lf 135255903092846) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3285391)) (node (node (lf 10846928735012479320070) (lf 7896125283639350624284) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 7047028807) (lf 16510050422) (lf 7047028807) (lf 7047028807)) (lf 15772246187) (lf 107212853329948)))) (node (node (node (node (lf 1335431) (lf 107212987547678) (lf 1335431) (lf 1335431)) (node (lf 1400875) (lf 774706002561171486) (lf 1400875) (lf 1400875)) (node (lf 128107132035209) (lf 1130538758749208632) (lf 128107132035209) (lf 128107132035209)) (lf 1135037413527748780)) (node (node (lf 13624270987) (lf 13690830915) (lf 13624270987) (lf 13624270987)) (node (lf 64324987297813) (lf 918828889500385324) (lf 64324987297813) (lf 64324987297813)) (node (lf 62128917192777) (lf 129751768203276) (lf 62128917192777) (lf 62128917192777)) (lf 17249042656)) (node (node (lf 10537312403) (lf 900818886352863248) (lf 10537312403) (lf 10537312403)) (node (lf 516147) (lf 9298023804341949300790) (lf 516147) (lf 516147)) (node (lf 1827027) (lf 127554489745446) (lf 1827027) (lf 1827027)) (lf 3359035)) (node (node (lf 1286173) (lf 918817894384107544) (lf 1286173) (lf 1286173)) (node (lf 17248559295) (lf 138553498501216) (lf 17248559295) (lf 17248559295)) (node (lf 1876069) (lf 9002902928456405270596) (lf 1876069) (lf 1876069)) (lf 117653516083216))) (node (node (node (lf 4630814725) (lf 13087637548) (lf 4630814725) (lf 4630814725)) (node (lf 59926403915789) (lf 98966650126366) (lf 59926403915789) (lf 59926403915789)) (node (lf 59928551661581) (lf 81372987424776) (lf 59928551661581) (lf 59928551661581)) (lf 16577896691)) (node (node (lf 95118293049477) (lf 14362894422) (lf 95118293049477) (lf 95118293049477)) (node (lf 9002839869819446395028) (lf 7379562416274619760686) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14161584277) (lf 114358739402766) (lf 14161584277) (lf 14161584277)) (lf 3178761)) (node (node (lf 47832447000599) (lf 112157702848528) (lf 47832447000599) (lf 47832447000599)) (node (lf 1400987) (lf 918839882334961728) (lf 1400987) (lf 1400987)) (node (lf 8389369885) (lf 129755526299716) (lf 8389369885) (lf 8389369885)) (lf 3375437)) (node (node (lf 86441664369572064459407374) (lf 6641539521041959993372) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 11953940561512599404548) (lf 16845471756) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 16443547813) (lf 1153056758496673872) (lf 16443547813) (lf 16443547813)) (lf 819744752580083736))) (node (node (node (lf 2617434119) (lf 12080144436) (lf 2617434119) (lf 2617434119)) (node (lf 25841409253391) (lf 112160789856286) (lf 25841409253391) (lf 25841409253391)) (node (lf 121509793800333) (lf 7674593206973476683784) (lf 121509793800333) (lf 121509793800333)) (lf 7986667575)) (node (node (lf 96217938911371) (lf 819738698689216528) (lf 96217938911371) (lf 96217938911371)) (node (lf 100617327796375) (lf 123156980039726) (lf 100617327796375) (lf 100617327796375)) (node (lf 7986667543) (lf 1153051256509267982) (lf 7986667543) (lf 7986667543)) (lf 3490077)) (node (node (lf 118209782210711) (lf 85772107743256) (lf 118209782210711) (lf 118209782210711)) (node (lf 12953559213) (lf 8265060189303468556360) (lf 12953559213) (lf 12953559213)) (node (lf 6376054815) (lf 135253889826896) (lf 6376054815) (lf 6376054815)) (lf 3375457)) (node (node (lf 55528894341157) (lf 810733700068573212) (lf 55528894341157) (lf 55528894341157)) (node (lf 963880284776317062) (lf 13288824902) (lf 963880284776317062) (lf 963880284776317062)) (lf 9076870068535266164902) (lf 774708756574732316))) (node (node (node (lf 9740205138888510980100) (lf 12885450816) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1581231) (lf 7084360466799689891884) (lf 1581231) (lf 1581231)) (node (lf 100949364644900102929465358) (lf 9002947931467330224136) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 1007731)) (node (node (lf 1543675923) (lf 86868935032848) (lf 1543675923) (lf 1543675923)) (node (lf 4362543157) (lf 918833287546896436) (lf 4362543157) (lf 4362543157)) (node (lf 712729) (lf 135249997512726) (lf 712729) (lf 712729)) (lf 3375405)) (node (node (lf 10330428896601853558792) (lf 7084360455804573614104) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 12953575607) (lf 9298167931624653324364) (lf 12953575607) (lf 12953575607)) (node (lf 106994141370981130044981282) (lf 17181884534) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3482023)) (node (node (lf 12282355879) (lf 963856087936253980) (lf 12282355879) (lf 12282355879)) (node (lf 57729796874309) (lf 2097307) (lf 57729796874309) (lf 57729796874309)) (lf 68727060930661) (lf 1008895937198424092)))) (node (node (node (node (lf 1597579) (lf 10603749406) (lf 1597579) (lf 1597579)) (node (lf 3154468875) (lf 9297933719155262193694) (lf 3154468875) (lf 3154468875)) (node (lf 1044949476249747592) (lf 1130531062973005892) (lf 1044949476249747592) (lf 1044949476249747592)) (lf 16040935654)) (node (node (lf 15944059559947) (lf 117660831105102) (lf 15944059559947) (lf 15944059559947)) (node (lf 101716973740181) (lf 11543363628) (lf 101716973740181) (lf 101716973740181)) (node (lf 123709085556937) (lf 17181016076) (lf 123709085556937) (lf 123709085556937)) (lf 17248813248)) (node (node (lf 10537345173) (lf 12214255632) (lf 10537345173) (lf 10537345173)) (node (lf 94905178124558540946620442) (lf 8265060179407863906358) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1728715) (lf 17181229094) (lf 1728715) (lf 1728715)) (lf 3408193)) (node (node (lf 10478164998020038606860) (lf 1134990677303214104) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 1153027620231151800) (lf 1130494775062216712) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7315693637) (lf 9002947964452679057476) (lf 7315693637) (lf 7315693637)) (lf 13087146000))) (node (node (node (lf 10000375941) (lf 918829992434565166) (lf 10000375941) (lf 10000375941)) (node (lf 11068532865973856059404) (lf 864777995108745246) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 100344827939109294114947084) (lf 90169080578056) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 9224480056519836713138)) (node (node (lf 774704907278172292) (lf 15033983072) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 34638441930791) (lf 105564793733166) (lf 34638441930791) (lf 34638441930791)) (node (lf 16443482261) (lf 134149948997646) (lf 16443482261) (lf 16443482261)) (lf 3178765)) (node (node (lf 118207768879251) (lf 638992) (lf 118207768879251) (lf 118207768879251)) (node (lf 1548349) (lf 112163071557696) (lf 1548349) (lf 1548349)) (node (lf 15101304989) (lf 17181474884) (lf 15101304989) (lf 15101304989)) (lf 3539277)) (node (node (lf 999903581552459926) (lf 711654510547943452) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 15369576645) (lf 1130493675953225742) (lf 15369576645) (lf 15369576645)) (node (lf 7449927719) (lf 1153056760107286632) (lf 7449927719) (lf 7449927719)) (lf 918841536568459288))) (node (node (node (lf 13355786375) (lf 12214362166) (lf 13355786375) (lf 13355786375)) (node (lf 11142328850567594852366) (lf 10603839518) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 8707800064226900869260) (lf 7305793433487435923464) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 135805928259766)) (node (node (lf 95667109314694) (lf 10200743952) (lf 95667109314694) (lf 95667109314694)) (node (lf 9076653869361651925158) (lf 7379517383576880857140) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 135804653068487) (lf 101165002326036) (lf 135804653068487) (lf 135804653068487)) (lf 3440927)) (node (node (lf 7896026205551489900690) (lf 9297870665461944008728) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 12685058205) (lf 117661166649416) (lf 12685058205) (lf 12685058205)) (node (lf 14967038111) (lf 134155988795496) (lf 14967038111) (lf 14967038111)) (lf 3514795)) (node (node (lf 88255274414894044026257412) (lf 8264961085922410414108) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1646665) (lf 16846225512) (lf 1646665) (lf 1646665)) (lf 13282160193960349040712) (lf 864780749122306076))) (node (node (node (lf 10268778631) (lf 1135017068199903304) (lf 10268778631) (lf 10268778631)) (node (lf 3691421747) (lf 9297969755648862617644) (lf 3691421747) (lf 3691421747)) (node (lf 44535523155985) (lf 8781713103371979554824) (lf 44535523155985) (lf 44535523155985)) (lf 2056427)) (node (node (lf 12013723795) (lf 918828887084204048) (lf 12013723795) (lf 12013723795)) (node (lf 12416639157) (lf 1008905279020580916) (lf 12416639157) (lf 12416639157)) (node (lf 598041) (lf 101166076067876) (lf 598041) (lf 598041)) (lf 3522861)) (node (node (lf 828746454143238280) (lf 98966247473176) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12819292319) (lf 1008923970718318670) (lf 12819292319) (lf 12819292319)) (node (lf 1876163) (lf 8560226100085774745656) (lf 1876163) (lf 1876163)) (lf 3219847)) (node (node (lf 1515687) (lf 10469621788) (lf 1515687) (lf 1515687)) (node (lf 57729259970569) (lf 1130511269615927332) (lf 57729259970569) (lf 57729259970569)) (lf 68726792429613) (lf 1134996726765027356))))) (node (node (node (node (node (lf 1106053) (lf 774708756708950046) (lf 1106053) (lf 1106053)) (node (lf 1351817) (lf 9298167905236374257692) (lf 1351817) (lf 1351817)) (node (lf 114912455614661) (lf 1130538757407031332) (lf 114912455614661) (lf 114912455614661)) (lf 139104127590605)) (node (node (lf 13490135177) (lf 963882483530252364) (lf 13490135177) (lf 13490135177)) (node (lf 16308953267) (lf 7896071249239915102252) (lf 16308953267) (lf 16308953267)) (node (lf 53331750412305) (lf 90169349013516) (lf 53331750412305) (lf 53331750412305)) (lf 114852565098911132447113276)) (node (node (lf 29139004497941) (lf 11543085072) (lf 29139004497941) (lf 29139004497941)) (node (lf 12953526453) (lf 117659824472116) (lf 12953526453) (lf 12953526453)) (node (lf 1007711) (lf 129753378816036) (lf 1007711) (lf 1007711)) (lf 3522863)) (node (node (lf 101165338624136) (lf 864774696573861912) (lf 101165338624136) (lf 101165338624136)) (node (lf 1441187619047702584) (lf 16912449614) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1892515) (lf 9076843020541638803512) (lf 1892515) (lf 1892515)) (lf 3506557))) (node (node (node (lf 1409359877) (lf 864785697394393132) (lf 1409359877) (lf 1409359877)) (node (lf 11745452171) (lf 783713204097630238) (lf 11745452171) (lf 11745452171)) (node (lf 13758980235) (lf 1130538761970434152) (lf 13758980235) (lf 13758980235)) (lf 62129856946281)) (node (node (lf 42333143965709) (lf 1335374) (lf 42333143965709) (lf 42333143965709)) (node (lf 134702591025317) (lf 123156845821996) (lf 134702591025317) (lf 134702591025317)) (node (lf 1761491) (lf 1153051256375050252) (lf 1761491) (lf 1761491)) (lf 3293443)) (node (node (lf 10537312389) (lf 105560632983568) (lf 10537312389) (lf 10537312389)) (node (lf 2056381) (lf 1008906379606097974) (lf 2056381) (lf 2056381)) (node (lf 9224371956932425629850) (lf 130854232637496) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3547567)) (node (node (lf 990895282651873420) (lf 1008889886931681304) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1614019) (lf 1044920334828765192) (lf 1614019) (lf 1614019)) (node (lf 15906709733) (lf 1153035867104346182) (lf 15906709733) (lf 15906709733)) (lf 1597456))) (node (node (node (lf 1105927) (lf 900818892459933748) (lf 1105927) (lf 1105927)) (node (lf 12684992677) (lf 7896107270340352737310) (lf 12684992677) (lf 12684992677)) (node (lf 114912724082829) (lf 127552476479496) (lf 114912724082829) (lf 114912724082829)) (lf 139104664576181)) (node (node (lf 1171471) (lf 16912769148) (lf 1171471) (lf 1171471)) (node (lf 93694038668630720082395158) (lf 112161863598126) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 134154513055892) (lf 7674737325460087685134) (lf 134154513055892) (lf 134154513055892)) (lf 3522833)) (node (node (lf 118207768879239) (lf 138546787516432) (lf 118207768879239) (lf 118207768879239)) (node (lf 4094074925) (lf 12885540928) (lf 4094074925) (lf 4094074925)) (node (lf 14832738461) (lf 134153707094086) (lf 14832738461) (lf 14832738461)) (lf 3539279)) (node (node (lf 352291) (lf 94568469331996) (lf 352291) (lf 352291)) (node (lf 1630279) (lf 16845668388) (lf 1630279) (lf 1630279)) (lf 16577798375) (lf 89620399128600))) (node (node (node (lf 13356032135) (lf 963875884313002048) (lf 13356032135) (lf 13356032135)) (node (lf 16040452263) (lf 1134993975838375966) (lf 16040452263) (lf 16040452263)) (node (lf 44535523106831) (lf 1153029265873731592) (lf 44535523106831) (lf 44535523106831)) (lf 974953)) (node (node (lf 44531361898509) (lf 900805692213133328) (lf 44531361898509) (lf 44531361898509)) (node (lf 35737953558581) (lf 105565196386356) (lf 35737953558581) (lf 35737953558581)) (node (lf 1108003719927611542) (lf 1153022669609173012) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3195173)) (node (node (lf 31337759301653) (lf 774702706307989528) (lf 31337759301653) (lf 31337759301653)) (node (lf 1564735) (lf 1008918473160114252) (lf 1564735) (lf 1564735)) (node (lf 1153045214564942032) (lf 135255768875116) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3211625)) (node (node (lf 8412526040113556504708) (lf 9298059818845317169180) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 5436416071) (lf 16375832692) (lf 5436416071) (lf 5436416071)) (lf 15906726091) (lf 918841536836894748)))) (node (node (node (node (lf 1597573) (lf 918823944785068062) (lf 1597573) (lf 1597573)) (node (lf 1908921) (lf 6641602572536254922782) (lf 1908921) (lf 1908921)) (node (lf 114912455614601) (lf 1130531062167699512) (lf 114912455614601) (lf 114912455614601)) (lf 1135037413930598572)) (node (node (lf 11476770955) (lf 112163273179212) (lf 11476770955) (lf 11476770955)) (node (lf 31339638464533) (lf 918828887218683948) (lf 31339638464533) (lf 31339638464533)) (node (lf 62128917192781) (lf 108861046964236) (lf 62128917192781) (lf 62128917192781)) (lf 9445872513899808129212)) (node (node (lf 99516071190675) (lf 1135002771930857488) (lf 99516071190675) (lf 99516071190675)) (node (lf 864792845495992472) (lf 12080513076) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 1810635) (lf 17181212708) (lf 1810635) (lf 1810635)) (lf 3359031)) (node (node (lf 1302683) (lf 918817892102406168) (lf 1302683) (lf 1302683)) (node (lf 175926223011896) (lf 138552827412566) (lf 175926223011896) (lf 175926223011896)) (node (lf 1990851) (lf 7674737355146901635140) (lf 1990851) (lf 1990851)) (lf 112155286855696))) (node (node (node (lf 2483134469) (lf 94568939651116) (lf 2483134469) (lf 2483134469)) (node (lf 1417261) (lf 8264952079822667284510) (lf 1417261) (lf 1417261)) (node (lf 59928820162629) (lf 1130538762373087342) (lf 59928820162629) (lf 59928820162629)) (lf 1657386792662171728)) (node (node (lf 81000834017453136196747268) (lf 1135024766928781398) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 6936804533563976614036) (lf 7896026214343152943150) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14430134419) (lf 90169483231246) (lf 14430134419) (lf 14430134419)) (lf 3514795)) (node (node (lf 1237015) (lf 109958679560208) (lf 1237015) (lf 1237015)) (node (lf 1466539) (lf 138550679928886) (lf 1466539) (lf 1466539)) (node (lf 6510321693) (lf 108864805060676) (lf 6510321693) (lf 6510321693)) (lf 3342661)) (node (node (lf 10551960965571011592206) (lf 10201464856) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1613893) (lf 140747891343368) (lf 1613893) (lf 1613893)) (node (lf 16443613413) (lf 1153056757825585222) (lf 16443613413) (lf 16443613413)) (lf 774702703288090648))) (node (node (node (lf 4764803079) (lf 98966986162228) (lf 4764803079) (lf 4764803079)) (node (lf 130304812884109) (lf 918821190637289502) (lf 130304812884109) (lf 130304812884109)) (node (lf 114912724033677) (lf 135249057988616) (lf 114912724033677) (lf 114912724033677)) (lf 16443547829)) (node (node (lf 43433863553039) (lf 711652306021711888) (lf 43433863553039) (lf 43433863553039)) (node (lf 105015777091735) (lf 11677581358) (lf 105015777091735) (lf 105015777091735)) (node (lf 5839151175) (lf 8707800029585975410702) (lf 5839151175) (lf 5839151175)) (lf 3391773)) (node (node (lf 118209782145171) (lf 6420169582758764707864) (lf 118209782145171) (lf 118209782145171)) (node (lf 8389107757) (lf 123158187999296) (lf 8389107757) (lf 8389107757)) (node (lf 6510338127) (lf 129756331606096) (lf 6510338127) (lf 6510338127)) (lf 3490139)) (node (node (lf 1400995) (lf 783712104586002460) (lf 1400995) (lf 1400995)) (node (lf 127008023060679) (lf 16845832248) (lf 127008023060679) (lf 127008023060679)) (lf 16577781959) (lf 10201096216))) (node (node (node (lf 40133852274697) (lf 105560633008192) (lf 40133852274697) (lf 40133852274697)) (node (lf 8781505959233624260750) (lf 7084333445201925619756) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 100949364644900102929465414) (lf 1153030365385375752) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 958521)) (node (node (lf 1225023080250851340) (lf 918821190502694928) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 4362543159) (lf 918833285265195060) (lf 4362543159) (lf 4362543159)) (node (lf 6510272537) (lf 114359276273686) (lf 6510272537) (lf 6510272537)) (lf 3211559)) (node (node (lf 1677893641) (lf 9297942723055982067736) (lf 1677893641) (lf 1677893641)) (node (lf 4228309039) (lf 963882477960216652) (lf 4228309039) (lf 4228309039)) (node (lf 140752589668560) (lf 17181818990) (lf 140752589668560) (lf 140752589668560)) (lf 3375473)) (node (node (lf 10847144912193109418018) (lf 918820093407363100) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 4899528713) (lf 16509788278) (lf 4899528713) (lf 4899528713)) (lf 9224444023324234301610) (lf 963856087935901724)))) (node (node (node (node (lf 1597575) (lf 89620801781790) (lf 1597575) (lf 1597575)) (node (lf 3154485291) (lf 7895981169550786134046) (lf 3154485291) (lf 3154485291)) (node (lf 1044949476249747652) (lf 891820488761327684) (lf 1044949476249747652) (lf 1044949476249747652)) (lf 1957999)) (node (node (lf 13624500363) (lf 13691805772) (lf 13624500363) (lf 13624500363)) (node (lf 93089501971846011145191444) (lf 112161729380396) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 53331750363153) (lf 130851279847436) (lf 53331750363153) (lf 53331750363153)) (lf 17249042624)) (node (node (lf 12147925139) (lf 918833285130780688) (lf 12147925139) (lf 12147925139)) (node (lf 516139) (lf 105565330604086) (lf 516139) (lf 516139)) (node (lf 1827019) (lf 129753513033766) (lf 1827019) (lf 1827019)) (lf 3391803)) (node (node (lf 10478020865789331144716) (lf 112160387203096) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 12953559225) (lf 16912449648) (lf 12953559225) (lf 12953559225)) (node (lf 7315726437) (lf 1153030369411907652) (lf 7315726437) (lf 7315726437)) (lf 123156241842192))) (node (node (node (lf 9463472261) (lf 810743601377476654) (lf 9463472261) (lf 9463472261)) (node (lf 11068316684945203691532) (lf 8264961087021922041886) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 100344827939109294114947140) (lf 1153002877594271752) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 16443662515)) (node (node (lf 112710479093893) (lf 15033172003) (lf 112710479093893) (lf 112710479093893)) (node (lf 9002857884217955877012) (lf 7527136368864564609070) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 16443400341) (lf 127552879132686) (lf 16443400341) (lf 16443400341)) (lf 3211529)) (node (node (lf 47832447049751) (lf 1135019264605519888) (lf 47832447049751) (lf 47832447049751)) (node (lf 2056363) (lf 7896125303430559924288) (lf 2056363) (lf 2056363)) (node (lf 1843421) (lf 130855037943876) (lf 1843421) (lf 1843421)) (lf 3391821)) (node (node (lf 122606218043535) (lf 7526983236581629083676) (lf 122606218043535) (lf 122606218043535)) (node (lf 13758963909) (lf 1130533258238197772) (lf 13758963909) (lf 13758963909)) (node (lf 15369543845) (lf 8781713156148537688168) (lf 15369543845) (lf 15369543845)) (lf 900803493190197272))) (node (node (node (lf 4765048839) (lf 900819991971561526) (lf 4765048839) (lf 4765048839)) (node (lf 61026049777679) (lf 963857187447881758) (lf 61026049777679) (lf 61026049777679)) (node (lf 130305886822541) (lf 7305739390291907379208) (lf 130305886822541) (lf 130305886822541)) (lf 135805995245751)) (node (node (lf 96217938911367) (lf 900803493189845008) (lf 96217938911367) (lf 96217938911367)) (node (lf 135801968418967) (lf 11677859886) (lf 135801968418967) (lf 135801968418967)) (node (lf 135804116164807) (lf 1153052356020912142) (lf 135804116164807) (lf 135804116164807)) (lf 3522845)) (node (node (lf 118209782145159) (lf 6346391613663047041048) (lf 118209782145159) (lf 118209782145159)) (node (lf 12953559197) (lf 963880277192065096) (lf 12953559197) (lf 12953559197)) (node (lf 6375989279) (lf 17181573200) (lf 6375989279) (lf 6375989279)) (lf 3408225)) (node (node (lf 10773132750418740527108) (lf 7896017197248293535772) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1035937878814244998) (lf 16845946950) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 1908841) (lf 783715955829489692))) (node (node (node (lf 9740205143286557491204) (lf 13087801408) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 1581229) (lf 7527082324569524437036) (lf 1581229) (lf 1581229)) (node (lf 1712209) (lf 1153035862943596552) (lf 1712209) (lf 1712209)) (lf 1007723)) (node (node (lf 10134659219) (lf 10603446288) (lf 10134659219) (lf 10134659219)) (node (lf 3825639449) (lf 9298077846437966217268) (lf 3825639449) (lf 3825639449)) (node (lf 794697) (lf 17181098006) (lf 794697) (lf 794697)) (lf 3391789)) (node (node (lf 84122774184073) (lf 7379508360984463310872) (lf 84122774184073) (lf 84122774184073)) (node (lf 12953575599) (lf 123158993305676) (lf 12953575599) (lf 12953575599)) (node (lf 1892581) (lf 8781713118765142343716) (lf 1892581) (lf 1892581)) (lf 3539313)) (node (node (lf 100617059360903) (lf 1008892084881047580) (lf 100617059360903) (lf 100617059360903)) (node (lf 44535120437257) (lf 2097403) (lf 44535120437257) (lf 44535120437257)) (lf 68727060930637) (lf 89620667564060)))) (node (node (node (node (lf 1335443) (lf 13087522846) (lf 1335443) (lf 1335443)) (node (lf 90068884478223274941366282) (lf 94568603549726) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1044949476249731208) (lf 1044943975603830854) (lf 1044949476249731208) (lf 1044949476249731208)) (lf 131407344877742)) (node (node (lf 24740152582155) (lf 10939662414) (lf 24740152582155) (lf 24740152582155)) (node (lf 134702591025331) (lf 8265105209906579554348) (lf 134702591025331) (lf 134702591025331)) (node (lf 14027423944) (lf 7674674273965792755724) (lf 14027423944) (lf 14027423944)) (lf 141304157438144)) (node (node (lf 99516071190661) (lf 900825483422728208) (lf 99516071190661) (lf 99516071190661)) (node (lf 1564861) (lf 112162400469046) (lf 1564861) (lf 1564861)) (node (lf 2056403) (lf 108863999754296) (lf 2056403) (lf 2056403)) (lf 3440961)) (node (node (lf 103914386137229) (lf 10201186328) (lf 103914386137229) (lf 103914386137229)) (node (lf 565315) (lf 1130504670667014152) (lf 565315) (lf 565315)) (node (lf 7315693605) (lf 8707908145663846449220) (lf 7315693605) (lf 7315693605)) (lf 138546787147792))) (node (node (node (lf 13221601413) (lf 11678277678) (lf 13221601413) (lf 13221601413)) (node (lf 11068532865973856010252) (lf 8265006123018195828766) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 100344827939107644646129676) (lf 101164197019656) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 2007157)) (node (node (lf 918820095354028164) (lf 138546787516483) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 31339772698647) (lf 900815590502498350) (lf 31339772698647) (lf 31339772698647)) (node (lf 16443285653) (lf 135249460641806) (lf 16443285653) (lf 16443285653)) (lf 3375377)) (node (node (lf 87421443301511) (lf 14362001424) (lf 87421443301511) (lf 87421443301511)) (node (lf 4362575925) (lf 963875879145553984) (lf 4362575925) (lf 4362575925)) (node (lf 1810637) (lf 114362497499206) (lf 1810637) (lf 1810637)) (lf 3359055)) (node (node (lf 999903581552459918) (lf 86871887822876) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 13490495621) (lf 16845537300) (lf 13490495621) (lf 13490495621)) (node (lf 7986798663) (lf 9003083094431732973676) (lf 7986798663) (lf 7986798663)) (lf 89620398850072))) (node (node (node (lf 10134610055) (lf 900825489529700416) (lf 10134610055) (lf 10134610055)) (node (lf 11142328850567594819598) (lf 963857189192777758) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 8707854109071898132620) (lf 7674728314962298044424) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 135805928128694)) (node (node (lf 95668115988618) (lf 711654505045000208) (lf 95668115988618) (lf 95668115988618)) (node (lf 9076653869361651925142) (lf 7527091336166825705524) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 135804116066455) (lf 130851816718356) (lf 135804116066455) (lf 135804116066455)) (lf 3473695)) (node (node (lf 7896026202252887867526) (lf 86871619387416) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 16980091061) (lf 1008916275210747976) (lf 16980091061) (lf 16980091061)) (node (lf 1843297) (lf 135255500439656) (lf 1843297) (lf 1843297)) (lf 3539297)) (node (node (lf 12148121765) (lf 100066027552796) (lf 12148121765) (lf 12148121765)) (node (lf 44535120453701) (lf 15838961772) (lf 44535120453701) (lf 44535120453701)) (lf 15638257865) (lf 864776894858919964))) (node (node (node (lf 110511187370119) (lf 13422362691) (lf 110511187370119) (lf 110511187370119)) (node (lf 12282405043) (lf 98967589650476) (lf 12282405043) (lf 12282405043)) (node (lf 53331750412361) (lf 1153056753664835592) (lf 53331750412361) (lf 53331750412361)) (lf 2072701)) (node (node (lf 7748434236364146507923) (lf 94563234840592) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 101717107974297) (lf 98963563331636) (lf 101717107974297) (lf 101717107974297)) (node (lf 778333) (lf 107763145932836) (lf 778333) (lf 778333)) (lf 3359023)) (node (node (lf 84122707067016) (lf 7084369463003828371480) (lf 84122707067016) (lf 84122707067016)) (node (lf 12819226783) (lf 14362001486) (lf 12819226783) (lf 12819226783)) (node (lf 1876131) (lf 8707800052675719594040) (lf 1876131) (lf 1876131)) (lf 3375485)) (node (node (lf 1368201) (lf 8265105201110486532124) (lf 1368201) (lf 1368201)) (node (lf 7047094345) (lf 891802896575283236) (lf 7047094345) (lf 7047094345)) (lf 59930162339885) (lf 1134992876326379548))))) (node (node (node (node (node (lf 1138821) (lf 810737553727979550) (lf 1138821) (lf 1138821)) (node (lf 1908901) (lf 123155772080156) (lf 1908901) (lf 1908901)) (node (lf 128106595147973) (lf 1130512369261789222) (lf 128106595147973) (lf 128106595147973)) (lf 139104127590573)) (node (node (lf 900803497552822404) (lf 1008918477656555596) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 8929043885775664726162) (lf 8265006130714777223212) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 62127843434513) (lf 91268860657676) (lf 62127843434513) (lf 62127843434513)) (lf 141304224719085)) (node (node (lf 29139004465157) (lf 819750793317302288) (lf 29139004465157) (lf 29139004465157)) (node (lf 106115288703129) (lf 1008905280094470196) (lf 106115288703129) (lf 106115288703129)) (node (lf 104576584825608356753915930) (lf 130852890460196) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3375413)) (node (node (lf 237595) (lf 8265006119719660945432) (lf 237595) (lf 237595)) (node (lf 1441187619047702584) (lf 1008923971792142422) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1990891) (lf 8781713129760258621496) (lf 1990891) (lf 1990891)) (lf 3539325))) (node (node (node (lf 2483101701) (lf 918828892922937388) (lf 2483101701) (lf 2483101701)) (node (lf 15772016811) (lf 95668115193886) (lf 15772016811) (lf 15772016811)) (node (lf 15772246155) (lf 140753058881640) (lf 15772246155) (lf 15772246155)) (lf 62129856946257)) (node (node (lf 42334217707533) (lf 639043) (lf 42334217707533) (lf 42334217707533)) (node (lf 134702591025301) (lf 11543642156) (lf 134702591025301) (lf 134702591025301)) (node (lf 1990867) (lf 9076870017950147264524) (lf 1990867) (lf 1990867)) (lf 3350935)) (node (node (lf 12147990677) (lf 1135012667535654928) (lf 12147990677) (lf 12147990677)) (node (lf 1564851) (lf 9298167919530025418806) (lf 1564851) (lf 1564851)) (node (lf 1810525) (lf 134152767569976) (lf 1810525) (lf 1810525)) (lf 3178821)) (node (node (lf 8117414155484147122316) (lf 9298167903037351002136) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1630403) (lf 1130531058946473992) (lf 1630403) (lf 1630403)) (node (lf 16443580645) (lf 8707908146763358076998) (lf 16443580645) (lf 16443580645)) (lf 734172511369134104))) (node (node (node (lf 1006706695) (lf 918833290969448500) (lf 1006706695) (lf 1006706695)) (node (lf 12684992653) (lf 900806794409476126) (lf 12684992653) (lf 12684992653)) (node (lf 130305886871749) (lf 129751499767816) (lf 130305886871749) (lf 130305886871749)) (lf 16980549861)) (node (node (lf 17043571204103) (lf 16912449603) (lf 17043571204103) (lf 17043571204103)) (node (lf 93696104730989123407855638) (lf 963865983540903982) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1098999269451923604) (lf 8560181040999756775438) (lf 1098999269451923604) (lf 1098999269451923604)) (lf 3277077)) (node (node (lf 118209782161559) (lf 917520) (lf 118209782161559) (lf 118209782161559)) (node (lf 4094074909) (lf 117660629778496) (lf 4094074909) (lf 4094074909)) (node (lf 16980353181) (lf 135253218738246) (lf 16980353181) (lf 16980353181)) (lf 3359067)) (node (node (lf 417827) (lf 7084333436405832597532) (lf 417827) (lf 417827)) (node (lf 47834058006599) (lf 11141341222) (lf 47834058006599) (lf 47834058006599)) (lf 15638257863) (lf 1134996726496591896))) (node (node (node (lf 7305658333200028598407) (lf 963875879145463872) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 12819226767) (lf 10604118046) (lf 12819226767) (lf 12819226767)) (node (lf 61028331806735) (lf 7674737322161552801800) (lf 61028331806735) (lf 61028331806735)) (lf 7986815033)) (node (node (lf 44531361898505) (lf 10469212176) (lf 44531361898505) (lf 44531361898505)) (node (lf 31339772813337) (lf 900818886755680308) (lf 31339772813337) (lf 31339772813337)) (node (lf 1108007568553853078) (lf 91269531746326) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 3309861)) (node (node (lf 1677910037) (lf 94568200896536) (lf 1677910037) (lf 1677910037)) (node (lf 4362592311) (lf 1135019264605536332) (lf 4362592311) (lf 4362592311)) (node (lf 123709958095056) (lf 17181802604) (lf 123709958095056) (lf 123709958095056)) (lf 3342697)) (node (node (lf 30239724199943) (lf 109961632350236) (lf 30239724199943) (lf 30239724199943)) (node (lf 57729796874311) (lf 16846323828) (lf 57729796874311) (lf 57729796874311)) (lf 15906726059) (lf 89620667285532)))) (node (node (node (node (lf 1138823) (lf 918841536971112478) (lf 1138823) (lf 1138823)) (node (lf 1908873) (lf 7379472335485979164702) (lf 1908873) (lf 1908873)) (node (lf 128107132035269) (lf 1130534360702631992) (lf 128107132035269) (lf 128107132035269)) (lf 1067481769849749676)) (node (node (lf 13624254603) (lf 1135019264605519939) (lf 13624254603) (lf 13624254603)) (node (lf 64325255864357) (lf 7896125292435443646508) (lf 64325255864357) (lf 64325255864357)) (node (lf 53331750395921) (lf 114358605185036) (lf 53331750395921) (lf 53331750395921)) (lf 9335178535360133824700)) (node (node (lf 10268876947) (lf 11677319184) (lf 10268876947) (lf 10268876947)) (node (lf 516157) (lf 138550545711156) (lf 516157) (lf 516157)) (node (lf 2056413) (lf 108862791794726) (lf 2056413) (lf 2056413)) (lf 3408183)) (node (node (lf 1269907) (lf 7896125281440327368728) (lf 1269907) (lf 1269907)) (node (lf 12953575609) (lf 1135030259722092640) (lf 12953575609) (lf 12953575609)) (node (lf 1990819) (lf 8560181070686570725444) (lf 1990819) (lf 1990819)) (lf 5235040272))) (node (node (node (lf 4630618117) (lf 1135001675037114412) (lf 4630618117) (lf 4630618117)) (node (lf 59926403964965) (lf 810734801861902366) (lf 59926403964965) (lf 59926403964965)) (node (lf 44535388872717) (lf 1130538762775740532) (lf 44535388872717) (lf 44535388872717)) (lf 1657386792662138960)) (node (node (lf 95118293049483) (lf 14362632278) (lf 95118293049483) (lf 95118293049483)) (node (lf 9002857885867424759972) (lf 8264961095818015064110) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 16309182611) (lf 101164599672846) (lf 16309182611) (lf 16309182611)) (lf 3547567)) (node (node (lf 30238650343447) (lf 13422362640) (lf 30238650343447) (lf 30238650343447)) (node (lf 1466523) (lf 8265042170506912530496) (lf 1466523) (lf 1466523)) (node (lf 8389369933) (lf 114362363281476) (lf 8389369933) (lf 8389369933)) (lf 3162439)) (node (node (lf 10551960982613777399830) (lf 138548666662936) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 97926681079912863791333380) (lf 698136016963354636) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15906676933) (lf 9076843033735778336848) (lf 15906676933) (lf 15906676933)) (lf 810737553325326360))) (node (node (node (lf 1543626759) (lf 1135006073083625524) (lf 1543626759) (lf 1543626759)) (node (lf 8707709974640019669132) (lf 918821192918990878) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 130306155323533) (lf 17180983304) (lf 130306155323533) (lf 130306155323533)) (lf 1135041812513980596)) (node (node (lf 43432789794827) (lf 774702701744422928) (lf 43432789794827) (lf 43432789794827)) (node (lf 135802505339063) (lf 963865985285799982) (lf 135802505339063) (lf 135802505339063)) (node (lf 7986667591) (lf 8781587005880947834894) (lf 7986667591) (lf 7986667591)) (lf 3440925)) (node (node (lf 100615985488007) (lf 702645109988229144) (lf 100615985488007) (lf 100615985488007)) (node (lf 8389107741) (lf 12885819456) (lf 8389107741) (lf 8389107741)) (node (lf 6510338079) (lf 130855843250256) (lf 6510338079) (lf 6510338079)) (lf 3539291)) (node (node (lf 1466531) (lf 95667980976156) (lf 1466531) (lf 1466531)) (node (lf 118210990497927) (lf 13154607172) (lf 118210990497927) (lf 118210990497927)) (lf 16577781927) (lf 13087473688))) (node (node (node (lf 9739988966106397196292) (lf 1135012670153392192) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1433773) (lf 783720900679024684) (lf 1433773) (lf 1433773)) (node (lf 100948774286038799349235726) (lf 8560226073697495678984) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 860217)) (node (node (lf 1225023080250851336) (lf 86866653331472) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 3825655833) (lf 7896125296833490157620) (lf 3825655833) (lf 3825655833)) (node (lf 712777) (lf 127553416003606) (lf 712777) (lf 712777)) (lf 3309863)) (node (node (lf 3825410069) (lf 95667712540696) (lf 3825410069) (lf 3825410069)) (node (lf 4228309023) (lf 117661435084876) (lf 4228309023) (lf 4228309023)) (node (lf 140752589652176) (lf 135256305746036) (lf 140752589652176) (lf 140752589652176)) (lf 3408241)) (node (node (lf 10847144907794593103878) (lf 9298077833243826683932) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 57729259986953) (lf 16846340214) (lf 57729259986953) (lf 57729259986953)) (lf 1941613) (lf 963856087936163868)))) (node (node (node (node (lf 1204363) (lf 107212987826206) (lf 1204363) (lf 1204363)) (node (lf 3020251147) (lf 8264916051025648255006) (lf 3020251147) (lf 3020251147)) (node (lf 936859236700815496) (lf 1130512371275055172) (lf 936859236700815496) (lf 936859236700815496)) (lf 62129856700463)) (node (node (lf 7453250302387237781643) (lf 117658683621454) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 93091568025198314593337380) (lf 94565516820524) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 62127843385361) (lf 134149814779916) (lf 62127843385361) (lf 62127843385361)) (lf 141304157438144)) (node (node (lf 86321931657349) (lf 1008905279020367888) (lf 86321931657349) (lf 86321931657349)) (node (lf 1007679) (lf 7896107283534492270646) (lf 1007679) (lf 1007679)) (node (lf 2056415) (lf 134151559610406) (lf 2056415) (lf 2056415)) (lf 3350935)) (node (node (lf 10478164980977407000588) (lf 963853888912998424) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 17248559293) (lf 10402988040) (lf 17248559293) (lf 17248559293)) (node (lf 7047258181) (lf 8560226106682844512324) (lf 7047258181) (lf 7047258181)) (lf 123158389325840))) (node (node (node (lf 10000343173) (lf 819750800632234030) (lf 10000343173) (lf 10000343173)) (node (lf 11068532865973856059428) (lf 100066161770526) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 100344237589254090412032012) (lf 82472499068936) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 16577880243)) (node (node (lf 112711552835717) (lf 15033720928) (lf 112711552835717) (lf 112711552835717)) (node (lf 9002857885867424645268) (lf 7896071250339426730030) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 16443482309) (lf 129751902421006) (lf 16443482309) (lf 16443482309)) (lf 3293449)) (node (node (lf 87421443301523) (lf 13690830864) (lf 87421443301523) (lf 87421443301523)) (node (lf 2056347) (lf 8265060184905422045248) (lf 2056347) (lf 2056347)) (node (lf 15101305037) (lf 134153572876356) (lf 15101305037) (lf 15101305037)) (lf 3457357)) (node (node (lf 855771350710796430) (lf 711654508266242076) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 125907840344261) (lf 10403037198) (lf 125907840344261) (lf 125907840344261)) (node (lf 7449944167) (lf 9076897090125446414440) (lf 7449944167) (lf 7449944167)) (lf 918823944382414872))) (node (node (node (lf 9597689991) (lf 100066497511478) (lf 9597689991) (lf 9597689991)) (node (lf 11142112669538808283150) (lf 1008893184392675358) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 8707854109071898132676) (lf 7674674271766769500168) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 135805189939383)) (node (node (lf 783713206178758790) (lf 83568118398992) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 135801968320663) (lf 138550143057966) (lf 135801968320663) (lf 135801968320663)) (node (lf 118211661586583) (lf 82473304375316) (lf 118211661586583) (lf 118211661586583)) (lf 3359007)) (node (node (lf 6715326495144419672198) (lf 711652309242986520) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 16980123837) (lf 109958679609416) (lf 16980123837) (lf 16980123837)) (node (lf 15101321431) (lf 129757942218856) (lf 15101321431) (lf 15101321431)) (lf 3473761)) (node (node (lf 10773348923200854310916) (lf 9297969746852769595420) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 8486466154191170060422) (lf 13959913552) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 7584161895) (lf 810737553593761820))) (node (node (node (lf 9740205143287027277830) (lf 109956397858883) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 12886327468) (lf 810742496161595436) (lf 12886327468) (lf 12886327468)) (node (lf 53331750412365) (lf 8707908112678497615880) (lf 53331750412365) (lf 53331750412365)) (lf 2072827)) (node (node (lf 12013707411) (lf 783720896249823248) (lf 12013707411) (lf 12013707411)) (node (lf 4362543129) (lf 112162266251316) (lf 4362543129) (lf 4362543129)) (node (lf 6510157849) (lf 1153030366324899862) (lf 6510157849) (lf 6510157849)) (lf 3457325)) (node (node (lf 101715094462613) (lf 810731501045317656) (lf 101715094462613) (lf 101715094462613)) (node (lf 12953575583) (lf 13691125836) (lf 12953575583) (lf 12953575583)) (node (lf 1925349) (lf 7674728331454972461094) (lf 1925349) (lf 1925349)) (lf 3449251)) (node (node (lf 8486322024707295297670) (lf 85769423798300) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 7047028805) (lf 1130494776941264932) (lf 7047028805) (lf 7047028805)) (lf 68727060930605) (lf 85769423708188)))) (node (node (node (node (lf 1597587) (lf 783720896249823267) (lf 1597587) (lf 1597587)) (node (lf 11745468587) (lf 7379481342685233922078) (lf 11745468587) (lf 11745468587)) (node (lf 1663051) (lf 1130531063107223622) (lf 1663051) (lf 1663051)) (lf 131407344877742)) (node (node (lf 15944059559941) (lf 7516831811) (lf 15944059559941) (lf 15944059559941)) (node (lf 134702322573461) (lf 117659287601196) (lf 134702322573461) (lf 134702322573461)) (node (lf 15034097868) (lf 8707691942095406694412) (lf 15034097868) (lf 15034097868)) (lf 3162371)) (node (node (lf 10268876933) (lf 918839882200645648) (lf 10268876933) (lf 10268876933)) (node (lf 1548467) (lf 1008906378532208694) (lf 1548467) (lf 1548467)) (node (lf 1728667) (lf 114361557975096) (lf 1728667) (lf 1728667)) (lf 3473729)) (node (node (lf 846763051944411276) (lf 963853890657894424) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 581699) (lf 1130511267736879112) (lf 581699) (lf 581699)) (node (lf 7852564549) (lf 1153049061109858372) (lf 7852564549) (lf 7852564549)) (lf 286736))) (node (node (node (lf 11074183301) (lf 11677491246) (lf 11074183301) (lf 11074183301)) (node (lf 11611234469) (lf 9298023791147809767454) (lf 11611234469) (lf 11611234469)) (node (lf 100344827939109294114897932) (lf 107761266884616) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 8389566579)) (node (node (lf 918828891447050372) (lf 1335408) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 65424767508519) (lf 109962840309806) (lf 65424767508519) (lf 65424767508519)) (node (lf 134155184259268) (lf 17181032462) (lf 134155184259268) (lf 134155184259268)) (lf 3408145)) (node (node (lf 100615985504407) (lf 123152819290128) (lf 100615985504407) (lf 100615985504407)) (node (lf 4362575917) (lf 1008911876090347584) (lf 4362575917) (lf 4362575917)) (node (lf 2072797) (lf 127556637229126) (lf 2072797) (lf 2072797)) (lf 3408207)) (node (node (lf 8191210140077751713934) (lf 6420241642551826022428) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 15369609413) (lf 10403102742) (lf 15369609413) (lf 15369609413)) (node (lf 7986798631) (lf 1153056760912593012) (lf 7986798631) (lf 7986798631)) (lf 107212584894488))) (node (node (node (lf 11208351879) (lf 918839888039215168) (lf 11208351879) (lf 11208351879)) (node (lf 11745452175) (lf 117658348077086) (lf 11745452175) (lf 11745452175)) (node (lf 8707854107422429315212) (lf 8560172030501967134728) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 135805122822326)) (node (node (lf 95668115988614) (lf 783712100156669968) (lf 95668115988614) (lf 95668115988614)) (node (lf 9076626847213796245654) (lf 100067638165556) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1108007568553951430) (lf 134150351650836) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 3490079)) (node (node (lf 7896026205551489900678) (lf 6420241640352802766872) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 12684992669) (lf 123158724870216) (lf 12684992669) (lf 12684992669)) (node (lf 1585320401457348688) (lf 17181769832) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3162467)) (node (node (lf 11611185285) (lf 864776895597117468) (lf 11611185285) (lf 11611185285)) (node (lf 4899528773) (lf 16846258284) (lf 4899528773) (lf 4899528773)) (lf 15638241481) (lf 900827138327379996))) (node (node (node (lf 13490004103) (lf 13423370312) (lf 13490004103) (lf 13490004103)) (node (lf 12148170899) (lf 8264961094718503436332) (lf 12148170899) (lf 12148170899)) (node (lf 62127843434569) (lf 78074720927756) (lf 62127843434569) (lf 62127843434569)) (lf 14020088513050675347516)) (node (node (lf 1220629) (lf 1008900880973791248) (lf 1220629) (lf 1220629)) (node (lf 12953526455) (lf 1135006070466002996) (lf 12953526455) (lf 12953526455)) (node (lf 761931) (lf 108862657576996) (lf 761931) (lf 761931)) (lf 3408175)) (node (node (lf 101165338640532) (lf 8264961083723387158552) (lf 101165338640532) (lf 101165338640532)) (node (lf 864796144030826654) (lf 15033172046) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1925351) (lf 9076734934150581715000) (lf 1925351) (lf 1925351)) (lf 3391869)) (node (node (lf 1908903) (lf 963856089681149980) (lf 1908903) (lf 1908903)) (node (lf 5436416009) (lf 1130512369127571492) (lf 5436416009) (lf 5436416009)) (lf 68726792233005) (lf 10940022812))))))
set_option maxRecDepth 524288 in
private def p24332 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x351c33381fb1a3907de0ff8d3f039607ec0fb8d1d05ae199c6a34bbf8b32075a06fc0490096011c02283a71a222efc6548ce704c6174406f83d91c7e156c1bd81ba9a2303a40258d131a2207fc0fd8d4b0cde347a689c04b008e011468981fb1ce639c40ff8e75196939ce0fd82631ce639d63378cae9ce7098c0ff8cb49ce338fc2e883a701be054c1ec44b7896212dc2924e6f850a0ce2736c53d08b936be13e82da9aff0d0c1c44d7b9b5e35ec3328d7e9b5f19bc3348dae9a2701147318d13074e39bc1ec85cd1cd939be0228e631a261374736c6651a3139ae2028e5680870e940e48043004139a625285249ccf101c73045b58b6a010c1e1472b8ea21caa732c77b0dc9398e2058e618b8e395a374c0f706711a9e35386e8812f064404b4e5f812603621e9c3a707a5395e1d383d49c9f0e9c72b46af8dc2157c357875c8daf393c36b4e5d88de396e35586dc9cb3178c30d4e578ba20f5272ac0fb02ad394e07a81569bb714ec6ed4e5186be068a39ec54d0a5a11bc2af873d1c9f1e243a94e4d824a044c0104e4b821e047c0104e498b0e193a0d1c5410345391e29e84c09c8b0e9c1ec4e439c6e157a720c3a70ba20f62719c18b1c6538fe0e585d103ed38f625284c69bbb062c6ee476b8f121cf2363c76b0d8d38ee33b868c9c731dec39447418d9a1d52355c6ab0e811bd63c086f49c6f37a43aa45a583161692719c5451bbb0d540d24a438e561d4437346fd8a8a3772311c70b0eee1b3a2d2c5471c650ca60c6819101b103e624d85610a6e11d419480f916c22afc5ac86171c6e1a5413b8abf16620da433b892f16b2185c2d2862106c237744f3834119722f84311838903761bf402e80db01220ce416a8a429c6f24bc2d2869116c61aa471ac275151538ce1b181a49c6319041a486809c5717142f04e178aea196a6f0c12707193486335866d1a412d5e5ab8d210cd235725abc66f0cca34a2575cd270cde356a56dc5810b0e186a523c5750aee186a514c6d30f0925d62e4865a81f309cc07c47718d561dc2350c34b1c2d0c8e6f481bd868e38aa07cc6950652126c2b0853706462cc407c818b13cd03e633b84751c3e279c6ee8363034a0e34350859b01321114058852501f2008449781bd018a017402b80ed0d821aac38f838b05c60bdc0c1898a837b06f45ac85a51516378452546eb865a09b2350c0b50349166e0e681cf06710c8e24d8b310a6e158424d83290d2a11d4191859b08ea09bc5458b59125e028c2d280ed0d821aac38f864b07160bcc57545a5818a032c6f98a4a8b370944717892f15160d0433b842b0146325c226844f1a6e1a3c6b1859b06ba16946ad820d1a4e0bb4179897515b6381c51445a5873a19bc69381fb0416345c62581c30b72012c01481ef075e1bac3bc8726864719ac31e867706462f64336838b1a421c7c0fd820b04061aac6898c451a061b043b885a10b4a06f465a86a10c6218bc2f786150d1e0c8413646a1925a2d5c0658a468b4b009c02581c304a203141358d590b7607bc37586a10d661b8c03981d7014603b2191c63d0cee07fc10686611c6617142f085770af2169430d868f063e0c841918e3104d938ce3368d289c63196432d82d902a6055426c80d9084a1492717c67706c218243474e0b8ce2382a716c05d01b138ae33885330c821a02707c3671c1d38a635586c101d9389e38d86cd8f021b32712c6b107091b0e39080ed0d5b1ab43614e2381aa06f2710c71b0e131e043844e1f87520eac2924deb9bd618c270ec0ff0c7a130a70dc34306d617dc3b64de1867e378270cc5f70475385e29985f70d05385613e877e945328a45738e13819637862aa8de68eff087c1ac83388edf061c29981988edb19c41798641070a19fc358cde90e351aa6338834d0bee18b43b6876f0d621aa439e877f0d0613f46f0497585ee0bcc4ba4e1186b604641c64e0f84f60b1a706c3030305382e29986809c1304840c24e07831a04fc0dd4e058b4e178237ec369019a1c6438f86b10d561bf438686c10ee2097412d80ef01da371c3168319042a012c01185950bae19940e18beb197a19bc06e8d290376080c0968d0b058e075c0f88dfb8dc637e63bc86ea8653126c23a8329125d287e0688e0686530ca418e8e050702287c1bd837d0d2a2d84521c62116b20e0455f8b19019a185c176838b1a4a09dc38f82030c121aac12786c1013203b250fc53714962d6406585551bce0cfc1a08dfa8c4703743108a1f16b2032c6fc8cb88c4318842bf8622943f287c52180cd1c0f185c65c4e0587262cc2701ccb901bb037400780de8e471abc39147058d5e1c123afc6a10ebe15ca700c37d04ed37fe181807b1bfb050c0c147018ee61c026fdc9e71bba2a2a6fcc617157d37de3c486fc9beb03d40104df3831a06f26f8c4a5098537be0f082109bdb18b43418deb8ede37a63c0877e9bcf06241b583890362379638c8de38f121b5a36fc75b0dbd378627f84729bbf0c5411d4ddd831602e46edc35f034937661b48dd78682061c1c480a30e42066c369c6ad0da537560c380a30336374e07686cd0f021afa6e8c4831b9f15342af41a38316046c0d1438d8316068a1c5c38d061e0e2a6e6c1870a5a0d040cc4dcb8312153c1b581ae9b9302140c24dc78c2e18ba6e2c42308ad370e1758367071537062f683330a49) (q (ReplayFast.packedGroup 6 0x68270cc4c10a361162707c5590371375602d83d29b83109404b4bfd97fa2ffc2924d218e320e1a681ce39076132a66f181ae88a7114c7704bbf8b5e0f0a575c66f1a051b1e1bd85d18ab237ca001c6c700050f5e2e883d68d6f064435b42d78b9e0b5a3c4c04b1db51e061a58dd4805f0e74017477989f63bb23bbc34d1d8d1dce33d8dc08ec30d3470c475b9a422baa3acc3a51e151d4607b8eb0838307045df474f8ce232a23a6c6771ce51d2e23b8e3e8333061c0cc41ab831206aa0d8c18903611a16338868483ab07040ea41d9838207620cdc187033506560c38194832f061c0cb43b3873a0eca0f5c2e51c1d06ce0c481b2835f06240d741ad831206b20e1c1c303d50f2e1cf83ca83df070c0f741ed838607b23a4c37d1c451a8633886a08e4b19c471846818ce21a02341c6710d051b8639286e08dab1c9436a46c58e4a1b12378c75b0de11d0e3ad87588e731d6c3a147178eb61ce235cc7170d711a963a886a48e6f1dcc39b46c18ee61b02385c7770e151a8e3c086a286371e0418d47358f021cd238ac7890e291c363c4870c8d3f1de434f45738ec215ca283c74f0a0d1d1e3a585068e2b1d1c28346f18e9a141a351c7490a0d0c6e38a831a843b1bc410e40038d46000a34fc69f00051a9635280029e1f161c3064f0d8b82015423283c88e63062c3984ee180aa3b8276cc3a71db1075e2ce81d69d2b015474a40c3831a030a131c3a904c5199e33b86669a2315546884ddb8316376a07ec18f01f918ee33c863a845707341154429875210a20cfc18b033d06860c581a0834f062c0d341e5839207922f6c67b0bd91a2e33b868a87af0e9c1eb4287839e0a1a0dcc18d037106fe0c681be836f06340db468f8cee1a3a705c34f1c150f0e1d283c29de317347784243839a090a2dac3a50b6938be2a18e2e9e1711341e14f09894a137a783c13700413c1602d8e449e0704ac00b80ba9c2b0de470a43af884a1172017c02f014e0eba745ce8b0bb5167e2cf85da9d83389c1c14e4180ca390225cc4b91d813c060e1825503dd0ec61ce83b083e3070c0f842438bce090a77fc2d10cb93bf6012816d00e93bee04785249df3173c32c4ef78bca149277ac6870c151d9e35c87670bb53bce394807489ab136c26a4ef1874e018c26e83d69ddf14f426143d5874e016c1ea40e1802e0382389c7890e260c6a743c5c71d0d1326319865a898b131428584c880f3015403c4eed8b8201541cf82ef09e63b8422983ca8e6315040d042a18a36145426f429b85420a6c19c40798b7a114c03c424d849a183203cc1c300f11bbe12880da88a71bbc398444988a611242924e878b523bb226ac4d50a491da674387688487097c121809104553a6634386948b7f070c02580798b7e3a6203bc5e30c1d000603b800100f13bb620385e09dd70e7401483b09dd3170c30f4ee78d9a1b623bdc22706711ca63bd87289dcb00a42734ee38c661962770c1c30b8207c22dec39f0b7a133c1e54241848e090419c46ef8ea21bba76fc24b08aa02fa2cfce7f0ec5139e1ce859f07611396272851309cd393e0328e4e9d3b129427146b78076005c0468e9d06710b863a886b685bf0b7c19382e09ceb070473a4edd801200140ab4edb838607bc747807487a30e9c1e84ed980c20f5215bc1e102520ace15b831f05653b5e29a8ed58aae159a769c1410ab6138a768c11b0a82130a767c49b0c252b8e20785a90bc129ce7668ae3069a29ca766c343067a0cfc53d415f82e205b466d415b82be00440ad4ecb81ea04aa309c5350acd184630985770c213b2624d853708c13b1e338852f014e32a42ff823b0f061bde3b986f69d8b1a542b646fb8e4a1bea761c21504b53b0625985248d53121c3544ebf811602ea75ec6330c9d3aee31985b10c9d0b3e29c869485970b3c16583389d730de416c4eb78b1e008275ac0f502b13ace24380cd0c2e333a5b2c487093212445b247678e2e1d9a758c29f0255075e0e0802d0466075a757c12705613ab604580da9d57022c06b4ea7811602fa32fc6770d2d197632e85810cbd15be0898ea68adb15bc284856c8e231ddc3884ea98ca62602257c4af0a82044c2614ea78a820e3216bc65b0cb20b5c27041a583160692752c5590acd3a8e04580bc9d4306440c580bc9d3f022c06c4e9d853604aa74dc1cd04420082744c04d1d113a6615f81f09d2f004c2c84e958b820f261cf83c89b1719ac3378d8a8b97172c30d4e93873e01541e54e9184fa0ce2747cdf90d653a3603986e58dca1dee3bd86b49d1737e43b14e89873e0f24039872f8e5e3a1e3bc86b29d0b004400b80d89bdb19c46f641db8382290c0ed4e8386d20e12740c39d075d39fe3bc872e9cfb07040eb467f8ce219fa73dc059010d39e633883490cfd39de5f5866517b139d6146859900620762739c64b0d1539c60dd837d0c4138fe2108529086d030e0a0855b037d030606080070185381e1bd8e069aff14f41da84589a2706241b7812f035d34460c4837101a206c2687c3691afd339e32386430b2132a61a685ff0d051a362af8389087f1d643ad8720837706340dd4439887213fc21f46678a861a321ecc6770d161a3431985ad0b21098e2f4842883ef023c22280be81bf018c1d384dd0b9a0f62024c04900960134023804501be32c46758d0f04c607fc69f81f70b9e) (ReplayFast.packedGroup 6 0x41162528fc09fc311dc7f04ff18aa63fc27bcc3611ef13d8e1a38f629eef0d647bb44618806118278ec0331e393b7e01e8ede843b071410e502986963fba79cc34f20513ca60198f2880ab015479c4ee587f23b9275ac0591d6937862a08de09cf30ddc2e8476d86861db2712ce251cf1362e3328d8a8e9306343a44fc786aa068a07bc29f01ed3e961ab8fa487af151c7e3406580ca0f5a821c3771fa94106294848d0abd3fbe2988feea07f15642b4503d8a620e1c7138feea0770e340d2808b1c9940e609281a69ee30d3c29986cd1bd206647b88e0aa06f0d74090864b056140d60f98eb8a0670cfc1c144518a621142818c2f7071540be0d8872f01dd02261ad81a2800702240158002a05b154c09881aea05704fc1bd82d8a05314cc0cd50278a8a0692812c6090ccd1146052819a888f111c22885249a0701d468186b481ef03dc4cc4f1580963c52811ce391e2d40865d880e3176d0f2602a83c8a03f080c158501d876a1072745ce8b03dd406e5e783df17a539f62d180331cf93a5e03083289d03005474b4e7d9d02290c73e4ffb881e3fea744c4651d11390e7218682a0330e6434a50178d361a2a80ac64b05693bf63948efca02723e40548914a02337ec73e500f807a1134750500d807602ea805c03501793a367468e7ca01309ac06e50078a46062c2888191018202ec01e84568b2b16542ed500580ae0ca2801c533069e1a0a7fccde5070d008e200859900453e2637b871e821314cc7c44003800604221e5c16909a20f2a60ccc1907ee3fe260ccc1507d630627fcc3df18393ba62d7803908223fe25d7c0a501962eba2f1c5e31dd140060c78191074a00e40104e598b863962724ce490c1916ce01f85b29ffb16bc7fe45c98b9239627ffc0411d953ff622580769ff716bc7fc4eb7831e06442c68eb69ff3112c1e14ff7809a3fd60b880748003075c37382e100013fce1b583869fe304c40d6474d8a7e0d743a64fef8152066a7f6c4770a5202a40cd8f511fc11c762d785ad097d1c46388871c8bd319ec2f485249fd71504049808b0a4a0c940d24fe98a5a3d8a7f3c5a500763eea7f2c14b02a200827f1c4a5098116ce15585b29fc314a47cb46498c8a19242c84fdf86f6156c0a981ba9fbb152c5a34fdb8a5a3f2a7ecc37b027e06da7ebc55b028206e27eac55b028206ea7e9c37b029e06da7e8c4850a9a3f3e2968fcb1f9b1d042af423d8a3614542714239847a0c4411c4fcb8696028c0cd4fc98a9e29027e3c3630d153e6e2a38f9a9f77151c7dd4fc5867e3e722d9c5b303c93ef62a38fbc9f87046c398419f86b6067a7e0c11b09813efe29d8e109f7b04647ddc36307193ee61b185a5089e199a7dbc1fb04d93e9629c8fa49f6b14ac3924fb3842a1dda7d8c48312553ebe1ab86911e793eb61ab8e3a9f570d44183839a9f5308542fc80a904753e9e10a80d104b5067e08c819e9ea7096c7a984729ee303fc7b84fa58d2238ea7d1c52f0d051c0e12d86df8dbe1c0a7d0c5351eb10c6618c82969f3f37dc12d4f9d842a08ea7cdc3631c751d3e297874e9f330d8c0d14f938dea1c247c94f97884210ea7cac5570ad53e4e11d8319053107d60fa8eb88ae71a942b94f9183ba0ab27c7c51508b93e3671286809f1717d47c4c3851f0f1ac43414f8589863e0e28d845c9f031c5c21a4f7f86de154c09a865303660b1c36dc7110db53df62d883c29ef712a407e4f798b4a151c1258e3a9eef07741574f758ee218ba7b9c4a509c13dc631e82b09edf10842394f6d82420ac27b5c49d0ad93da60318e529ecf15647034f658b9a0f427b1c10503313d8625284be9ebf140c21d4f5d8a7639ca7adc513097d3d662ab85689eaf3d4421b4f558a6a15a27a9c7050e893d4639b86d09e9f17341ea47178e2e1e127a6c4290a493d2e3c1873708753d2626184bf1e8f01045df4f458d5611ba7a1c53b1bb93d0629d81a49e7f018c1e94f3d86e60c041cd472f8d821b721e5c04b07da170403a872f07953ad60ba8eb49e77235c46880d1119937d602e8df49e7317040f74f3781ee0a1a070c05d01c2058279ac599004e1ad43598e651bf207040ec8f15068a0854779400180ea01240004ef38b72012c78a81f104f60db418d86ff8dfe096a273c02902e23bcc2734f338e261bcc11d43b1804a0fe41d84f318dca076278bc5a31e2d3cbe2ad8df2933318d41434767933211dc4d24263811e098a314c71b070d16de01480748047008c2db80e90c521d9c03943c98b6e18a423183c88eb316a4207803d0eb13cb621d87370e8d167e2d4859e9ccf01947334f27851e3c9a795c0631cc13ca62d18e809e4b171c7924f278b42076216ec27d05b93c962058ed88b3f101c1e140ab8d3e1aec05543c98b3e0f2215ec05701161bba029c053057a07c2791c50909c53c860908df09e3f144c2b346a78e5a1a9c0ec4f1d8b4639f452183b09e3704641ad854507193c6613580da9e2f00cc1d84f158b7207ba387c6b50d6639946fc81d91cfa07bc0f88345051608541b6831b0e1e0b1a230c04b1df9116e22d850d08c11bbe2e080551bf21bbc0f745e78bce0232789c27d0559089e11385909e2315fc305408d811a08aa785c4f909d6267a776c7150d953b6e29a84c09d8f045407e4eb18b520f0a739c355071938fe1bb81b69c6317147714e238a8a))) (q (q (ReplayFast.packedGroup 6 0x143c26047c385ee1f0a88cc0cd01d9445e1538fba9323264413a91158d361d32849d0930da1444e34d8e3aa22314fc347510f8d360f5a886c5470b4a092c34741f582322d320a1c14303e9442e2c185890c3544261bb839aa20f40845cb5105869e11424c8c99104ea2d32881c0cd167d1dbe1a7876ea203346c15f8d2aa1ff09f416c50c3869e14cc8614aaf81322aba87ec167186943d63c38684a13f06ec02e8df2a0a700d404350498b8a196a5aec5d90c5d2d4e30b8b7e965f1a4c1cd4aaf8da63ce24d2c06d165d1dd602c815c8d8b03bc31786c50ee926461c08b9304de41241ac81dd132209f417d81270559264608c834320922abc4c889a507121c6c6f48fa3213d2646557834307061c6c6f4811905120a8c82490f5041626445a9869d189d2d4e0368b5d1f4615048298b52a1eb046487a49918686264487dc54520a543e609681baa0df150483744318a5e10c434150ed81fe43b27c2c53d1f0943de879815ca09309bc82450f592fe1a7469550f384fe03d415650498d3a046414490490416313c851c9a9054601b45af50498d3a0d64695897f214609f41b490491a1e0e241a08a04a0931c6c8248b92a1e30d0c340465f8cbe2fd2877c719071543b604c8194a1733b040ca49db93b60d0485c50eb82420aca874c329176d43762f7823aa06f121c81b4b6b89222daa53fc38b07120bb419f8a7ea06f41d47e2c0cb1c513e267c48fc48583378c06482c10a0a06c208cc11921ba09f417e90368ccf08ec2f785f90cce2dd2873c34106d2439685884509dcf3b9c22850dd86124372871ce1f07b1437686e90e18d3634aa86fc1e1055943761768b28a1b73b0422850738c9641ca86cc0a51ba5435e24380eca1ab032c63f50c98c9638ba838c677172540de81b8b92a00f04741564a618682114208cc3090231285e5fa859a823319f414482a30232128478d8b910d3241c24fec36b20e90466803827d219204641a181f3206a40ac0968147142e0dac1c487190e36378c36681af0aa627f250bca61142d417e82f8b9094c3298482789b8a1a7125c2fb90d18bb218c2867c50b0a36117a803d0c906862ca480383672161433611a8a9d83a20aca4feca9d13f9432e0e79096a19309bc08c50c38d0628a479c4f8f8a123e3a08cc27706b20d0c5698b911a1e1c6c6f48fa316ea430c08c9090a1872b4c687871b1bd21b341ac8343140e14cc7b88f390d060cb404c85ef2185431e33d822306710b060c48de31bee0b043895007954a41445034f07a00e03ba09ec13d1e0d424605c9090a18b26e406489ca82f703fc034817aa187077412750ab8aa642aa714ce290db9332635686f8953b414454e43c7878e3322860c4a51da139b604c8e6ca17f0dc40d8477f831e09fc3bf50998a660d3c85e8198a0db035484c47178e9e1c5c836506381920dc483150bd9452382a85dc6f70da142e64ed845116353aae75580051d4d42de1da8fe2a16b04440918020a16737940d5497f85ee0bb44bf50b19c4e0e2283cc53d20f142be6f28388a15b0dac17b8ff9205942ae8538388a1530ed422d4eaf86b63aba853cde5036141b629785ff20d9429600d80d8a1470bdc4b550a1884a420284fc6fd068626441758b1aa13b35b46af86251acd426e1968321055d42660698020934b2c9417589a4952317dc548509784fe008284ac53d076a415c25f47039a220dc438142c184ae0b040d550938e6e41ac59f50918a8a069a803c6ad0e4108ae2118425045514462888523200e1172845c38d21160692113c59b044e0ce2847c36b06ce28d2557c369155d42360308418a11700ec05f50899c4e0e2a557c367155d0a061408338a10f412c15a50858672166c1118590a107420c56480cb1445420e06480cd14ad42060dd8df300ba036a83fc01702b941f62a28d55089e06926fdcdfb03b141ee24f8d549e0b107478284149cfb0ed473e8d3aa0f30ed422b5077812208aa83ac0cb0aaa06c2839c3b5098941c65b28d54a0df049c0d34991934a3e8c4c8503b8a8240ea836c0a720d711ec7cb5069894e12fa823c5ff208d419e05380eca0cb382c07f863d0989418e2a981b0a0c3378c82dc36b036141660658de6a09b032409781aa85472d345c98b0906860a8c82c905b0e36413282fd04f140d1dde1a1874f0eee1e1c18a905d8e460e2282ccb4d0686416438d905b8d9a14f45ba84510a82281a7bbc37b06710a8e5c98b4d0d2e0a8c7bb871b20b241327bbc5ef169a0d0c7bb505985c60e2a7bbcde90d0614cc7bb504d86860e2c687838905da0bdc569836b165226a40f98a6304fa40aa7bbca071bc30d6c6f042a38546416431e8b91209a3ddc4d48121098a0ed46b385f516e941665a6904d20b2281c70587870e46343c1378ad2a09b41345c850599722359c2fa905316e94156391903085472e445a6834305c60e2c38d86cd1bd20a8c7d18b75076a415450381270989415e28d8456a0ab0ed4299819901fe1312829c359024e02e40d34fa38bea3e8a151c63d054e0a8c70586810cfe281c29785f7034e2dd405c8aa4a0a314cc7e5504f8d4214cc5148fcaa09b2a942fb8d669eef2d3469582eb165209f47bb504b865a093a824cf71140d411e053823a87930f9c1e445958b7216527f5c18b1fd53fb61a58fec9fef012c7fa402d87da3fda000c02d0001) (ReplayFast.packedGroup 6 0x417c5c983410c5115ce1788ec11ec50f6613a80c28517280c56942178a660f62061c0c31549041e361838a81871bfc34d8a070dfe40340618107042e0d9c1a5811105162bc48588fee8517085c1b3834b05ca40f45ba42178146276c5928b1b0da217e439b8e48820f028c4bf40c3a01a028c37f80c3147a423c083821705ca40cc38d828b193634ac6fd820b040632fc6278d0d01ce08bc6aa844f1acd085e0888a2d160e433457d4107946a2c9481b8b1e8187403437f80c301460d2c0888b2916122d344d482e506ce04148198e270329030e0b1857306fa028c1a581870dfe04445948b09172222d45a688b920be2dfc13d836710d229fc2438fcb032a1c6438f85010206041c38986c1042e03b407880c5008e030c34f865d03ea1acc6d9807520cf0f6c250505f85e62d327f8c0cb1fe14036051834b0dfe04445a68b0905e60e2c870871b06061b34806501785d22ca2806c195020a26a2757c6f521b9392658d8b1f0a6241aa37fc2730ae5188e31181948ae715cc552466785e640ca2b9c6670ae6044458486ff15a52d2e2e385908dff199c841911f0dfe280e5a98b908ccf199c55249cb8c2e11ca333ca0715a604443338b088dff085414586fe8ccf199c4b589cb042a0a2c38d834b1c91272e3338b4c8517028c366828b0a023f2a4dcc37b225525ae1b48b4c8e233e7485d8fee8ccf2a9450387111396199a35bd12715a5199e051835706ee19dc19689b906160e64333896b020a326c35b8ce28ccf028c1ab82150ccd26e605181111372410c32e8b2903ea0ba469449cb85fe028c0888b0915a62e444dc8fd90c422dfc7578617192926e64d4810505ea2d2a333c34b172226a408281950da21bdc333428b8696061c36686f50636065411ac28b046915ce4dc89cb218a08542b98a028c530c8c3144f0386461c6c724c2f3070d1ade35b900c9697322466d8b4980763c0a388d05f172509762d68e4884b3097418a825887b30f640de41eb83d61c441c14b3f806e04aa59bd10514523e8a588c5750c9d264609b828690d31b3438d838b16991b6e3668198858f04d42a982c70db606ba3e1c5a70c9d1dee04c845a87b31e143698f62865b044458441e98a660d3c87a8f388247103427041198032002c05e41118232048c196811105c60be459f4111932204641ae832d03d2048c1bc827d0cee062c19c82250ef6166c81a81f304e60b6c34d8fbb02223f9c7de854706ba0f5c2d983d910d21f0c69543d987b200842e2805904210cb609182fb03d209cc34d811906ba07a4091827d132219dc1bc832d1936264488e432da0ce0cb20fac6531711048e091811903ea16944c8869b223a326a4bfcb49166e14c42fc9093205107d609181f502322c444bf8b3f8d362d2c6954b11824604641ae89910182150c89c9016947b28f459f8b10a273192c08c41f5824607d259fcb3f1691407e80f82b4a2670cfc11d50a3856200fc1575007801e001405f432d865a02ec0c8833883c307848034f1586ba192c8884dfba2663a7a08cc119060a37ea73dc06d01dd2cbe1e081291c8d0a8e29e845f0a36131a08ccb9313222cbc0f4913904fa0462091c27303d104661448699206a2d3408c905f0546428c0918e7b189d37ee0f4825105121a640fd820d0416080c68d8d5f189e343478a8599004e37ea59fd0cd167d44e659791390d3234ac4bfd13b12fe2c4289dcb4d05d626a2597c1e906a20dd4597513983ea07a41ba86931f552dc62ff8b709b8308940588dc0a24b0d9c1c1505fa0be2a92891c4a522430ed4723477b8cf61dea88bc4a50a7a0ed425f50cd8196121c71490cca20715fc30650df829e052401050cd86de41d2140c67905010cb619682250176419e01d90de9f1314f47344f77800a036a757d1331d5907a64c881e904ed2d2e88b83d683d30c140f44b279f122ae2091c35b0246437a55cc33f07112a763258eae9113185c06686a8910f221c4448020950f09f47bb41e99bc207a2381c2150e0527d623d9066934f026471945e78bce0ce24c3c72f01d507a6503818703d20d748928ad322460d2c0518215153a448413c827d224e1c4c2808b911f961b4437b8f9d0bde17e4347854316e915ce38189f483d3281c5c9853303d22b4c6ec912283d3264414490cd03d22d2c55c8a870146414488186d10d8203ac151898683d343344d341e783d2079c2b94a0580ba055a4d3cad306a2061c892899122722a8c50289a7069608548908279153a2c9c551821506da0bbc5e58712953b0d2c36586f3032a2a7411a512186960abc15881d101fe448289ccad306a2061c8928671069e448c051821520a21b2c36886f7046a0744157827904fa449c3895121a242065254ec0ff153944de2ad81bea19b44944c8913716962ae4543834d20a2028c10a86d10dee433289bc351030e44945699123069608547b6827904fa449c89b87130ce22e4a89bc0a306961bcc866c121219944d67139030934b1ac41c44987934a261a899c0051d7d44c63588e0a994717e465151258c964492897c3771be544b629e8456964f09f4593512b8ab6054c0df51298b9a196a893c36d16511c0e30b870285830b0459451258c7a448c5038b93217b42f4828512393222a92890d0bb046943d636a90f4a23f0dc45314a059546028c502511d940e028c552511b8a3a)) (q (ReplayFast.packedGroup 6 0x18f407f9098a2870e941d59142a2e302648614459874a34ea0f4c3a9074a0eac29e84bf225a116431e85ef013207a2740ce8101b545be2ba857f0c1d01be071806e9d1b01340138e8c9edb192c7b6516d86aa40ea675d16d19d6134c6a3516d89a2133c679513989823df42614bab9756352c1f58d3c97570ff41f28d3e974714e489c4b9b81f215a258bc5170a3a137c5cd8bab17460afc2678b16985b308c3368c0c82130d3c0844c0f8cd230922e1c5c30b8a30b43348c0ea03319dc80c4e8b80963a2a229c5c508a545ae5ac861716c145a6337866b18213a4e1018e92a2cf165c1fd8eea88a719e432c865b09960ae42294e93a2ca081c5ed445388a63a4a5a5c67b0cf20e9c5a551658cde2f328b1c67b0b9516de1fd85b6973f458c5cf83ed182d458e1ef83f91745458633c9048a2bf19bc3328c12a2730d5c89c515d8b6237c28adc48d0bea390a8acd159128a17fc49951598bf217dc49a4e8b8b723a2a129c36b067a09ec1c182530e31455e188825aa2a312640649150a2ab0dac2a7868c8e0703443815153869a17dc72151518a9e14ac5b8514f819612145b9514d85da44928a5c55906ee06ea0edc5a303b5136e26d8f64986b05c40b78c34a293015c0434073804e01ca749c5c11d25451e1478d9aa28b42c46e651438a6a12fa8a0c3550ec144fe28d850d097d44f62ab8f72876714f425f41db83b60eca521ca43076544ee1a890850735389619e85f71c4944e6348868a9be314d46f8508786b207748434ef78e3a182c33d8ef69edb09f417e8f6ca2570d0c2fb8f871571449e29688e6870b0b941c2511f8aba1a6a88ec5c707a1443630286470d1d43d62ae90ef8d362cda872c347033143761b0910ca0e704848394fc18a823f02016c027005906ce1b781b2a1b714d481f4fe9868e3fa2866c0271a011c3e018870e9c8714ac7214ec186823b02862c36906ce2ac24aac4f912a942fe15784bd05593b06760819aa16b153c2a58a5ea14328a43a7502d86d640b284bc0c9217d424e1bf8338a123003c00280ba8daf1b5c2af45ed89f213d44c54229845217b2847c35d0d1d4216193831d055d10fe21f838aa107005c00480bea0ff151c347506f81220ce282fc35b20dd413627a904c9d8f12a4763504d89f22352543c18d150d41161a0819aa07b051c87f50398b4e16ac157502f9bca2ae2812c9e31676029449444578a86115a80bc35b21960ac415781c92169403626084c30c9a0f0a7f7c1c9039608426e4c309024237224d8c0a513613b1e13f8ec69f270dac1c449ef8a5614b429489ee8e531ca47fb4f7786b24212799c4bd055d3c1e67d82331a453c0e171838693870d0419f834313851b5e36b81ae9dcf029c05189b49c930dac8534e279bc643ba6fdc14109c136ce02e805f21fd3326064883897e3378c6894bcb86b6062c2cd909706712e3e2a78714934b0d0c4d290f096e7153c1b58b718abe1b5c0d84b5d9e0e0e2a551c00f20fd1c460af8c3c84a70dc40c482528367154c09a81b28e1b40a47138ab8858b02a42fc871084a7378c38687130356094c16241018c7a0402502c11b034d269e1a18de6916b3a3c230476d8a8241123b0c541034918de57886370b211c1e02e815881af035c502432d85a20c3216ac2d5065907ae1b381ea806b00d47514701800e3dda35bc007000a036206bc0170022035a31bce810036035a196c0fb050f18dc14342c786de0b1a08bc545022e0cb2342c6f50ec119fe1af90908ceb15041af80b320710f5e064902e818702642d2409d81860f5c04e838102222c2482f8b9107161c6c6f486751ef22e4a33acb09067a3e8c37e8b7487af030c04e838102222c2482f8b91067a0e2c38d8de9154a079c5c983d70c7a3e6c2f7867483cf17dc0f34299867a0a6233ac5a51f76026407f8f928ce717dc3b6432d816a068218dc33d07110b0628a90a084af0dbc5944237842a0d1418d41e78c8219fa0e9c3490d09027619689a7169a030c13a82730139040607f8298813b2a8c7cd85ef07ae18f408886b71652027418585a501322a945848ad314c6405c1a2821504f606245e58f32813b2ca435b8111154a2c2445a88b915a6298c4d49017068a085413d81890192413416086d90dba1bcc383831b0e023e7411b82990ce619d412b80a1013a074c08081e695470d8c5504a91999208ea4d3c0c3065a2d342f3cf9b07ae0d8c33b818b06ee44242d28fbb05fe03dc13982750bcd0cb65a68275172609cc0618aa30d6e2ca4569832d04f62a94338834d172217dc10a8bf1134e2a42551c0c306aa2a861b982ff0735269e4d38f32952318446b38a9116e62a8c2fc8b8e95232a842fa8a9095432dc45504b3786c24092592c2f121123d8a58fcee720e92c6e1b08338960f0d1c781432386461c6c57dc2f3071528d63b88b5c83d70b940f5445f8a7a117c51a845c95e3006400980d694ff005c00880da947b01a40be4a35876a1282516c5770c9d18d631a864e94070d3c59b4639807604aa1ecc639095a0a1a061c3d904de030a4edc28505b525fe206808692d712846aa48698b0a162c30d46ff802e002405e42e7802e02f214ac2e7052918a61a0838887b30f6434d8ad3018618a41b0902507b204444b58a0716122d3482f8b75068e436a34fc34121c918a61ec8ad3022225ac5038b09169a) (ReplayFast.packedGroup 6 0xafc42a404d97b610b40ff8027098e160c02685c30dca1e94609858d18151e963348bcc8dcb30446048c2f1fee3a3c2df45c386560cc477882d922c116f643c85f710f501365e68027009a3084603858d9e4e1b947fb404d804e013401686b50d66399473f8f270b7a30242298c2e8b072f6c5fa842d0cee381434a85c304e60e9a263c4c707da2f52263cbdb1d0e0fe45e84073809601ca216d01917e90eae5be8ad10c2e2e2a1d3d16b157d0e962428dce83d30dac1a0852d2162066a00fc2f11829006e24c868c801b1e9400d801f103a0dac00688bb1026160c1d283ab1f8207a4401401f9066007c2638583074e0eac27584670fe1007e0c6801f09d610b433b853f1c3e156c459442d8b060e9c1d58467115907a600d83410a5a064c8a2868d01fe121421681e88af70d048a644c79bc2160c2bd858d034622542634833801a22ea3e7c33d05e20e1a00dc01b10e90b761b982dc8f030be46d7401b84ea006a2c4cd191ad6095465e42dd85f20b7200dc01b0b07003445d84f90f9d06866468cff0466350200dcfc704e6006c23a800d1176068482184eb116506860d087a5100620cc4208780834314b4401401b801a22ec0d0910b0b12160c2bd83a70b1a006c69e8d4f04e63a04659846b1151131e1d283ab0236131a650c36b1571307e1b48388858b0d2c1624c1b8bf23fb260bc36b0c5130568168de51fe51e460988cec8343068424184990f212f3e296834122a91d5e39b8756975f11dc2af4bab8a5a1e02409c54d0a9e204a464c2f907350f5e1b883d69147378432748a188f23e5a358c6b11fe522561b1864e834f0d8c0d344c78a82131a158c3510561220e7d185f50f061cdc21c487f87c631123f5c69b01390b1e13d82e90ca60b1a3cdc3431f19119e2ad8dfa885b0e941d5853f09810ac613e82f905610ea613e82f906e60b620d0c79b090a228200ac0d119a900363d287eb08ce10b420981a10cee1fac216849b11061fac216849b0342003400a83a90652062c0c688a9112a20745d78802875314e433b801507520eac00d85250b4a22a444a85591006036443f881c801b003400d80bf1ef202f2441c015001a3284750881690ff029486a48178652441a3f5c3a7074a10b420b820f08cd186e2ab84de88cf119c43f861b03430684464461b874a0e9c20a83a9075619dc29c861b0f3622843f58817031a228a3f5c015003606a406580d9176e2f3a30dc589074a0e9c20a85830c3614e433b849b08321fac3d28bcf031a40145db80cb10391fae44187910cee00345d58ca103163a843f58bb09757220c2c4857b213a183c1258f7919361fae05287ea9083207406488409187155c270488d86ee3cba3efc6770d29119e23387df111a230a3efcd8f074a0e9c4468c1908ce1f7c1f58c1b1942419a3efc3db1b1e119c1d283a7182a305c3ef8baa88cf0fc41fb83df1b1e119c1ed83a7074a083c60c8c1f0fbe36826c7c467074a083c6c783df07d6367a6c7c3a7074a36541fb8da898b71564514c53b0ad1230e1d383a51186363c1fe8d8c91870fac1f28d9691471564292489b86fa3f523fcc50907191f962dd80528fbf32842504467874a0e9c233888d0daf0fb420183f91b1d076e01981da88cf15ec2c183db074e1b5c1ef84668daf15ec2c183db074a0e9c62d83eb0bc2317a233c3f70bc231a2232c54f06de1b5a126c6931aa907a6451801f0fd5068600f867d0b1215ec3ef81a10a6e14ec30587e50ff217d46a684790fd506863ef867d003e10b47ab85890b06159c752861b0aae07a40d0824d118635aa0d0c5890b06186c1d383a5082e350c0d08467145232c20d0c5890af60e9c45087eb1136189c6758d411d6a0682126c465099e226a0d0c1a1049a0e32232c46508c628a465c4f57874e34f42b3855703d2354c26788b29453005485248c388c622a23efc7df085b10b443f47df8936225433e801f085a1f7c24d85890af6182c51485f511852f3e2c485830c360e9c00a83a90756006c65085251a9235b42ac846b01b232fa514cd6717be32823efc5890af600341d2801b03162f3c3ef8a29093602f43f2860b176210cc5ee4a298a32184a216c3a7074a10b47ab901b14513d5e1d38bd507c222345ed4a29945232845d5c3a7111a2eaa650c3a9075615842b18524945310b41d383df1a9110b621683a7074a0f94696488d87b6160c2bd85e0910f28a43b7488584fa0d647c8484ba14240a23dfc80f22091eee1b8915088b314cc7c09002803f450c00f442f86fa06ea00fc8bb003e14cc3dd8459085e0e943aa86cd1bd21dbc79c8e0b200603fc04c863d0bde0a8a22cc4590f7e1d543668de91e7210cc80147bf803e14cc3ddc55f0a92153c2a5854d074e0eac409889b09f21efa217c01f0a661eec1d2842f0ea9203e0528f568f7f37ec3df47bb8abe15243dd4459803e10b422c867d0d251eee1d383ab0abe13ac27c854f110a1eec6fd880e885b10b422c83a50ac2158c5e88bcf1c3d1e5e07f876e885b0e9469741e98b06163432c401fa28611d41d2888d032619f42bd801f002a00342c6801b03d2221c2168797109602f405281110c82193c650484b8f2e0444425488d88ea07a44468883091a2282446c47709062232217c6cd1bd241943b7442d885e10b48614a299452400a8a1c3a5075614d48a184c122e7)))) (q (q (ReplayFast.packedGroup 6 0xcc2d18c3107f21ca477541a1839602fc0e782db0afa163c0d08677114506860c5857d0016073400981cf003221e419c83631d79039e0058019005e325c05d8be708d22f943f08019001602fc009802f192e02ec4548be708d2349c07381a106f22bc465d81c305e6332440541c3900e032441a41a181ce0064005801311522f9c23481c91a12349c5f281cb039a073c16c8339025a067466f828d1042210c427880706d62ae44d2871909fa32a2073c0190016004c4548be708d207246848d2717ca072c0e681cf06f640ac19c819d19be0a3442182f70f5d02fe017857d0396002c2c7801905720bec18185fb017e1c9c3f9864f1a2e070c7ef820d0416356c62585b9009607c43768df91c721d8c0d080e7197506860e58d170b1616142be8013034209ac722860d1ad235146b183ef0c4a16520e1c57d0b1e0bec3f9864f0e4e006415c802f05fe0c0c2fd801304ee0364005801904a2072c68b80bf1976014410581c318961bb471c80e781ce3544106844d1ab6459c69b47f38016006415c802f05f60bfc18185fb0176062c3f947278016006415c802f05f60bfc18185fb0176062c39387f38cee1f861b187c59b1e166a393c2fb06061c9c31e800b00320ae401785fb017602fc2a287c509f621141da84f3097e129442447c58c8223122fdc5fb0b4a1f123ebc8210c8220ba3e2c57d0b1e193c64b820d0f6f19ac64847278f5e19043e345fb8396321c005801d02563204106820b192230c42dc804b116a07c2234c18b1a810686009801901b500be0d0846903522bc401785fb195e032441e45fb83420bfc13b45bd8a9e15545bf4469834220c405180a70132004c00c846901b620640c690810ba2142428b85490b360cec3ff80990b4a377443888c5114a20f445b8369090a14ac346451181c6313a234c31d06f61f44813880c834320c401781a104e6162c2be81c90c1a21a4783820d0d2a427445f41a1814602642d287fe814339241c5402f90620b8c0e581cf057236246e782db05b233b40e4846915d6028405180990016073400981cf178a0ce43eb802f010e3bc40d08511046630ec2fd806d0b7917ee3e285f70f8d14461718585039607246828d151dc21bb47328f271ac638147f7402f839a2f140e781c908d20ce4288802e88d32f0c1198bdc805f0f6c05180a70132072c00981c900320cec3eb87b708d20d6c1aa83b501be06843f0823319f232b467e86ef0fe617ec393802e8fe71f1c42782f110dd1f860e58013039200646828cb71a2a34cc37787271e5111a600981c900321fd43fd85f7196e353478c849b1ac2037c3f387f3034211a47214511978a028c0538099039a073c23a8511067242a43dbc7e10f6e0d6c1aa884705e2217a288c18b0a221f82676cd891b9e2bac051858b0afa004c5e2860d0fae43a42cd4aeb8146038c6fd858b0afa07340e78bc506721f5c30681c91aae08cc61d820f15d51f5e1ae836306ae1f5c67682f10fb5355e623820f0cde355a5e2c58b0afa072433b8bc50c1a08cc5ef4dfb831a062c6fac7d101961f9a6e7c3791b5f0dcc13b4d8f86f209da6c4cd8901461ffa6c4c0991f8535061b983550b3533fe1bc826c99db1e9c05187aa925b11e47b744938c963c8223ec47d1f6224b223ec495092611f449c499383e636ba4c6c499090a2a5a481c0a7014a2712480c6690cc2362247dd15911f624042fa89028ecf15744c6876713252636241848d1319339e2a7915a985f12642428a589843003c00280bc982b3fe40d74c138a6202947604c1186fa1742605d075090a3f12604c529091e4552603c37d17ed30161aa853b1e8230141c648419be6427c4204c05a2962e7473c4c0386863e1c1c44c018bde3c525ffcdf10e362ff607f86cd0edd2fee2618fff097d2fe62ac874897ef15642e8800d03752f2e17b834318292eee3668de90ede38743404ba99bc634425cfc027009640440f84795813a1e52040c08100fa00825cec08b007600325a5cdf3063a069258bd0891f952c2e29c855906c60e347a08fe70ba206ec045800c95e704141789089032929e66a98cbd01ce313245dc3431f25000e3b780031e7122ce2ab8f08801b00346fa48ad801a45b2454c00d202d22560068f7690f700348654879801a2f2a43ac00d21bd04f6006813c90ab00348364227801a089a420c00d207520ce0068fe4903b00347254649801a1922409c00d1c99200e0068e9a8fe300346734591801a1642010c00d004101ce0258f3500e51e96349809c8dcb039c74443b19dfa0ec22e1c5c318820f7c61f45c387f20fb469642bf857e2f122c6ce931789160e33c85170a3a0b5c8af44e79e9e1382026c04d085a4592263cebf08bd114e33c850f0cee147432785b1098101365ed820f00990afe5e6828f17cd01e603c82bf14ea17d453c42bf8bfe17dc579407995ea29ec2fc8b0a809b2f6c216804d173a3a4c33c8325065619dc19881ff00f22ea43e18e05055a17142e384bd05b62e7c58b40798cda2e72026cbdb085a07fc749804d057e160c03c8c02857f3a4c5fb8bf9066a0cac19883ff07f20fb46808bfb17fe3c948b185a90b862d2c5dd826d18020b6c6028255057e20da03cce9317ee012c5fc85210a2e143c28e84e717f616a42638bfd00f2114c60244c79d262fdc5fc832b0662170c5a582db180a) (q (ReplayFast.packedGroup 6 0x5e445b41198b4a162c2be81191ef241f4307425584e60f1c40c83c704aa20f457880c9072632fa12ac3c715e20d5c33b858b0b0a072c2cd861d107a2f1c5db825517c104667cd81188b7f22dc452883d090a44622b9c0cd175511a63ed88251fa2218a1c7c7d90146208a135c34708a105e61c78179017e11a42b9837d06f21ecc1b2826a8ae705e42b98809107915ce1c7846902f202fc1b287cb05ee09ae135838a88d33e640bc438f871e1a44438438f90e205e41b180bf0cee162c2c2858f08d20f1c1ba865b0c3a2bc41c7446b86d220f2154c49121b229820bcc2a902f215cc235869106ae2a82235c0130032036443485c3039a072401785bf06c2093c304846a8b87072c0e68cfe88d7004c00c80d90b8631fc052846b10bd170e43481cb0f1602946438c9504aa20f22b9c58f0b0a196c434801300320aa406c81cb039a15cc136836506ea21c441c87fe8ae721a400980190552036433b846b10e21a441ab838f83962fcc65f8d731ada346c2cd8255071e440441b446b90d2004c00c80d90ae620e42df445788ae1ffa154c5590a720aa42b343c7831a19dc3d342a988ea15640c681790a7219dc0e681cf0ad21a441e382a906c238bc19c87ff06ca21c422bc34107121c6c3668a6111210aa6348818d0cee09dc608837d018a166c19d835d005e21c43ff88310552028c36143c7831a19dc0e681cf03921a1c344824f1c020ce20bcc5390cee16142be800b039a004c0e78019013202ec08c80bd06c21824348846b08ae11d407c849b0bc2395c36b8c1906720d94313837d0e5216140098e570016073c0e485c301e2021c0bc81750d820f1c156871f06362142313c01310d2006406c887101e209bc36085bf0e3e18a222bc6770016006405d8361017a182429c81190d2211ac2b385150ac2115a235c8690016006405e8585039a004c2c781cf089a20bc28c85590aae0ce406c88710cb20d9431380130b0a39146a98d4f196634f4267846b112d189e00985851c8a006406c8869107632e465e8cb1196e133c31388aa907737d441cc341071209ae38c8de304d520be0058019017a11342b348099f76156405f83770a8e094433b818d0b16006413b86fd21ba201e21484b50a491fee304824e8feb0e4c34d47e78c12217a3eac7ab019238a22dfc7f50faa1f4450f87e68527120c5e74177869e14ac8a28293134904260bb81090ffe16fc46287fb100e20244238830901320243d9c2f705da1eca404c1cb0392211418e90ff101220ea403c177021215f4005801d0b1e201a3fdc177021215f4005801d0b1e201c46285bf109e1ffa2dfc7ff021223143fd85bf0aae1294271880986ce15cc0a988588ff70b8c1a0838710121c6c31e87fa8fe718f43f945bf82ee04242be800b003a163c2df88078c9e04ac6f845bf8b0a163c17d865a82ef04242c2858f100e05dc17e8535094a0484260865b0a6a20e445941778afa163c32785570a6a3d846f881771ee616fc3094807900e04243ff88c5105e0d941b58fd5103120be2be858f0c9e0d045ff83888ff71b343fd4807918a072c084882f063a40f47ea88070ffe072441dc53306820e2442489a48f1720ec40680c90f15213e1ac8844909b0bec4c948498c7a1c6c5fe82b2908b073c0e48835855e45cc15646db81fe1b6a084c7ff106a0422417c1cf039220ba41ac58f0b0a196446288af108a072c0e781c905c60bdc17982db0f9620d442848458a6607340e48847106221243668de91e72400c39280990bde2114428484986821c6c7f988191ece13cc3e548478a662c5c3d041098b1e161432c87ff0682073c0e488c5115e2164423853306ce194c2bd8ec10212202438d863d0c821b34428876f01fe0ad41ac88310466342a423c2ed10b121161ac824e907316fc76a4835863a20be09082ac905b14ac358c34305e61ac4392482b8c2614d47ad48278a5643c2404d131070d201e1b5836710111fee3b787f381fe37c23f0c0a303291f1e29589a4834f151c0d347c5869a456a3d7c825100a20bc415882d104e0d0c67347ab8a9e425a3d3c37706ae166a394c5590026006470781bb06fa036a135c26b10310b866868d2b051a0b82154c8510552449442c43c7907221ac2c585850026006429b8ea501b6187c431849b1fae033430b885d1cae0f1c43247278ff617dc3e945fb8196435a2dfc585002639aa2b9c36b10310b861479098838706242aa81c2857f126c2b241198016006405d8b3702310aa643882e510b109ae3d090751149070e2108f2c83430d1c2b9419d893615b2073c86904d902fe0c5867706c6166a017c0bf01ce00bc31e820f0eb500be05f81cb039e00bc16c8eb91b5d00be0e481cb017e039c01782b9033a32146438c8918621684147802703b21b8c3738df905c23b842df8c8d19323bc41ed8ff6833b02fc073863d0b1615f40058013003202ec45481a10c1a1f5c0ce884d109e17dc3368d22833b072400580190176068431e819d04ee0afc234419d8c82062c2c2857d0b1e073c0e4837904e621bc1798bcd19f6089c149819d19b506860c5867706c611a43e240e79b9e00bc005801901ce068405d8bb1039a2ecc05f81cf03960b6419c8c89190e072464281c319020a340b7826b030a19bc1078c9084d71ebc3d387ab0c9642f43e341c3855212f47658c8b02ea) (ReplayFast.packedGroup 6 0xbe06b8343021200ba06bc57d0b16183441287db0bee028c652402f8afa162c306809d005e359c64d85f70e4e0e3c4124075823201d41a9835506a20e5c1ca857d0b1618340e48d670bee1c9c170882080eb01d406c859b0a2e09cc06b80192102206206cc0d7031a206206bc0d700ea06a4009801901b2072c0e680e681af06a403a87a10b1616142be858f0c6e20f40648bb71772166a03ac58f0afa162c1bb858506ea18dc1c987a1023209d43068819107a032466985f7106101ce179879a80e314ac601406f86fa0aea02accbf0a22326a029cb7908a2282a025c5430d1d00a60f1887a804b018c7224023804a35740118d3907ee00a2018c7f9037500a60148c4d004634e40128d5d006238e48b340318dda1ad40148c4d004634e40128d5d0b2e19ac3378d6f1a5235cc1188399006216dc1d8816319c20a9c0fd830d1a320ae40f84031809607ba014c1c1004b01c402a80e9004634e4018802503fe34640118d39006200a47fb403180460fe469c4025a0461ad2011c0311aba01c401280311aba008c68582091a5212f43368d6e804700c46ae80231a8e101c7338d191e5633cc0b4806f00a63982037c025006235740118d471cce12f46b7802700e6354c037820d051e34a2039c025006235740118d471cce346402584bd1ade009c1ff80750d6a39947938055841a34a2011c0231a32009401881d51ab9008e01280311aba0fb4039802700822fac5f783cb0b8233cc0118d530eb23fec2208c991aca12e42ce81d7046600043718b9f1d1a058c6fc82b901c6015465e8251036a035a011c027004501ce0138025006235742d480410b3e0f0c6a3840f1aa6080468c80238b8201cc0118cbc840300940188d5d0082167c6a381d5897a35bc01682011a5100b62d08027005a0a3c7984031804a12f43de4025845e34a410180311aba08bc694823103aa3134670802517d22fb42cc828d1a32012c230870f0d6a1acc0968e651bf205f40ec81f105120ae418683991ae50a3611781fb1a5108c62dc81ee845f00c43378d5c8407080c68541ef83f634620eac03103831ecc6ae407387d21b92018c03100e3083c6264031806232f46708069004a05b4106820703fe34a40c28d0b051a01bc6a98a7907fe01c46a3840711a901be68c8cbd008e1d6464c806f0d6a1acc7328df903aa07640eb822d0ae235940f78ffd0b1101c602380710d6639fc7868072806300c402f8d1900a603a2018c03101d3081c685403199c200c4039c1ff1a3100c60188d471e4a008c6a94031841e313401880231aa61d6464c816d07da012c03a80010d66359437780071ff5014e1078c4d004e01740308cf30796351a011c0231aba083c62683ff004635741078c4d041a34a40b88027009601d435a8e651e4e35bc02984bd19c1014e0118d5d041a34a41078c4d004e012c0b880750d6639fc35a8e65051a07642b8859d0f1235941288e871a8e3a5423185e28047008c64c808b1dbe35943158073189a0ff402b803d0b7216642ed87650ec639946fc82bd1a8e1024043820b1a5239d402987ca80e7008c64c808b1dbe35943158599018a2fa45f680270802165474587650ec609447328df903820764118822f1de60f246a380611d59008e0628be917da1ecc626804b080203a401180728f9733840ba8cf28bc7178c6b547bd8cd635ba3d9c20b0cde34a23d7c5150a2635fc8769120838719c42fa81c28f4f126c896479586c641fa3c5c3010cb91e060148d0280130024002815c8ae712142b9401f867a007a394c5351f2902fe05f8b0a8daf0dcc3c0467f8a6a3d8231dc35d1ed9189e2a1910c8c3f169c75e461d8cee438a2e1c369164d079e1a281e683d70cf40f545bf869a411a0f0c30903c10a16142863a88e70bcc050446b86c641f47cd4469823619fa22bc36909fa13fc2398f530e8a0c4482e43c797521d4a161c10910e10aee33b8b1a832f09442c585850c3e065c6b6401d90e20aec41e858f0b0a19646b981cb1a36004c00e837d06f2058467a82c310b10aee41e8fa1057614ac3ca42bb9f42072468682bb06ca16142be912b078e10ac22b8d5f0bc20f6c73e44578c4a300a1e3c37d04de1eba15dc8691ada0e4c12ac1190d29065e30b88a482331e8408c825510e1046608c83c682f30b9413d82988233065c2d2809906c602fc0bc82bb067e065c05f836302f2115c24287f50231115e0cb80bf02f220a43fa8f7885770d941c487190e3e378c36082bb08ae227440884991b9603c40b481a30f79115e1b2907510310aee38f86c106fa16fa0cbc7ff04aa073433b8457032e0df40e7818d06720d84017800b003202ec19d83c7039614b4234838f190e066c366871b0eaa0e2c1c483a50576215a1c7c52d01460e3c414898d06ce15343464197832e0f1c23587d10a9e170c6fa8de68b87065c19f87d304de115a235c197078e14b41a0846b03d2066c40a86cd0eaa3744408446b832e0f1c0e681c90132029405180e508d62032072c34106d6153c5e7838901ca429a0cbc3c704aa07340e487db101621ac2a784991f9e20941b08197013202943f3824e832f09541e3854f10d612643ed8fcf104a0d84296855f0eaa1b340e781c90336065c1a380ff202a210a235c80506c21fea22bc25502f2115c877827688af095422b846b10e1115e22b8870878f))) (q (q (ReplayFast.packedGroup 6 0xdf40e681b6887b17fc21e440182ee1cc21b2c35506ee07b2073c37701ce39ca1a4c483114d0ac645c81c3838621f4158861c862f0e8c1cf83a10912032c2aa831708b10ac620088730aae070c1ce8461056214ec7a185670b32026423a88c110fa231c441834910a613ec70887cc8563118421585570a221664158862b10020d94463462b8f3222f43fb839d07421efa158c46103860ac4245847b10ed0ac623081c305621e622c5c423021111862308fa088c71dbc2998eec88c3224c29b81c310fa1a4446385570ace229c23a84fb0f9a162c7e3881b1002118423185e30e7d166629c86910ad1144629385690802144434887dd0a622182288c5110ffa14c444744018c56155c20081c30f46166427d858b0f9918ae200861d89de22c2306c5371736159a2f1cde90d9a1dbc3f98e0a8bb7155c74e45c1836a00841e084c08b33229c43e84810b31168e026852487a70f441e98575000a0f0a2ccc81b114e0dac244458b9fae050474e84a50ae313842e68ed883e30d7c6ed80af071a02cc0f844898196162a238c65d004511b601c805b010d10060e1887c879711e423642b189120ac21b2c39d07421002158c47910ed070e46087a3114e16640e182b1079615c423a839f0742200405f836506f60df442d883f05da033430b84710e8a1c8c38291571d0515c61588599093615c21e5c5990936224c15888c7068614bc1e54591877a3f8a2b8c5710b22224a2cfc3b5216e445c07f86870ef606522cec20d041610722cdc65d01b10f2e1ce83a1092217d47c08fa2857b0ed415e863d212a44fc2f791711afd0ac643981c30b120f2c3ce82b1073a0e842cc847509361e64200878c85630ac443943cb879616660e185978ab2184a0e1c1c310350ac60e182b1103516562ac853b0ad50f2e0e1847509360f2c439881b0b131a4429c903e879721cc449839d0742206c1588531014a10dc39d86d5220a231a158c1d71001070e2ca849b08ea070c1e587a30a7206241ce858910e6224c23088a7062e3e9423185ef0e7e0ac439a8801087202646ee459583860f2c43986910ad916461ce83a114c214c4407458b873e0e842aa8e5d036116261cf83a108ea118445387a30196397483a43cb914e11841b5839f074223043d180cb20ea121c72e42b187460e8429880a51e5909760c483a30742141c37081ae8387231c23083cb07461624158853b1bba026446088a704ba224c297847903850ac615888008b130f2c15888730b121644297858b0fc51646338818907460e8438a858f8e32163a2c5c343093614d476a90ad0fdd162643983430ce206242ca82e10a5e16242c581310f1a16443c94589831219c4439859505c214bc1b583430b1604c40b585890e32378c83a88930b2222622cac36b0db21c6c0d7816b0b11164624d853b1da9163e17b85888b170dac17b8c148b130d0c7f942b18ce206241d183a10a660d3c38a86a30d961c643be86d90ede3d8c3408d1301fe18f41588589026205947f98df110cd16260d7836b10e50ac607f88530562216a2c2c52f0bea300a267c2f71a410afe29b82be8797231c1e584cf1d9e14542a4858504bb1bf47678515093637841da907904ba20aa2c2c49b0ce206241d183a1100214cc38a877d200617bc83c44cf88c2133c2b8c5710b0a222c243878c8b0b11ec23c87988ae3220444f84910f1d133e26788610ae21ee2267c67103120e741d183a10a5e1c543998435086e17d404c886d1e86133a1e5c461118e1614299852f079516161a1867103120e8c1d087150e321df47f9866d21e10f2e3e688010796224a2bec341163d15c67e384cf899e1446299852f0fc5133e338818907460e8428387470daa1aac23188810f1e44143f44463873e0e8423780cb0f4511862aa88a688b33d143a344078bea400a200c5f508b10f2e08d8ecf0a2644821e4c55b1ee50ec61a88e90872b0e5406680c914b10e5656580cb14490e3e1fc8780862303341b484850a9a115c34683a506223e7c3a94375839a06fa193c74104d50b861d083a30d450b0e1a78e42857b14f484c8e0b01fe1e145578e18851b1804084425585da0bbc1748972848315640e781ba81d300cc07442318d3a3552117c021025602bc3b0420986be0692101c3270dd508062678d428017002c5ce4081801602020f8c00b180d07be0058bf683db002c42041d780163012006c00b0019075600588ac839f002c43a413d801604f20e6c00b10a9072e005861c8393002c80041c1801620ca0dac00b1039065e005864882ef002c409411980161fc2084c00b0b210086005802081d33c5c2d186a681cf14240dd40d98ca6008a06bcd131bca370a00ac617002902ee6e1812f216501d629583a4805f155400cc0cb134d004e24c9152801722fc00581191189002e08c80750d2a002c03a87a10232004c1618018803b185c6b64019813a126443881c91a1a2fd45f981cb1a3616142be858f039e1ffc0cb801d0b36090444a8249193621446b381d705c205dc37182e306ce37e41c581ed0e3e16e42dd8f748027046403a800b03160d7c0cb801d142d002e03a811904ee00bc05d825100160734009801901ae17dc06c801d17ea21e206cc57d0b1e193c3eb8d7081af15f42c5860d1acd02ee03a8254805f01d408c87a10016006405d802f0d3a0424412904f0fb5) (ReplayFast.packedGroup 6 0x434210ec6a5043916e6295855f1c6e1d3a122c70f1442033452a423f847e091419c45958b2a029c05289c08b2b2a3c05189ea899f153c35787aa88c31a4c35a439f89322daa12cc49f03e32d9405dc6210756353a056c36b017501ae5c689a3015a0e7c49e806b03122a7c12c8ab880d71184056806b073e24f454f81f120621c6c3669051140107c62ac8de10e92304406280d303e21c7c3608381099e100604c8400899f03b423a86950b29086e5b78777153d07c6375838a815b24f4230839f00d602b41a181f10b72062410d84ce8b731bf4500818d0a662c94399804d0dc107c61cf8461015a07c422bc367164507c61a183890e3637a436686fd140214cc79c876f1c16400c0f8809901fe18f42f79086874319e473741f186860e2438d8de90742068439984fb15d102b61cf80ad031224f452f81f10b1d096638c821b94be07c66f1907516f906261b58a5e815b01ac1cf893d08c201cc500868516dd01ce29d81f080d701ac1cf838104ed01ae039839f08c22b4437e822d127a01ac29983691a1e300c4d2871b0e3e17bc31e86cd0d8241143b7809901fe2e2c399893d015a125c2438b54815b24f4843836903421acc57480cd1cf501ae1b4842b068627cc3f689ff019a185c2438d0f08ae37b438c871f134a17c42f98df70d821dc412c825b01de03b4317821b00d616e405686bb0c7e1b12001c18900051b160c4875e8d4b06243524685a26a2982039c39f0702118413b893d0e4e1a141a187410d8a27fc5b68a5d159e0d7c29780c9134a01cc1c4863d16061c640938de3035604bc595874584fa407a362c6c50e830dac1b48a208e4f24f43938b6d21ce2b3a393c533127a1d145018d0f164a0da438d8aef134a300c17b86cd0c7a17bc760876f013203fc84346858d0a1c9c4ff8b6d0a5e01cc6f08b028e4f1a14362c34307121c6c6f48fa316dd1a161b4836713922ab41af8240873f0e7c4d14463814a1c321cfc685168e28042318b8b127a413c1cf44638e8e24f4500846108c6037439983ab0c421c9c5108a5d148a2954066874088c724f40c6855906ee39e48a580c52102001c0488aa30c420eac5f183b108c63b2c66e810515f2121c76786c515d11d1e49e8a011716280c5b74745959e280c5604741892e1b122dfc2150b7d1cce24d82bc8d8b01b42ec86c48e0b374c79c46858e0a2d1c2308733127a297c5c58f430dfa026454f8b7d206e17ec18a86850d7d1cfe20784be8e671cc449e8b6f16fa1c5c1cf4731927a297c06e862107561c9e65c870f8192032c563470d819203b435e86bf1bc61cd47af90968e0b1c14230435b86b60902382c1d7168d1bbe6878ad08dd70bc458246e586d22b42371c1cd1b810c4630b83108dc3385458246b58c420eac6b646b3958e2be41b481a08d4f0e945be45078a0e2802230c461171107d60fa80228d4715344cb468396fa2a7c5c5854d0025141e5be8fd1153d118e10b8b0288c313e44d14431890a2df21d1c499091e2db2104c07516f907a62a0820881cb03940f443a18e4a27521cfc271153d01ce3208072870f0df460881bb026e0732120c53b1e820e3401d837b0482022c2e843178aaa0c5a1a4c099034d0c5e30b80d11a22396c49642e18e1a17e40549029062a42ec89942b186b2077413e883484bb120c8a9402b8d9a37a401540ab8e321df41c3866d104d00ae0c4834f0a661dbc0cd8fa301e600ac055418985c20634158825d0cee14fc0c488930d4622c42ad84a50a4a108c27c84f50f9a21f4769911708ce173408c418985c20624158839f074213e43e684eb1162229c23b873d018a3f5a12ec18904ba21cc1a082b10a5a061c1d183a1118e19c418b8893069211841584317918e0ac4230831686931c5436587530efa3ce4218855e862f06241a78671056214b40c383a307421c5423186cb0ea61df407f8f390abe382c341809908ea18f42f78f8485c30b8440d425d84ba0b8440d90430d4622c212ec25d05610b8618b82b10a9e0624296818707460e844638671069e118c28386f105c203fc36a87850eaa066c70586830abe0264218863d0bde11d47c28892862f0c5c35382b10a9e13d429f8189056214b443e88c10692157c3aa86cd033203fc85b889308a21e8a1a4c34905611a9e29f82b103120d1c27c87cd0926214a351c4eb05610c5e0c482b10a5a061c3d184eb1132121418b468f844a073a231c189030e0e8c1d084628d030d0409a8553182919261b58ec08c6f179471d41c38c2e0dc47d341898386062445c400b86ee156c005888c837f156c0e081be82f338840bc418983122002315c33d229910f605880b500410e763ab874a8677068c18e8fd48313062419d4125824a3eea19dc25d1f32231a12ec4f90f9906261ce83a10a5609742a08de109f21ec40c484f509d61c94398838d0f6a1f043c1809906be42dc39b87ad087a1ee20c4cde10a5619c41d183a10f6213d427587250f6a1f043be81250f5206245c7425d9f8e21cc0d1833b023614ac33883a3074218ac0c4854f06d6097438a812d0e323c0c0bf462b83460c743158fd5103518ae27588b0824b156c2528113024a18747f581c100420f3c1e4461d8ab612942a0818b037237cc5a581c106563bea288c55b111a0ddc2d28fbb0017002c0dd44898a8e12943258127098511862a688a688b3)) (q (ReplayFast.packedGroup 6 0x1bbc2a7836b0abe1d74391831b179e2382377c6e511ea1c340f686e50dde449c387854d0abe1d543ae86cd0e463fa4252862b0e4e15c4396cfdf11a51c9e4dc891a8e1f13d4495470d8dca13d448946ef89ea2392375c3e11a911b962ae84a1071a1aba2b8c1410ab615c47694231871a1574250823080df087c03746c589ea2472361c3bd08310fee01c8bbe87df0fbc1fd83e110fd0fee69f83fb18810fbe6968d3107de30fa35dc9b90cb50956186825521c1116e05c860908b51ae61b5831a8d6b017472946b38a9e2dc2353c0930851095635982550d4d1ace12a86b2829b05540a6802086bf0dd41af46b385ee0bcc4b846a792fa0bd456c435f8d3a41ea0f6c1ed06be13e40d188da8d4b13e4466460b8c161db234cc50b1e45182e7be90c0892b0f342ee84148577431c30540b390060aea057c0af01650bae175898105ca25ea1c6c495090a2d621bac48507190bc61be837485d70bac1788ade83830efc1d940b381660702342c223049d189e00b84ad1e9918663ae87230635115e0a284568b6f02bc2db41ed83da186472886fd0c4e1a0e294867589f22652313d14f0c3b13e44ce461983da153c37e8b3b091e14a42af87531bc61eac30ac26f1575179e14182ba89d3016c4bf438d891e2da20f6ce5103da08de27c895c83db39447ef855b0dfa0d7c0c584a50a8237842b78675046e07b47f5838d045e003419580610a4a13a42ebc4290b0e15fc32d414b8ab60df46f981bb029607322becd0f161d140624188ee88af04ec0104431926e0e8e23b893a873f04ec085817e848b0f3c27042398c2e267211bc6750c3908d60308020844f01ac0008691042b2e2405d8045046d02ee13a8000808b00047e38001017601141398a9f1716297c568870316f902ee0358f7900d6000437e85471bba011449e8691017609c45c4809903e21f5427c896883e313e44ac40bb873e0e8c5c3404580d600042f38001127a075c0f88045017507c621886b5170d02ee13980ba808b00046f0806b1fce08540f883570c4e07942a38ddd016239cc0bb856f085619dc1bb81d703161284227844d0f2a190c02281cd08b23f4c02c806301ee10642ee8226808b0f6c0228001075618846838d3507323ca40198d2500fe1cb462486b91fe907c600081d7127a127c13981f0842b00040eb893d0dfa127c13881f183e22e2a061c1f30606276a000cb8b168e24f4061800114020d043414213814640da0c4c5550d7500060618b47127a062411a806b1402000454f80a306822df410a848706fa084c4d18f671822115c06286c30711084e10a80a306820bdc579838b160a1c6c38f864b1e2a1b3437a86c10ee217bc0ca9133047203b431680ff0426074406286151f6e0aca000ce2f0c9618f43048559031a2df45828245134600047b38ad106fa087c15d81bb026e2662122c34115e613ec04c824516b5096e24d83b5082d08560518341030e1b945688dd71572170c280871b0bde1b3478a8195042a2c12122c3b51d9106265c58b47046a24f40618b6f0312096c5008699134506263428a0081872d1c49e823500d6091418c81890185091611a806b0756188412280bf06f6197401186650cd235641068d24848b24f406e82451971030e5be8a5f018640da18cc37d017d096e500818914be15f45be42598eae10e211bc507127908d612c8b88842b1bd419e8369042a08d411b400186d20bcc1c5871f0ee21b0438d87090e3237dc19e8487019a185c6e391190c5a03bc12d85d900020c622dbc0b3004111ae2eb86190ed216da12ccb8b04b201ac49e849908d6141c87786a516de280453086cd0eaa1a9a235c25900d624f44f08fdd1f9e2a1423590ef166911ae12c89e1127a01ac3628b3c84b32e2c49e806b0d36096424c846a84b324f412c8b47153e1acc5b7425984de09dc5c5893d0dfa0962370c5f908751b1629683a50eaa1b3439a80a504d63f846008ae08d770cfc82c46b5890e2dea359c33f093214a405385f90d6a4104281843b0e761c8c37d86b28d6b0cfc3aa875d0dea1c8c359c23b062a2ae211dc0a70bf208ea357c69b1aa91a96296852913d5181e303860302110a6631e80ff053118fe2a680cd0c2e24b2018c137021600c210dca3d01e101ae5c6821b04e601aa239c5791e1d118629b85610936168a038cc211d3d01ae398807108e601ac49e855908c22e2c7678a9f16b61a842ec85f7092e37aa2cac595193511ce49e863f08c309d410d406b940201ac7e3821b80e201ac49e8461168e0d0c10d868308e614cc1a1855906fa3d9c6f981bb08ae034c09e89a5071218f438d86cd0ede03fc1e084c488e71a640c484728d333d9c22b84738d3e2dba10dcb4700d601c4230893d04361a64500893d1f7e2df452f847316091a662ac837d1be606ec069813d022e280210dca011ca2086a341cb7d1c26297a239c0cb0aaa11ca230c6950d690a461768e8284131244386407180e20e04230407197122d1c1a1893d0a56082485a81890d1a01c43e38475091e12542f786a516dd0826104818d168e24f429583430d3210c45fa86a71aaa2df434187550eba127c2a686cd1bd21c8c37e868d14021dbc413838b08ae0a4437046a58c7a42545ad420997122d1c49e86ef0e421d0c104463f953e2dbc7d98ad08c5f10f4719446188c209cc5a345f3892e) (ReplayFast.packedGroup 6 0x11dc52d47638bfe2e52352c54d1535144618b899c874714b44f843658cea0d9424783a286cb144435287a106ca029c21884f912d910c6294876286cb1e84352851108620d9448647a18d4a060427c895e8d4b14a421885110d4a133c3d08fb30f461e6c27c895a8f4710c428886a50f423ecc27c89ab058a25423d0c6a503022aa429484cf0f421e6c4aa47a18f42280c27c89648f4313e44a546a58f4225241b2c84b0b7215242a786a506ca13e446547a1830224123a7c9490e9e24123cec0a713611e6e2ad83648f331da42af478d8f1a10a23cac5f50bf2286a3c9c11502520082288c3750a211e3e48188e701522412288c55d093e144406e875f196514462ae8431093e060428880c10c421e3c3c98ad48f1f1e546a78c8f0f1e029c553479591ce241416289468f272b344e78c1b14e11e3e30b89fb058a2a6a3c6c5eb0671164629f859088fb153423e4789891a123c46c468388f21a0a3afc3d90ebd1a061b7868088fb14a45d7438d871a11f2061c379018509762a6825c87630dcc1d8446d876a1e9a189c36b062502ee0c080ba88131024236478186f22132129c2e504a51df61b58c1489270da41b58a2688631df4249437586ea10c2249cb6909261214218477d8926123c218477ba0522a0a249c4930ec11da62a68a5a892713e424985291329124e4c4849312ba2dcc068899c8447153452c42218442088c21443c786e20f1a3b2cac50eee29c215ac2b50bde412a3b1c5b90e9e17fc2818f4a8ec313e44b7468d86d22ae2341c6170d05124e7ef84928d0717e431644e5954e17d455444938302124c218892909ca1a0c2a6868d0a5224da346c68d0abe0cfc3ae9055119d1a0e27c88d689270dd40c084930d06431430e854d074a1a343ae833f0e46259c6e18a808453109c114475f921e23d4068893a8eb3171c26f47579bc61d063a0890e8e9313e446d474786e623223a0c93b1a2223d239ecebb1fc51cce0da81848af315e470b418184ea0602398c4a50e5a016c043472d807200dc260405b80b2016c7b941bd8a5614b40de46eb82320f342ee841889571954084428589560a12033c3cf00cd0b7e7278f4f05bd0a1632a828485cf3b7461082e687b30f6406486ea87b3296c0668a26850f0ce41ec828709c50b9e17381568e4f0614392c4bd08311c2e61a870b18b1057e0af8c3302de30f2386c5751e211ba60c786e88e1705b467246ef92de0324066895687b314741ec83388dd7032c56646e588060fdc62e46c587660aac723449389f22622233c6eb1abd0f1e06886b284630f1c6e841db8a7e124a0c0d11f08ce060411886c50d76447c23381810462076a367c50b20ad1b162ae847d12d51aee090912283b710ac144822d209a445c1da81db224513961b38369120d11be27a892e88cf08c42ae869b0aba127c2188d54886b0454890435f894a137c0318e9c846306041af90c9085612940c08289045a157434e823083b70aac69d81db1a1908c61189117076a34ec0ed9121055634321afc1810aba1a6c3a6835e86270d9c51b429986d22b320f6c5c709c9072e24c848f13d906f627a89e4830307b436281cb224e060448888e312420a643aa86cd0e6a37a487280ff2246247c2108477037a249c1b0853f1fc60eb421a85ef223e38ea14ccdd1124906060e58299067a0604189875d0e460bcc7f988f486271b140e581ed224e0c4c14c81810aba1aec2a68dd1175e119c4a290ef126d119e2a68baf0dca20b4476418185320c4c36284a5039607b42ae818d0ab61aec237867706c214fc29290ef0d9e1d543ae86cd0e4637347f4862b0e4e03fc396809309863f8c0a084671da610a432184090b9a088c32d82cb03011b3e2a691271ba22ebc499446f8d760a6418984a503da072c89386c50dde1d4c3aa875d0ed61b343918dcd1fd218ac39380ff0e5a03148918467078a11bc367893488df1534210847708dd1bbe2a68dd1175e2514367c6e5126d1aee0e581ed11cd0c4e0e5893a853324640e5c6c503da072c14c83130d76278c29683a50eaa1b3413590e501fe448c59d46bb9476277c2a7852d0d761b343aa855f09322d0235dc26b21ca18dc59943138d8a129414c81cb031a156c3678485062614b41d287550d9a37a413590e51fd203fc891898308ce3b4c1e285cd037a2ce433b853f0a4a130c20f86430e7a031435d46cf83962d12189c1ed0396278a14ccae5039707b436281cb090a27ec37782f30e1a1b3c366870b0e360c6c1898375222e0a64891470d9b9a03fc89183748ddf072c12ac4851601072e36281ed0396095429680e50dde0e943aa86cd14c2373407f912314a51bbe0728a5a8c6f03fc891425584aa0cf417986ef0c6e1c646f189fd13791bbe19e82f30aba26dc2a7882d1fe627e439087430e1a157a31bcff3137909562ae89d31366453c295852913ae43bc4e841cb8d8a095429681cb074a1d543ae86cd0e4629846e680ff22462bec2bd8fdf15b9072e12a855b031a1b142ae8b01094a072c5c281bd0dca1e145b486d304d509562ad818d03da15743778731094a1c940e5c67706c214fc292825508ce3b4c2e6869b0c6e072a12acfdf04a91c96392852b14151c961d287551bd21c94505473183da2762386c52921de27a2377c1ed13f51b9688b917322451b1637286c50dca11f40f686e5224e))))) (q (q (q (ReplayFast.packedGroup 6 0x150c027801d0ae614023e5ca5b0c2e299a2b9c1810f9623b45088fc7136a15cc52647cb83023c6c53388f5143a26f4827874983b629a2280c01d0a02060450e88f50ed230bc7e789bc8a0312242ae86930cea03740939123071a12843af8cd088cb123c26741e189f2267a055c499099d014e617850111e5013e55587e3003a1d840f0804f144e153c18383510a56058c7e3805314de26fc40f88f7069e12642af87530eaa378c3668f7104fa29ac1b78465000606c2029c67d00a6212c27a80ab09d601aa055c0ab15861aec55e40ab84ba004c4854053939a004c46f404f803a0784513804f0ec20d0c1b580ab1bc6372c090812d061205fa027c76103c213ac27a805315661aec55a804f138e212c05d8a6c809f417c48480bb0132123c3e54003809e000c0cc4543817609da0f0c76115ae076c2758ad080a713ac55b401d80a600743ee8aab15760ddc7d5855d0d26410c33b84f706a209f45438fd90e92078453f85428fbb00743b042558b022c4200ec7e304aa007448c42558fe200743f990430ff209541ab830b0fba442212ac06b13b209543fb47f99f8e1fc23fbc54b1f9e29f23fac0a5014629d23f9c01d00a62b923f8c01d0af91fb638091488a87024401041bf818a06fa00ec54300a61fb400e47ef8ca6246a00ec55d0d362d3c5a2862100391fb61bb90431f561f7627582268a87150c3ee47e98c2e2d123eec4f91bc2254a3b2c00b0ce91d261bb82f91b663f4a005c5451ce6002c0d246a38ca62cb22a1c0530c3a150c3a445bf84ea24122a1c57309f2259c13a898889ef19740118ab10ca62b421b4c54306d111ae5b7865316390da63258f15094a111c71e42998a961a8a0d1c4f9135d014e0298aab00a6243c029829908d61d847de8a710346273a14cc0530fc629c40d189cf0ec23c6c3b28ad6834714b414c405380a624641b4805309ee27641b181a300a615f627c897a89ef1f8c2df436980a6246402983690eba1c8c2be436980a61f741b484f7070213ac19d800089ef0e043f4852b09d613dc00047e989f225e227bc675074a2bfc4bb87c709ee18f488b8ae68fbb0e0427580bb14e6307c39087430fba14ac29689d68fbb0e944e98dd914ed1d3e0ed80008d5f13ac000446b87021574235849f0d5d11ae2a1860908d5014e0298381037b157488a405380a61f8c4a4834307020da41c487c70e3618f46f484eb00021d243a78121094a3bbc49b40538fba02243f187dd07020da44e183890e421d0c38d86cd037a13ac00087c70c7a04842528eef00a506f63f483a509d627bc00086bb03791fa654c8fdb13f11f766f087dd0fcf13e44a947dd8fba1f8e27580ba8fbb0d042968369071237643908743074a2a6a14ccdd71fa20a622dfc52d0682376460f87210e8616fa00dc52d0682006a2dfc3a514ed014e1b489c3183e1c6c36686f500a616fc4e2869f152916fe7ed85bf13e1170629e85c08faf14cc89540cf8bde39b2015c0cf009e00aa07ec31f01f91b963ee86e50fad1f761f883fd07fe317a3ecccd702d230ca36fcc6f07d6319a346c04107851a0e002812a8443088429243c98cba13242e683c88d0342bc68846478506043c7bd462d86963ea22e1cb5315a5166e21181188ad7192c88b451184120462235c35d222507d632e81f51651070632381c08367034430b81b30dbe3b0a231d02f035d068629881a0823b00840da8590821b043408e8020838f0bb434041c5838a071c38943198a721a442b541e383c60082120c34f1775031e35b9148815f14c42fc80a920523d444504073935201cc06380ae8433188465c40c7935a09cc3488462815f01cc05789ad131226544b380c704320b844a6868d0e3e1dc4341894e8433031c2fc85a50132170c4b740c7931209044ca831904a2259c4ae88db0bf20cfc650836b0922029c38d871f206e1bd439a86c10ee208ec21c80ed01e218c43168219018e11aa120c99512ce0b844a940af935a2654137807313121f641b0896f11b61244288895d048226046ed82ed0132041c0628e0f015e166c02245c98b921f6e01186610cca356a3ecc96f1312254c87388da8faf365c1fc8c6e8bcf087c1bc85e688c718846b68239847225ba104c41d0b8e105a079c53108c501ce4d4899500e626bc079896711b61c5c4ce40f3932a26b410480f303ae2572079c0f3135d082613889af0bea14bc3eb8f43013225bc10488da8faf254c50188d1062e235a079c8db1406254a001c0f3000501ce3eb89a9131226544d689af06863e8c3c387231a1e25bc2c2836b12ba01cc46d877712cd1f5e4ca8953135a26bc50188da8fa70cfc856474586ba192c3a2477b8ef6277a3e8c1cf05e11f3624f8bd68f4f0be4789447784fa0bec54e43c788ee0f1a112c2250f4d1a3e3478a868f9710c453647c184e629c23dfc59b1641036632e80d9162904ce0998131146d1abe1ba86ae8f131e2449b47bd89323f3a33ac3650ce91ee64998fcb15251e2654a8fd116d10d963c484f906ca1ee40a5861d11b63f4438b89531fce26ba3dcc18112cd10fe21f8dd08f6b192c26147b38bca183a3c4c789046d1ec6605899c8f13153c27c852903021e242af8755135a236c4b387350bf2029c835899c8f5b0cfc60445ff943217fc53247a991f635323d3c3791d211e8e46e80a911d11e6629487990f43) (q (ReplayFast.packedGroup 6 0x3f627a837501fa0d240de84eb14fa0da42a7852d120a2634545855f0eaa1b3454f863721c90da629681bd141a23a45098a15141e0d1c1d2836922450b961a482e486eb0d240098fc713890d261ba834917063f444a3434986ea0d242a787bd002624ec3818273121d0dd600983491f8e28244fd870304e6273a1b4c6db0ea90d260098fc701fa0d2400980fd0ed23f1c1b44349937623cc7e88a58810302046fe8020864f24046b2431b938a10d419340f189323f32029c3010305011e3e58a268027011c544804700a6004c18d85290a9e046c27580010eda0eb407880a7091e157c3aa87350e9610e42fc8b4081e324942fc848d22a603c41a489268027014c023801301fa28e447580a709d600043b683ad14760e743cc431b8026011c59d425981962d0a078c48d04b24102023c31b01e2153c023852906ea0e3c1b5861886eb14a4078804706e90e3e23e855f091e23f21bac1bd11f2453c53b40f185ca011e023854f063614a400981bd01e21ae4390874306ea157a078c7ad1231011e18d852901fa058c0de8a3311ea029c2478afb0e361c7c39087350d821d0c07680f10abe011c281843b086e17f41c74385828e383218dc6af0026014c07e81bd0636294c2a7836b218218f43e38af5126a0bcc21f80a08637004c02981bd070a153c1b5811b034e026422a831b0e32378c0d8846596d2032c49b445586d624546058aec870b004c07e8a5282f305e41c2443f81962d9a218cddf0ccd0e161b3838483c32c3c0f08b2c84bb17dc5bc401384ba2a2412e8b4f01fa09747e48431087e004c5a8425d88aa097407e8a1d086206f423287191bc627f453e882d153111960de8ecd1f251156482825d84ba014c21f8ca10e32378c4fe86af0236448c27a8b58887f014c08d86af224611ba12ec05301fa06f4218825d05e613ac1c580010e3637a47da84f50236448c524443180a6157427580010d363e6c08d876d08aa069a12eca2f1456097451843c986e22aea149c52908c9068e09c86468333123c0cc405381fa014c7e489e31512068c5a087bd1241068e7e8892880a703f41e480530346039449d41a381ca0a4c4a340538a5a03f402987690346157a1e4c9bd138a239c1e0cca10e32378c4fe89fa823b064408e42e581fa28720f0c2e503c10ece249831a863b1dec59942f1a19e391a09bc3c105e1047e09f8990823b14f429284250b81012e252855b0282138474e85cd031a19dc7c484230232445c1d98571088e44dc18e804a81fb13ac07e811f023a3f1c82180c1044e165208ec11f09d600041ba833b01fa0f2409b855b02823a7425284e1031a19dc29f84d5086226e4323857100c2024c08e44318ab6050474e818d094a138429f867709aa173432d85870852024c7eb43c98d4a0c9c4e24137826e3f44051878908622e1208fc11f1f8e03f4275811f2086141a08fc4eb00023f7c27580010ab6050474e84a507923bbc08f810f05e209da07ec4eb127a0cec4739043125206f448c893b05e603f44a34435920a123c54a43278a5a06f44828a9514fa0666193855e827b1e3c49b4137938a27ec4f887171415042e7e6819881fb14b421f4031822e00c409b86e3027900c61be84590376042c018851301f90f6e32989dc874714a41d1436991ea1ef44de41bd837a1574349801d1b920da21e3c4e515290dbe13e9034844b1e747738a1083e3121406586b283c304d43be410d84fa050c08680d18322089200ec4f905120074068855d03c20dbc138865f1c2a1d9c3e641e181a20a2400e855d03e2197c1b78e1517e603442ae81e086df03441e380ba83e30344144827100390786864869c83471d5436689bd11ea3f2c50e40e986de2602068c0e9037a13e406881e10a961d9c0d141e189f219d40f8898f03c2258c4d0854f0f8906f60de828904e60072162c4a9086903a614482c50e9a13ac03584a506d20f6c1da8d3b0d8a03a468644839d0a1c1a162c289003a157413982c4878f13b41b243958c0209320d1c4f912ce13e44ca85b903450e362858f8286d31574250838d1aa90d96265865d1d52008a162d1150d2d034627580d0849b17742ef810881a3093433a80d0849b0344144801d0aba0b141ca836501a603541b4838d04990e56144801d0aba0d9406980d509420da6891823107290b160c6855b05120074162888d01a6035433b879306d10e5608a802086cb2234162c289003a000433a814b0463129459742238446251c5048aa71fa22e0a111c499090624ea0edc6ef1e75072e1a88746833f33d41cc8ce8803b13ac00e80d180d6089c3a6401d809e007406881810856067c294856a833f060421583651f7a14a423283c71272241416288e6803b0344027801d033e06044de81cb11d20b1447941cb943a123c7e782c50445067e068842b06ca00747de80bb033e3aac21586110aba1e8424f8d4d19661e541ca88fa81a3150c280804f0a4e03440e581db13dd072e0c081cb126608c44984003800606ba0e5c54f212e133c05586d903961b343dc40d1803a013c28085430aba15cc35d869301ba0e342508cd101a2032438747a9846224ea2b9c1db0a85149e0c08e111e363ef4293856b8c2215741ba849f099e1ea22a1c501009e00742b5855d01ba1a4c2a18cbe8ad719d42ae80dd0ad60e342508cb30a870344064893a8a03) (ReplayFast.packedGroup 6 0x28c4f840fb878e03ec2fc825c81f71d8c5bb40e78f2a28442fb8a50813b17fc527408b91f63e9405d4061831e146428f81910042115c03084e080bf0cc474982ac801b1e6c00680fa8037027405d400d86aa2a840eb80450032006c71f837703760034005833b0a12377404580db00be0ea43108181026d003600d8e3f06ee06ec2848ddd0116039c01d81cd04be003200dc1d70292053c31781d504e6006c03a41d5829e075207dc1d703e900361bb835503160e3c89781bb01f6003419c850f1ce50e3e1bb83550a12145c3748e72852b09ec0828294870f044405d421d843a1c4a145c4d11a7d002e005828a86e3002c2e14073801601ca0fac00b03e90d9600587a4813b002c04e42578016095a1a2c00b20e10cfe0058a228677002c4d443118016295a17ec00b17210b0e0058b7485470d2c3f0429982421ed202bc0572119073e06981ce8527073c71642598d2a3d7434942379a22185c51a86dc8447155c76741f18cf219ec08441e380162ca41748b08805700ac0d741e1867e14c423c80a90bf2108421d873b0e461bec21841bd8016281a0d3c36b06821a020ccc3b520f2045e34384be803b3e6400e8019008a155c29d803081e303c46c58d830cd236da078c63d0cc2362c3368d848163045c0be8e230162115a00ec1991f32394400c804501e20cec171801c833300640228199034e150408d84a51f861cb4305839f02fe051421e41a7810a066608d818481e33e6434b401d8016007404e891711fe23c449f894106d6190471240c380162d7a018c6950ad100666f08fc7034e06f40f080c303321bf453980f100621a540ce81e31466154c00c81f119421c6438f8de30ee227f457e90d315cd07c682c8afe803329ec00c8a7683c7030c277891283c3069c0788031018628cc0de81e106d6169404c80c3161a40dc58041e1818624620d3c0c31ca23e6430880790d2a359a085c559070d030e7e38199021619f434a8c5b037a030c0d38653146e2cac1b586731ca22a020dec0c3086a069e26580c308e1042e08580c303323e6434a81a718b629a20d3c33d0aa60782085c0c3033224a47cc810b162628fc174827b04b23dfa061c19901e214ec7cc811b0d2a15a428984c11da216c475d80c30c9d06960058b928347002c53141999f8e050a0bcc00b154905de37a823a8287002c3f580ba826f002c584411180160442089c00b1651043637e827682171a5486d410180161faa07ec00b0196032456440f19f8e394413b40e580162b4a05dc00b128502d679b909281572e0c49d849716b101d60058b7e803b002c04e89228037002c310849f1722250c7598ad280272d34005c1bd0016004c05a801d12322764586904f00ea29f2005c0ab08fa152c009852b016a0074005855d123227645868ae501fa126416180e500362bdc2af85ef14660d9c3aa8adf0d9a37a40d1813f0ede3ce470580ff013218f422f82a30a2a04da009c013015702d42be4013815602d42be847d0a96004c05d852d016a246458680f112322c3c5728a6121ea2bda05dc01d13b202d6086810b068e17b427580b501760402085c01d0fcd0406080854d0c390406296801d0202448c07f82230215040649e8a9f0f7a3c2a05ac01d09f2050a055c01300eb09c4005404fa246040488b401d89f204340f18075021a002c0f1804f04de259c0898381003a25ec1a280ab12ba0df42ae89ad093213ac0228177130218ac38f86c1016a069c07f81790c7a443a0bbc4eb008a0434005804f015625744dc80d501a617b40bb91228227013c08680ab12ba002c4c48e331fce3eec0cc80b1008a0d940e7811308b102ae08681e3034a01d600e89af01561e143a18075133906960278545021a078c1b181f1131206941b580990f6107c6139800a83c7123446d400b89f213ac23e800b12dd0666821838e83030bd41cc8d24801713e4005810d12a61f8c4b388db1fa226720a1c3a30302254c4ca88db05320662086c7e30025013e0c081428017013c246810d11b6267400583111359002e4c4800b028713ac022410d891a0604022854b132a236c294848f0abe1d4c3b5899d0c7e0f22055c9af1f6a25ea027c04f09d602ec0098236809f013c27580bb00261d82027c10d009e02ac0a1852d141212141e4414386e207c45c140ab821a1eac36e86ab0192153c05587bb093213fc29687d50132272c4fd85a517090436487804f128e043405d89050e0624ea086c10d09da236a086c0130f5211a4893404f821a050c02784f90a9e2b1456a896f20821d543ae86cd0e4609ac4e7804f07663f1c55d41438526050c3dd8b7682871eac36e86c101920a4c27c8b7916ee26540558499002614b4076836108de27c2086c18109d624f2068c35905fa0344086827d1e26050c0f1446f813211ba246ce510025121637e8012837f1bac88b40b5813202d405881bf01d9060633a818100250a0e14187d088fb02ec00943db87b62802237c54114091156076872f035910fe02c815888730d1c58f44358ca62c521e4c4f913590db655d836d16290e960a0817c873b0d0c7c5411d823a1702086c2fd02190e3e1aa8764847f3a4c11f437586d60f22005c35500150da60c785e680df063403743498a7e167a18dc18f0c4d0b964e7861713f503f62478fcd2209004e0098fc7069203f4172854f0635))) (q (q (ReplayFast.packedGroup 6 0x9cc19d89ad11b616244d7896f133a222413a896689db03743108239197113ae29a873d1be1139e63c83f718c913961fb8c3e89c7138c66583e5198d138e1ec83eb1989133e63c83eb18d9130662083df187d12ae2bc80f08933008c24bc6610cd2349a00cc019008911160478444892731ac1ee8c72891f1edc64b419b8a6a12947b9819b0a4912363298b2a888b1114214448b88963bd2242c5571f11036e06e80db00ba452a240c341217108ae61e816919d10236115808d08b9108e29d80191eb201121bcc4030239030e1bc80c2823b09ac318407d876a19dc0cc811d097e108c03e851086a70d4c79e447f87323d6223ecdd508df11bc69f83df1a6111be1f583f71a5911a6675800088cf27a44fb858513f10e76297839c87f300e429a9138871f155c11f84e7071d03f628680fc85170a2c677407587f201d21fbc3f700e911662458074886b120403a441d88fe01d2201c49700e90fd61fa807487e70fcc03a43ff87fe01d21fec4f100e90fc6277807487db0fb403a43eb87d601d21f4c3e900e90f9e1f3807487cb0f9403a43e387c601d21f0c3e100e90f7e1ef807487bb0f7403a43ef880601d21ecc3fd00e905263c7814886db03d47634221866a0882045c5ef01150ab61a882ac853314fc14c42578a7e095a028c05108690d36862836c80bf0c9402f4225844a423a1a2c1f111290ba66ea911d046d099e2d4868c8023004434141c387e201d20d9c22700023eb4035413b894a0d7c74e813b023906061748946826b1e34292406d80da01d2074c9ad01d2236c243899c81d30d1415c800d12ba03a403986fd12ce236c29d83551eba062c0e186771f4a1a445d18fb91f2a03dc4d6899d008a056c0658135036632ac4b782670301070e03986fd12ce26bc4d685f71e860d34006827312ba02644b78f9d0de637dc0e1899c871b049c7ae434580e61bf44d6899d11b6259c1a289af111209cc4b7434593020d543488aa081cf11147c4409d81ce027219fc61101f6324c481814882e70e347c7845d09c6108c255414982922a5209bc13702e50ba649d8617121d0b1e32e80f082b301643ba86c702b10b0e0c2815f00e50ac603a84df1c560fba088c17d022109ae2ec807484af190c8344241808e04c41d542378dca107403a42358cfe1a1c39442258a720e1a015c02b1175086603a84671a7508563f7893c8027003400941f588360f6403a41e387de01d20cdc0930469034627d8074819f14f4299834f0d9a37a4120819b2006146c06740c38efe034203ac0c300ea078c24e8ed6838b1bfc31c402b86d61f5c38c871b1bc600aa001c3890e3219c40c381c50a660c8c38d86cd1bc62f2c001824283c7155c306402b8aaa0dac015905a837f0bec15841a5834a36e43328dbe834b19ac3308dba81e71244079407596b606940f181bf13ce01d449780c31f5e2d8c5b0904f1c69078e4978b5b018606fc4f380751ece292c2a98b310682379c0658b58837f2d6c0d2801916b50696279898a82e7238448189d0826f1fd48094113844a1e8c4764111874601ca07ec5150ad103e68ae83c2815f0944072407588e22d6c3298b18809f03f400582188027044c05d81010026063405d8377037a044419c833b042e0bf41a281a50a7e04dc2ad84a500ea149487c8137020a0ba413d84fb0186013c364817300d202bc1618423076a06fa057c347014a14c422880af01f21b4478e873708b1013e1a386cd0e1209ac02782c2826f13cc10a4111a08607d2009c1bd0346044c19f80bb0222095c2de81b11bc61c642bd80e5002504460888137058e085413d834703c6095c2de807503622c7c36c82c30e12013c06182fd092e08da19fc0bb019601d2188c3510f4d03f607e833f019a0c4219cc111026d025604a833888b3108423d8436826704cc754443d84aa3b8a0a4c22d029204f221dc119086110d62dd8f00886319fc0208df0855b0c14156428d8c0a0a321acc2fb11090ad61ac89a5180618f415a43d987b20ffc1fe83e518d10f6636f840307da36821e4c39f16ed0cce1998b4e878f31240b48cf0876734940b88c48874f33c40b58d24847f142c78f4029805208fa1d1c7d902da059c61b439f958a185c5b443338fd22aea15dc3610c061a12124c249057508861998220871f1a6476a43578aae166218cc36b160d000e2a98002859f185c5904295886a2d1a12ec56d059e159a129c4d90bae1492121c36b2155075e2a9906307ae1b6403486cd0f2e06120eac18d150e149412f85eb20ed0606121833882ef04bc31582530e3214145f8414f85f60dba07cc1050c460a52072c0f904e6039207cc273029e03e42c48a2681f309cc07c8ad6829f03e41398ad70302053c13981d50352243c1ec8acd158a121c05380ed206e1afc18a830f02ed0756139890f04e63e9434883570302053c0ea89cf1e86113c55083190aae13da0eacfa50bde0d2c0518acd206e17ec0e6c3151521060613a87c081f309cc13a80f914e105be641816f193d03e607c814f04e617dc48781cd0f061dc42f98abf159a067438b8ac481f3053c13a8273121e17dc0e687830ee217cc56684870e2e2b1431880f90baa3b5c2cb84870bee19f406e83d90d520e9c66683b503023c120e6c6a103ce273c6f08aaa81c7311c64980e3196d06062ba9102829f09cc56a41498f1e) (ReplayFast.packedGroup 6 0x1bdc06acf9d01c902de0de80870fc1027e6f0801c80cb02ec17e849f16ca353a024c09f00ca0d4405b836d097a0484842913b055e0cbc19880490d1a099c2554049817612cc29a80d50ac2101429281cb0092137c129800f0126174472940498092056c5fc815c839702ec89e80ce81ab02ec76a80ce816f02ec04f806505660b0c25883f9016e033e32e82150045027e2da81dd017601941398dc90c420604039809f00920e9a04fc0bb0116155c76b8599081e1844067406586a202ec0e5837304fa1a440328557013e035474982750a6a129430888fb17ba04d206ac27d05f20d447998310813f09d404f80bb00ca155c0e5869104fa0dcc17c83510c2223ec5ee80d5006607fc2ee820703e243fc36b8311055e136425d813481ab02ec0e586910c2223ec17c8273019f18840c08db50cde361a04fc0bb03961a4406a82750c2223ec04f80cf03fa079a032c06505f20b0c17c8351040a3c4a032c0bb03961a4413e82f906a2075406a806503ae09d404fc61111f6027a0ebc5b5217d019603280ce83ab02ec29a827506a208cc17c837304fa02ec0e58691051e092430888fb17ba07540eb8207040a07e487f86d701be106420d84b30ac204d604a813483ab12f40ea81ff1c621b5a0eac27d06a20dcc0e582f903aa0b6c0fe8e410831075677185cf0b9a048408a84b521fe106420a8eb502b215840ea4249866e0cd474982af0492184447d81491769092612785ad04910a3e13a80c084670e3405d40b78aae129476d84110c25021e05b81bc801314d404387310011077e01985e0813f027c0ef83eb1b2101460288c9c83af426c1d84051886608cc54a403383fe291c2d58033056a340410685a90b4e177c2ba859305260f5476c8f2b03ae0a3c15b82eb00a2330466787e519550bae03a8c5280a3014403a8c70856f35dc6cc805119850a3e3768e6503b20adc3768e6503b20a3c03a8c56851f0a3c6a84293806616a42ef820f05250ade8a38d78856b083c2d485a70bbe128415a85df0b520ac215ac67f22390ac6260807507da34b214bc29707da01d46ca429798da0f7c6324293852631741f68d8c852701d41ef8c66850713547b241d18ac6168a019c5df050600cc5bb8459128d00ce14182fd0b52169c2ef857503a216a401985df041e30fc1f48d2c8067177c1ee83f50b5211d4141842b0b56169c2ba8593052600cc1078c5085270bf40e8c67f07a100ce019820d041e31540e88a431e4d0a0e2ef80ab883a02aa13dc2f31fe61ac438c84fd20c109e62aa8d12820b1a3425c8575020a003c72b42398cca360210fc2f71c4e40b20e8c1d11b4631cc1f18d9a843b361c6ba8c7b1b5600b46de41f38d0e3d220f3c1e718c20fdc63b41e780ea0fbc6ce4095812a14920efc09f1b39075e68090cd006631720e8c1d11b260fa463141d187ea124a0e7c57909b2137415841bf891a2e2a086c30d076504162bb83bf0851040e1f58c4081db139462240d585f20d4413e90391c56034e0ff86d6819f0ea477886d68137026c0678d3107ba34fa067c3f307ce34b205fd06303ae1b6423a80ce816f041419c409f87ee0f7c6d3409b9a7a34bc1f08d4a8093056c55183770ab24202021c441097100a601484f511b613b44ae84ef13120cec02189af0092259c04d897b06b60bec4a98533217a376458b863d12de0dbc15b81ce813701244b384ef008626bc4c482f307161c6c6f481e7135901262778043135e00a44c480730dfa254c19181bf12f5010e27a84ed12ba010c4b780d300520cec2ac80730092259c037821f0c120d8414180b703be093a024c04909ea13b44ae804312de034c277898911b600a41bd833b017e254c06280a3020e0bcc1b7897b052604a43a2404389de2624021804909da2574014837b067602fc4a98341183e1c7c3b8899d09f626b2021c049067601cc24d89ad0086188411c8d4e808713bc4c488db009213b44ae802906f60cec05f895309ea031403980d301aa026c08380990146259c10f860906c20da47648043049d026e33b802909da2574277898905c60bcc1b7897b02a60d740f9404991b6267424389ac805326b446d84f509da2574086899d090e13bc4c480d501a6031401489531bc20bac20081068053236c27a84ed12ba04344ce848709de262406a80d304a226041b380c50f92061c1a080ed135e19c43eb85330e0a0e244b38c030132027c04d87190e361c7c2f886cd0d821dbc07780ff009200a44bd827b02060872014c37d031a00a415a40ed89de26241a0898106ce03b4176838281db13bc4c4834111b613d4276895d021a267424380d501a60df44c080c5031a01cc38d871f0e121b0407680990146259c037821f0c1238bc1b08279049e18f40e8802905da0a5a086c98111b613bc4c4896f09ee26b4201810d12a60d0427c871f0ee2267427dc26b1b8d13e6277829113110436277810d00e513de19d8073093613b42cb895c83e709f43c081f30d1e428c0418e311bdd13d64d684ed12ba0cec608896f11b6267411c8621019a32e2278c6870d9d13b64d681a909e2259c13781db09d90dbe277898905c60bcc176897b06de2602278c99d09de26240c488da89df236c4ce84ef12ba09d44b384f113590a5e14b897a89e30cec07489530696121c06580a30e0a40dc2fd89af062a1afc7578fa489df)) (q (ReplayFast.packedGroup 6 0x99c39842e9855e0f4c174402d9aa2347c6218d3d005a34021ebc3d7041a083c0c282b1097a125a0f3c3df041e0ac2064c0c903cd0f7e2e2820d041e061425e82fd06760f761f8806a87af1714011407b80f60f5c0e4808506df0abc06a84a5093a11041b743d7841e0f5c042820b1e9e2d5a1ebc20f010a11ba114c5e904510f562438b7687a3155405b8928877f107421a894687670a3c0ef80eb0eb107b625283a68017077c07581ec8013002400543b1a27a002a1d3cedb00150e6e242800a8337066c00540db81b6002a1c7c4eb001508d611a800a8447088c00540e981d2002a1c6c38f001503f607e800a857f0afc00543878876002a1c2c431001503e607c800a87071624005437b9f2a002a1abc357001508fe11f800a86ef3d54005425d84ba002a1b8cf590015042e085800a86df1184005436d9452002a1b4c59900150d962f1800a86bb176c005435b88da002a1aac72900150cfe81f800a867722cc005419d833a002a19ccc1100150cde62d800a866319fc005432f9be2002a195cf5d00150c468a5800a85fb2e8c00542fb9cf2002a176d0db00150bae76a800a85c73ebc00542df9f4a002a160cf6b00150ade762800a856b3d9c00542b39c1e002a157ced700150a9e767800a85433a9400542938c26002a147c5570015099e29a800a84b7156400542518d22002a124c49b001509062b4800a83f3159c00541ef8aca002a0f4c5630015078e2b0800a83b314e400541d18a6e002a0e1c1c31a7a0f7c69741c387ca070c69641cb9a7a0f6469f41bd87ca0fac6a5419592c226144ab89771c36266a0acc61b001500c650e904f14d1009e00580270a2e0cdc290851d0a1e15a40e884610cee00c413a827302b21844310818111f630a2018c00b0cee145c2878030804f002c28b83370a421474287856903a219ec33c8027049a002c33b85170a1e15a419b85210a3a074434a8195037a01a41cc872722d230b20dec00b032a19dc28b850f0ad20cdc290851d03a21a541cc81bd0822076460686790a2e0cac33b83310a3a19b43348c23184a0b5c0e541d9865619dc198916922be160c0e5c1cb05b2051c0ba805f0879072e33b85792236048475e41bd8e4e45a45d341958016145c19b85210a3a143c2b481d1081a40640c180df22be303c606416d8f861cfa013c00b0a2e0cdc290851d0a1e15a40e88461004e1034216807303fa2f545e487791799009e0058521066e147428b850f0ad211840398195001605b45de82890a2e0cdc290851d0a1e15a40e88b99037a0a9c5f3858d0b42009c0ec86e70e563b945e8840f0cd62f6a0cac00b0a420cdc28e85170a1e15a423080731d260cd433b81e3032a05b45de81c51dee093c19f416d82da2e620cac00b0a420cdc28e85170a1e15a423081d1081a104488d800b00e6145c28785691d260cd419b832b0cee14740e28b3f006e3bdc00b80f5032a093c0f782270396044c04e8bb483c7002c28b83370a421474287856908c2143c28e81e308a6130a0f1ce93066a0cdc28b850f0cee14740e28ef7049e23ec5ef41cb82622f020dbce630541068e2db81e8833f067c87e8c38833f05b40b48cd882d733a42688d1c82b710640f14101815e05aa05dc25b0015004e00585570335002e05d815b03460404005801282b7040407281a905fa0944064862106e2380a027c01b009e3f1c074815902b60ff4035415b809e05647ae8f43007614ec0c582750aae15a42b381f7094a07420acc275009e3d0c04c819f003606dc0358159039603920acc04f02b606dc7e380e91eba067c006827305fe188406e8047074e03d40ac8c4882b7006c0db806b009e3d0c04c819f01ca056c0e5c0c9130e418a0adc273036e3f1c006815b009e03a43108047074e082c1e341b7809e3d747a1803b0a76006c0068ed5044607dc75381cb036d05ae61b816b0455072e13980e5039603245dc41cb8c42184404e80471851067e00d8365033e3f1c074419f8a763d747a1800d02c601b40e5819f0aae088c2b48399015e394c13a900683cf008c65786631975067e0f381cb00d209cc0b182e3001a056c31083c70482067a0f3c1cb02c600340ad80ae8397072c29d801b08fe075e279806a839702bc0de835506e60e6c0e581d589e6089a0e5cf431eba00ec0a6808f036d06f60b88bcc836f155c29d818b1cd102be03481710455013e1b2801b809e3e6c2d2801b015e113c2b640af809e0d54550804f0036108c2d280af2106151c1aa8f9b22de401c345800d02ae13242ed80451c8a33aa057cf79009f013c0728251001a0372027c0af0d2200340274195895a230a0bdc3010d2905e60c8818f0041014e02981470aae0e1418182df1ee5050e1f780751b3d04fe2b6801a81d700cc71540538176002c06a805300d21a6c07281a305fa16f420183d680a7051c029869a81ab3e8400d40b786d6118a043ccf709a636b2032c903151a028c4f4400980b20022005c14304ea050c00680bb01aa00a404380b706f609cc1c3800b0c42019466e82c11692117a06ac143016e00341bd813f04ea381c0db851504e6002c3108701098e019205bc0b702f209d40a140b782860bfc2f7800d037a02ec1bd834b014602dc014813f036e031407586f901a903ae36986ad032a05ec07540b7828600340de834b0bde02ec05180b70da2) (ReplayFast.packedGroup 6 0x34046e2859d1af201446be40e1941208b41da80e10182052465189f082730e0447a874107a209e4096814f123503f621083ca81ef07441d7845d029a05cc32b823c816f0fd41f2408b8cba0fa2040c131016d001600280fc806f096c0dc4005800a082c0b180f7027e0204002808b006e13a410c408b811633d207ec00500ee00a207bc20f0009022e695816519c5020609f8005011600142048ee905820744120828f010206ca002c00507c603dc07e8db107fe31e207ec3ef07b231d2002c00501fa04e426783ef07da36a209cc1390286013407c4139975a0fbc61340fd81a2001467a80fd09a60d7404340fd98fa0fbc6dd4005800a0f1414b80fd033e12f41d883fd00d503f60028cf509a2002c043c0fb0001001667a800518da05a400580fb000203ac04340fb804a00a2002c0fb000a398a07dc1f31d62112c13381c3001603ac04381b281ef0d5488e40f1811a08da070c5af04b6063429284470f65034e14782be8193034c1f580c881a72e941f68c1c81930fbc5d040bb89520e9a035c00105fa01aa054c35106220bec02e90f681370094200409787320902048c21716f102360ba8077810a01dc03d8dd480ef022c026802500ee078c24e807b000202341458ceb08de0ba4021817f06061972046c07b004a00040758cea80ef0e3404680eb00ed0236012838d08d1022e045807b027e103401280810001022e012807b00023754040cd4909a233d2016c021084a1272012c025041e00b41f9830b01ee1d6c5ab8039087901de6ea81bc80830f9c0e881f8805b00b401280f705be3ba4107808508f900b6012808501ee0f72012c30b005a009407b81831e7e056c0c284bd0eb500b6012802d02b601dc1cc8185008200e41dd808104ea0792040c025005a056c03b8399030a03dc0c180f5008207d4124839703c607a439384b30726009c1638081032204d4169821080ef0bb407e8025005a07d4124815b01ee006403b830106a63cf40c2818301820c8402081390102025c13980dc80ef03dc32e8025005a0c2c39380f0805b0c2c01640558b0e28b2019c09104be036a016c02d01ee39040c2818301ea018c06f803305da0582019c37305b60c7c79e402d804a00b4124901c805b03dc1cc818300c639142c080df030a03d41cb839304a23904012802d046e009c0198161031a0bec01c81b51e6e41ba019c0250dae0954078402d8732060c1f380df004a10146bd402580aa0c041b98025005a0b8c15a80d3020a00cc13a81ff01ca09cc16d86350176184406e8327013a03240454055804a041405d802501ee0064016830b04ea061407f805504a2051a02ac0f7005a0064019827504e601dc060830b0306015403580f70c42026c100802280ab03dc1c180e100a901de0608215126e24140458d6500ee060465380a911cd00b604682e306020ad407b802d003203ac124827301ba09d410380c10c2238c431080fb0289023607b865c805b171407b813f07e603ac32e8ee30cb21e2c20b83730b0e06146ff8275008211cc75b8267072e081c13983a1011a0f9c0164145828a0872012c5c701ee0c2c0128182828f089c01186a301f6221c1ed40f781ee051c1d9800b03be135c0f3414781ee0d5c1338039055e1294205840f02da05643198330828b038c0c040f780f603dc1cc80d481ef060c0a3818503aa056c26e80f101ee135c0a281bf051e099c06a8733032207241c980d483ab060c0c284bd008203c426c82670242035416a83930306115c0c881bf051e07261cb8094837f143c01382ea8137197401183ab0ca606fc1678ab08073372401c40598e1a0d143084039847e08ac026803901360484183830902fe01640e481d503c6110425b820521d5075611f830700f637540ea8267056e0a8413980dd0ebe138a11fc09b00723c5414c844b047d0c1e0908185060e1a541154103820631141f68d3e84570c24133837103aa38246ea8d5f07d635220eac309041e382204dc09b041e04840f6847d013505ee34a82408137048418481848073127413382c101363c5409082b7047e0c1c80683a70072382205fc0bf13f63f1c27980e8817f24ec0ea83fb09e6267415a8a5b04a205ec5c28b831406413c5b48a9b04e202fc56641d583aa27ec49d83fb04561006279802887f7132c3df422b97060d4c1718a9b209e2e120eac04f127505ae11580d103aa10340b583b1044e34aa0eac13f055e0752192c00106d201aa013c325004d0fe66f1858e87ef294c05289bc85cb12941d982e487eb13f432441cb9ce24022001c36b000506f60de81ca87af076417543d587ae0f5449b43f384a204fa1f4c1bf00450f9e1f483d707ce2e0a1f4c93716ee121c5b443e7892224ea1ebc47908f6251a0ddc0f5007e00820dcc1b903760df438042e5846e092403a428389e601ca09ec2e514110196032813c820b0f5c0ef40f989b60a0c2e68f65020a395c00280f885070744220828287cb0d043be43e387c631b41f28c7487c70ffc1f68da4850b0a1408443e1894a0eca174c3eb17a507ce14b81c38b8e077a0a1c14309cd026e0f9809b03be12742e381c28137026c24e82e8813707cc24e809a83e70f841cc849d04ce0adc11f81f287c33d1c1fd82c2822f07a40f181171ded0f7e1f78bd881db0ba40fa407581da0fbc03a8d3082070fbc08143d3851e)))) (q (q (ReplayFast.packedGroup 6 0xe04021800106ce00e40398077010224640d088e701a209bc092890f02ee23d2040c005126e251c2fa894880ef001449b89470bea17bc78a894880df001401c807305ee251c1ce893680870014141803980ee0ad448d8077070200e433e869505d900e61c08077129200e40ac8000807301dc0218341056a251c002893709961fbc32e8039121e0a44390893b0c4206042a88c2b018500e64a4806f00722462037c02f070201dc12e8005093a24ec085842f008624dc4a3828903c224141de806f04ae047a03bc381013e239c0028937128e0b84482826f00860d041c080f107121d5c38c40438702027c473402b84de241200fc2e111cd001605e817b000a02fc1c083f101a20004025802880330ed41248677222e12542cd839a800b006449d802f017e239c00f891911ea155401582f307ca04b40028029054e0342002c02f000a02fc35c871f0ee219dc4a3808100fa09ac042813f00ee03241068042810b0abc1f8893c80fb00bc0e88249076a1b3c03e810f074d02064a385ef0c0a18040408249010a0ed41048257021102061df811c800b00bc15f80048057239c18c8948803f23d405f801f0056252200fc0bf11ea0e040d3890f01e243244828ab907a21c640968de3029e04e448d8029038e1d3a00cc0bf070203c449d88f50aaa007c05f90fb120a049c2aa801900520e0406b83d10102246c096800108ee09640bf401f803200a40c58919005e02fc1c087cf003e1c640008de3094a344c0d7891b025a3a7432b865502fe1a5433b81c10b160e6a00cc019023602c20bdc02f017e0e040e8817a80571e7c0158946817f24a405f80250052060e11180d080872f64021807482ff034c002417d86de05d61e982e4817b00bc153403d805e00f422480bc81871ce4061410d82c6043207cc0f901a505ce12482bc82db099c5fd40b180f602c20b2c2511729056e133871c827f01dc0be4129808a27ca074c0251675022601280e8803b0224012801c81fb099c25f40f984920d22078c8f506d624a2072c6fd167503661d8833b01ea3b2c30f8b3f0d85026e1978331077a101476583b080ab10141d84049805e099c02a8806805f01241478b8b013600ba024c049051e00bc05fc0fb012b13cc49e4049851e00bc02480bf16f9012602480cb005e09cc017825b01ba188465c861701c90126147802f01f6096c2798a5e805f0124017825b14cd0126017825b11ea025406c825b005e012452990e705c2289c1378a1c8093096c017809500920a3c00085150a260fc41249079057a44841da8a6904ae0e5407840d984b600bc52040c3830e14c421080fd099a1bc204ac04904b600bc1478019137900be017825b051e012400c83750a921d7c0d88de30e32025431080dd1972305c09e409584b61d7c31080dd012900be147804900320004017894717062d3c50480cb0682090a017c02f06d624a45a2848701960a3c024801904b6000428a85090a26030c0f1869519661adc1f88199204a3a8c64740c384b60a3c0248019000204fc65f83f10d6e09248128ea3193500be14780490002145c017812912522d141098a8901f2030c06c40f992522d1483a86d90d9a2b941a3843901f22cea094c26f025200bc1a0890515720b8438d89370d9a03e607c828f02670fc40004129805e0d040248549182e1a7c6f387190e361c7c06584651bc61b3436081af025a09bc54d80a3054603fc07c8403043500be14780490032000428988e713c627ec065802f0486282c19e829913b103e612487ae819301dc0c14095866632e2031c4f3000101261478401000100b620581c28043099c01c828f094a0abc013809501f2018c0248525005a088c010800f04a60d7a010c0f51ca6008404982fa805b1294133828f0a4a03d4064835f005903261478579039e010c1e1404980c6025407c8039031a1ad47b4804907c20322024c267051e0cec1118ea100920cc40ad85dd0991012604b91070091018e04a80f9055e0a3c06a84a504ce07b4197864d025206440c7852300420d7c03184c90afe171424580c906b6025c1614129804e0d44133852508820b0c1c8829d026903e601c8edd025206340f683bd06dd02561578027094a0a3c1a8826705f20dcc13e8095029a08c409482c2812b064404a40cf894e12cc32c85c502b500ce1a882fb00662a1a057c039019e03e411380fb015e0be408040af81f60c442388133186e0c1405740f9819e0d741d882af004e0444005807501f20f7c5cb4111855e009c1ae83b10b9a12941478ec706a2099c1e78223080a0444198812909920a7c0108373032204d2067c03904ce033c1d883d3081a0baa067c1611bc2089c07d816505ba008c67580cf01161a8c1ed8a0307fa11ac20682bc82cb19740fe83a882c309443a64159851e19dc0c6814111363f5c0dc8a7f0335031615480c50672439c558414987062c8458e8b150552031406683391561051e72c85c8828b12fc26284a9011a2cfa0a1c37d04b60634136820306420cd409a41079cbe1492076c49d01d90386041807f0041014602881d908ea0baa028c25113c601441e089bc80a30a3c33b818d00a2254c0a08085074a3f5c0dc810f0025014612889e302c60bdc1c0822d00a209240a4810704ee031419c4051894a076433b822d01c23f8c11a8331092a3c542d981191692) (q (ReplayFast.packedGroup 6 0xdac233871f0ee202f40c0406f816e2e0c00e801b035201bc044898500e60d0c87d826f12ee076c13d406f809e2d14021c01b0cfa0e041b5821f0b0a1a540008b6901a6034200dcb850086000c00d800300de035c0018129043e2d12037c06f04de2a6a050c2f7014101be05b80eb17062a6c0d48375168a1d7c17b838b015a1c645908de3035601bc23a83e708b602e40558609076e0ee407b406f85ee05a408c404380862e14075810300de0342081c003025203ac3e98b4481d7000c06bc9fb003a00a206acfe703ee169205bc00313f501be00184a50cee076411680d5055e01440c58fe70b4a07dc05a404380062e1400dc01b13f5000e0218b851706000c0768a9a808704e40214065833a09241da807d0412095c1464043808602f40ba81030086000c0c9806f003e11d4124802700ca01cc5d880d70002099c25280b5083e02dc5418b33063a14c436887370dc22d3a05bc36b05ee12040b380b681af010c00f8249050501be0018193018202f4021c0030326007c24e8043212211340379053001d01be24e844d001e01ec6ea810508dd010e00f849d03a20134021809500de0fc406b8001038601ec64683ed186101be00180a31535010e068801f093a010c2208003009a25840518bb107e20e6c4cb4043803e003c00f849d03a200a40a78042800703ac0d3807300060dac17b811e8007000c0758b8316d22d1416f82710bde01bc56641a7820603ac0bac36b02562da208fc11f16d1040e0128b4481d702f40d381b10fbe03ac06b40e783a20204073839b06de110c178800f011a05d206bc1d101020fc411381b3001e040c226844107363a5c06b8b96836701ec1e940eb834e03ac0e183f10676089a0d8c0fb035f02f406841a7966e000e5c2800304ea2d12001c34f182e000c38d836516f9068e0ee82ac8343074404a40058696028c00281cd025d066e0ec809483331b34077418795ee27640878b0c820f109c05a40fd8a6202940c38671020e1b2c36886d50e2a1cdc3c384a3086e382c1d6863d01f900161098004818b0314002414982920012028c051000906261fb8004805f00bc0e54185805e0c9204bc02f012d013e02780048037006c002403180620012004c02f001106061bc8004824700bc09140e7805e039a071c0e3000904d60178134827700bc09d406d80da00120bdc189000905de4fa800482b700bc110415988aa00120aacff10009053e017873080b700bc02d414d805e0d7a0a1c9fd000904fe11d8004827300bc1b4412f8bf60012095c69f0009047e6098004823b205c002411b94c2001208ccb5d0009043e5018004821740dc0024107a20a0012079d075000903c638b800481df114400240eda09e001206bd0210009033601785e8819700bc16b40c981de0012051c0a30009030e0658004817f033400240a7814e0012052c0a5000902d60178524813f121c0024095805e0902040c02f03f101de01781ee80eb00bc194810680df03cc0024055800a2e043bb8a96808300bc23a804080870ff4000403b804a09cc3f6400f856200b403a4005800a24dc007802b04a2252429789470bea00ec48c864103a61e0c39b804311ce450404c88a11275010e007802b04a2252401d8919000a009410b80728077251c007802b04a2252400289370466239c20387830dee09cc487862d0b7d00e6017836c801f003c494402b805e0dda007c005007201cc0078094803f00bc149400f805e003c01c8005094a007c01584df0cae246a015c3cd0b8e0f4c076401f81aa0e0434a84a5000a00e400f83d3076603b200fc02f008619dc2528267070203541eb801f0a4a064401d8e990056046201dc3850662053402a402b805e099c0028937128e2f743b985f90056188200fc02f04ce0e0401c807707ae001406a80430cee129403982f7128e24dc291806f1e2a026c34481190bd608a40408155029a164401d81bb049e007c4824081805e3a74165816a80ef00bc1c080d5008619dc2528267000a062c1b1852500de444408c82291fce15bc84581a3029a0912037c4a50bca056c74c82848087246c007c005007201cc1c0893706ce010c000806f00ee003c0688125013e02043038f1511ce068448c4081805e0ae41c08043000201bc002803900e61294068809f0162076400781250cee0634292857f0852001c04081ed0662192c7654081805e0ae41c08043000201bc0078005007201cc25280d103b219dc0c685250afe1a9c04f83cd09be25d416b8143030217141498411021a35643258080816300bc2528e9d2252138204fc02f0702010c000806f00ee003c002803900e612940688361031a076411085870b020e1c321832f024a19dc18d812b05020df40c08adb04ae0a4c57180859ab202063358d68801f0e04021800100de01dc15c8039010a1224137837f03160d84252867703b2001404085870c8612bc0178525044210a409a8287001e3952042c005007201cc17b88f5025e239c49d855507c902062528489005e09bc0c583610cee07640028221016a3eea03bc02f120a251c002893706ce00e403982f720661c7c3b882e10702010c00084a500de19dc0ec80770572239c0c584890a4a0c341f386310baa02042f2815b0c1d02061b18239222235946be84c90afe11142d2406f86ce01bc4a44077800a24dc4a385f9120a) (ReplayFast.packedGroup 6 0x63c25480bb058a0cac0d1805f00b200f400cc113013a05ba00ac01500320344133801f081a02546758226803303440048163087e3ad400c80ba802b034419d840d003d002600d800506220034004828902c6020c7658383002a075a004c035001100ee17d827301b500d605e801b800a00ec17d4009800a0c4417d818d02c6099c00d8351060a0814879802f0152002425282af01c2009c04980b4805f00cc012c027003d006e00282fb001a00d413a8005070600343088079026e324a00cc411003d00560f6838f08120cea002c0d1002a001419b8695024a018a002c04100c600ac0d783e7000a278c17b801900d2006c08c89fb017e09bc4e74019800a278c00c801b80a2271200cc01505ee007c7ef818d094a06bc002816300320c3478a864b028e045c207826f027a021200cc0151fbe19dc0c68267094a02d40b5803f02a2103c0db8257209100560018a41000600144de82670102000c02086770316099c03184a5016a03441b1801909120bdc06a85a50ade09bc2db8263008e016c0a68d25078e0b440864011849206741da912109e21312002c00500c5003e38d86cd023500160688011000a083c1068100800b004400781d9000a020420683b0800b00140088183001e19dc0ec8163074600bc1e38015097a015c25a864301623f7c03a4015832601540ec80950102026c1128061014a011413783c8800b00440c1800f0cee07640c98163003600541d1802500aa0014134826504c2019c08e806d0eb60a6c04d406d8e4a172c25a80cc80ab03041258f1503890016001800f03b2064c04a800500aa06240304055878e038c3128c4502d233ba012c0030c42011c1e340158566004600783d7004a060c02a8011008a00541068c3102e2322200ac183008a003c0ec8015012a0186343848e808b02940518a94802b005401fc03f0eb500560078163002a089419687da802b003c0ec80950d12192c030401180aa00940c1800f03b20d8400a9111002200fc0fd8061054a09bc15d80450c42065c26b84d90ba501860c1800f0cee07640b1830d065a0b341648e77094a04d201fcb5702be037c3924011801e0d8488881d90326058c106815f01ea0184008822f096a00fc022406186c2444415586450576093200ac183001e0184343814700da08343ed82d104de0d3400a808480db1d6c207833080c3066c0074055882610341058003001e076404a8205004a060c0c9875b16ae1a2434384d90c66032c02282770106052c0898c8d19121de4643404582b6093a012c183001e19dc0ec819300360094209900b041606440478b5709b202d2012c00f0306064c060824b0036091c88886ff1842058c01282e70c9607140f6815f0b22403c16682c9016500960078183032603041258247222200140a9814905de192c0c98163061a0714388401b87ae003a00ac33302560f22007c0d10d2a067434a800f05ee0e2c38d86cd023637a45bc853321e218f4366876f01fe099c1b284c500ee103c20881a5033e3bfc385400f96a200140878b3b02e60342002c0d1169e0bdc05e8b772112046a001c00f000600145a7400f80de003a001c00f01a2006c0028165000600140128b7708420f5400a855501f9009600d8005002a05cc0b2401b802a064c0d4801b008a09240128071000a2ddc0528c9a808b000c0618055196601141f34055808a06a40018005002a064c1ea8b7700e20294647404583a201da00dc00f00da000c0b180c30352313c0638cbe800b003c068805500c2067402280550006006c06181a9000a09c406e839f0c423352030c0550006003c037801b013e35541248b3a80ab0114007806f0036094403080bd16750116001809f001e058c06181a90056011402a806181a2003a02ac249044632cc11384830f21011601580150036003c0c9804116f202440c38003001e00540618555015e04b40d686d906ca010e279818480831a5401540258006030c65f40058036005400182df152a17bc002400f8006003c0a18de30e32305c00a400f801e03ec5a7400f803600a407481d1004a09ac1f8808700f602040d48041001e1adc030836e804b03ec0128695003600a407481d1002a064c021807d20e6019474c81448087006c01483b501d1010600180c3196a070c08240258052006c0d080e88037005400180a5025e042c35f830f0331005600a8043003500560208015005200944f14043802a000c0bd826f1389010600a806f13c609cc00dc0150006030c0d480dd0c4204f465c40158082007400180c30aaa00a4050804f169e006c5448043002a2cea021c003018605dc05386bf02161bd418a830f027d005600a801d0052000c06185550b4a02640ac81310306011200dc04f01ca013c5a78003062e185200ac01d0052013c34a801b00aa010c036806f16a20054039826f151101ce0398002802b000c0d480dd0c42005455d407381e2067459d406f8006030c2aa80a080ab000c5ca8b4f07f2050a021c0030186032200dc695003a00a400180c30aaa1af435f8de31bd2050c0798155035a2d3c5a8830f008a04b47d1817f1675000e00d8003009e27ea00dcb4500e60074037801b0cfa06a402a80431bc20652021c04300ab01cc00e818b00de006c33e8a97005201543e98b770002088c0be407380de006c33e800313ee27144ef85f71942))) (q (q (ReplayFast.packedGroup 4 0x28cc0028003005200744de8a67024218ec1ac8030801b0014003802907e2067434a8065011a0042004c0050051001e07d800584ce001c0048005012e057a003c0d1000e010c004800500420442003c005009e010c002802b04a200240b182af000e034404d80d9073200b401f816a800f000c00380050056094417a8b0d146226cc07682751419001e002802b04a200240b1818d001a0c4400a80171d96007c05e8007004e01241c2816d00320e6424c401981be033a00bc005062203d417d805d02c6005c017815c802f001418880090041005600a804d000a0c4407a82fb00ba00240b180210066057200ac005001a058c1888ecb000e00ea004c01f01a20024208833109e601aa004c003006a034400d80150c6600240028163060a00e4326803d0082005c08a827f058a402c0d1861100310106252826700fe020c0bc80e1008204240f8810680830f3432b8157076100f6093832a807300140b0803581a2006c00a800504ce129401a8083074e00e41288005009e058c00d80d1000a005412a863304ce12940418035074e196c17f83731d961d440fe82d8807303440b1837b00723b2c091401b802a006c21e8139000900d62088ebb04a201da00dc00301a2001400a865d06e618cc004816302c209f432682f91df20ea421f8eb5002e) (ReplayFast.packedGroup 3 0x3e00482b50005003600e80088017000c00580090096001c00f82490265002e001800703a21a5419f4005831a000e00f80050492001c0018009003a29044de8a53001e0052002c007003e12740998009009a0014328813a800b000c0038a41000a00a4001801d00160c3c1898011137a1c6c36680ef002d002e001801d002a26f438d812b14a6006451b800d14be002c5198003003a26f41b287488017000c00a800d14be1c6c366801d137a0d04533832303d629a4096867701f2002c1358bd901cd0066001801d137a04ac00bca53001a297c1118052802b001400180110052007431489bc8023000c189838b05e6)) (q (ReplayFast.packedGroup 1 0x260038a7f0002002444d80028017000400481410005001e00080091fae000a000c007001a002c00780030cba00040458023052a0f6c32980c508d5) (ReplayFast.packedGroup 0 0x9000e00940058001000a004c00580370005))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24332 : (runProg 6 (evenMask 217) (s24332,get4 s24332 0) p24332).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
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
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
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
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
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
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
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
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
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
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6307 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6695 := (m.poolC false [54, 58] [60] 0 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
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
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h16 h44 h60 h63 h64 h72 h80 h84 h88 h103 h106 h108 h120 h124 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s24332 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4187 u63 63) u127 127),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u84 Z1024 84),(R (R Z5182 u63 63) u127 127),(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z1837,Z6388,Z1837,Z1837⟩,Z2768⟩,⟨⟨Z182,(R Z4591 u103 103),Z182,Z182⟩,⟨(R u93 Z1287 93),(R (R Z5453 u63 63) u127 127),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2037,(R (R Z6902 u16 16) u80 80),Z2037,Z2037⟩,(R Z3181 u64 64)⟩,⟨⟨Z462,(R (R Z4809 u72 72) u120 120),Z462,Z462⟩,⟨Z1445,(R (R (R Z5631 u63 63) u103 103) u127 127),Z1445,Z1445⟩,⟨(R u45 Z2300 45),(R (R Z7403 u16 16) u80 80),(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3540⟩,⟨⟨(R Z615 u108 108),(R (R Z5001 u63 63) u127 127),(R Z615 u108 108),(R Z615 u108 108)⟩,⟨Z1606,(R (R Z5833 u103 103) u120 120),Z1606,Z1606⟩,⟨(R u113 Z2512 113),Z7718,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4318,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u93 Z1076 93),Z5229,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u45 Z1873 45),Z6592,(R u45 Z1873 45),(R u45 Z1873 45)⟩,(R (R (R Z2837 u103 103) u120 120) u127 127)⟩,⟨⟨Z259,(R (R Z4636 u103 103) u120 120),Z259,Z259⟩,⟨Z1345,(R Z5499 u120 120),Z1345,Z1345⟩,⟨(R (R (R Z2081 u72 72) u103 103) u120 120),Z6998,(R (R (R Z2081 u72 72) u103 103) u120 120),(R (R (R Z2081 u72 72) u103 103) u120 120)⟩,Z3318⟩,⟨⟨(R u106 Z501 106),(R (R Z4851 u72 72) u103 103),(R u106 Z501 106),(R u106 Z501 106)⟩,⟨(R u93 Z1486 93),(R (R (R Z5686 u63 63) u103 103) u127 127),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2325 109),(R (R Z7438 u16 16) u80 80),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3618⟩,⟨⟨(R Z719 u80 80),Z5045,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5994,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2531 49),Z7770,(R u49 Z2531 49),(R u49 Z2531 49)⟩,(R (R (R Z4046 u63 63) u72 72) u127 127)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4420 u63 63) u127 127),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u88 Z1124 88),(R (R Z5267 u63 63) u127 127),(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨Z1951,(R (R Z6784 u16 16) u80 80),Z1951,Z1951⟩,(R u60 Z2959 60)⟩,⟨⟨(R Z297 u72 72),(R (R (R Z4719 u63 63) u120 120) u127 127),(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1374,Z5553,Z1374,Z1374⟩,⟨(R (R u106 Z2184 106) u108 108),Z7120,(R (R u106 Z2184 106) u108 108),(R (R u106 Z2184 106) u108 108)⟩,Z3395⟩,⟨⟨Z545,(R Z4896 u72 72),Z545,Z545⟩,⟨(R u29 Z1503 29),(R (R Z5728 u103 103) u120 120),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 (R u106 Z2362 106) 109),(R (R Z7456 u16 16) u80 80),(R u109 (R u106 Z2362 106) 109),(R u109 (R u106 Z2362 106) 109)⟩,Z3684⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5096,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u106 Z1756 106),(R (R Z6236 u16 16) u80 80),(R u106 Z1756 106),(R u106 Z1756 106)⟩,(R u49 Z2591 49),Z4099⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4519,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u88 Z1178 88),(R Z5303 u120 120),(R u88 Z1178 88),(R u88 Z1178 88)⟩,⟨Z1976,Z6843,Z1976,Z1976⟩,(R u60 (R u44 Z3055 44) 60)⟩,⟨⟨(R Z352 u103 103),(R Z4755 u72 72),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1411,Z5602,Z1411,Z1411⟩,⟨(R Z2237 u108 108),(R (R Z7200 u16 16) u80 80),(R Z2237 u108 108),(R Z2237 u108 108)⟩,Z3467⟩,⟨⟨Z564,(R Z4958 u103 103),Z564,Z564⟩,⟨(R u93 Z1535 93),(R (R (R Z5785 u63 63) u120 120) u127 127),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨Z2469,(R (R Z7479 u16 16) u80 80),Z2469,Z2469⟩,Z3773⟩,⟨⟨(R u84 Z923 84),Z5142,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1821,(R (R Z6334 u16 16) u80 80),Z1821,Z1821⟩,(R (R Z2675 u120 120) u124 124),Z4154⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4206,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z1030 84),(R (R (R Z5189 u63 63) u120 120) u127 127),(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1848,Z6440,Z1848,Z1848⟩,Z2780⟩,⟨⟨(R u1 Z195 1),Z4604,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1307,(R (R Z5463 u63 63) u127 127),Z1307,Z1307⟩,⟨Z2042,(R (R Z6935 u16 16) u80 80),Z2042,Z2042⟩,Z3197⟩,⟨⟨(R Z483 u42 42),(R Z4815 u72 72),(R Z483 u42 42),(R Z483 u42 42)⟩,⟨(R u84 Z1453 84),(R (R Z5646 u63 63) u127 127),(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨(R u109 Z2313 109),(R (R Z7408 u16 16) u80 80),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3564⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z5011 u63 63) u127 127),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R Z5856 u63 63) u127 127),(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2516 113),Z7724,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3881⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4338 u103 103),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u93 Z1088 93),Z5237,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R Z1920 u103 103),Z6676,(R Z1920 u103 103),(R Z1920 u103 103)⟩,Z2846⟩,⟨⟨Z267,(R (R (R Z4648 u63 63) u103 103) u127 127),Z267,Z267⟩,⟨Z1352,(R (R Z5508 u63 63) u127 127),Z1352,Z1352⟩,⟨(R u109 (R u106 Z2116 106) 109),(R (R Z7053 u16 16) u80 80),(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,Z3331⟩,⟨⟨(R u106 Z505 106),(R (R (R Z4858 u63 63) u72 72) u127 127),(R u106 Z505 106),(R u106 Z505 106)⟩,⟨(R u93 Z1490 93),(R (R Z5701 u63 63) u127 127),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2331 45),(R (R Z7442 u16 16) u80 80),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3633⟩,⟨⟨Z724,(R (R Z5050 u63 63) u127 127),Z724,Z724⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6020,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2551 113),(R Z7786 u64 64),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z4055⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4446,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u88 Z1136 88),Z5275,(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨Z1957,(R (R Z6789 u16 16) u80 80),Z1957,Z1957⟩,Z2990⟩,⟨⟨Z308,(R (R Z4732 u63 63) u127 127),Z308,Z308⟩,⟨Z1389,(R Z5561 u103 103),Z1389,Z1389⟩,⟨(R (R u106 Z2188 106) u108 108),Z7141,(R (R u106 Z2188 106) u108 108),(R (R u106 Z2188 106) u108 108)⟩,Z3433⟩,⟨⟨Z550,(R (R (R Z4903 u63 63) u72 72) u127 127),Z550,Z550⟩,⟨(R u29 Z1507 29),(R Z5743 u120 120),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨Z2382,(R (R (R Z7460 u16 16) u64 64) u80 80),Z2382,Z2382⟩,Z3735⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5109,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1788,(R (R Z6300 u16 16) u80 80),Z1788,Z1788⟩,(R u113 Z2612 113),(R (R Z4117 u63 63) u127 127)⟩⟩,⟨⟨⟨Z141,Z4536,Z141,Z141⟩,⟨(R u88 Z1183 88),(R (R Z5312 u63 63) u127 127),(R u88 Z1183 88),(R u88 Z1183 88)⟩,⟨Z1994,Z6850,Z1994,Z1994⟩,(R u60 (R u44 Z3062 44) 60)⟩,⟨⟨Z366,(R Z4769 u72 72),Z366,Z366⟩,⟨(R u60 Z1417 60),Z5611,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨Z2241,(R (R Z7296 u16 16) u80 80),Z2241,Z2241⟩,Z3496⟩,⟨⟨(R u44 Z574 44),Z4973,(R u44 Z574 44),(R u44 Z574 44)⟩,⟨(R u29 Z1555 29),(R (R (R Z5795 u63 63) u103 103) u127 127),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R (R Z2484 u80 80) u108 108),(R (R Z7483 u16 16) u80 80),(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩,Z3818⟩,⟨⟨Z954,(R Z5157 u103 103),Z954,Z954⟩,⟨Z1825,(R (R Z6341 u16 16) u80 80),Z1825,Z1825⟩,(R u113 Z2719 113),(R Z4159 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4222 u103 103),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z1039 84),Z5213,(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨Z1857,Z6524,Z1857,Z1857⟩,(R Z2784 u120 120)⟩,⟨⟨(R u65 Z232 65),(R (R Z4618 u63 63) u127 127),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1323,Z5476,Z1323,Z1323⟩,⟨Z2046,(R (R Z6940 u16 16) u80 80),Z2046,Z2046⟩,Z3306⟩,⟨⟨Z491,(R Z4827 u72 72),Z491,Z491⟩,⟨(R u29 Z1470 29),Z5658,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2317 109),(R (R Z7415 u16 16) u80 80),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3575⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z5024,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1639,(R (R (R Z5865 u63 63) u120 120) u127 127),Z1639,Z1639⟩,⟨(R u113 Z2521 113),Z7736,(R u113 Z2521 113),(R u113 Z2521 113)⟩,(R (R Z4020 u72 72) u103 103)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4366 u63 63) u127 127),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1113,Z5245,Z1113,Z1113⟩,⟨Z1940,(R (R Z6716 u16 16) u80 80),Z1940,Z1940⟩,(R (R Z2866 u24 24) u64 64)⟩,⟨⟨Z282,(R (R Z4691 u63 63) u127 127),Z282,Z282⟩,⟨Z1356,(R (R Z5531 u63 63) u127 127),Z1356,Z1356⟩,⟨(R u106 Z2170 106),(R (R Z7073 u16 16) u80 80),(R u106 Z2170 106),(R u106 Z2170 106)⟩,Z3341⟩,⟨⟨Z519,(R (R Z4868 u72 72) u103 103),Z519,Z519⟩,⟨(R u93 Z1495 93),(R (R Z5716 u63 63) u127 127),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2338 45),(R (R Z7447 u16 16) u80 80),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3649⟩,⟨⟨(R Z748 u16 16),Z5058,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R Z1736 u42 42),(R (R Z6042 u16 16) u80 80),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u113 Z2556 113),(R Z7807 u64 64),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z4071⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4466 u63 63) u127 127),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1148,Z5283,Z1148,Z1148⟩,⟨Z1967,Z6797,Z1967,Z1967⟩,Z2999⟩,⟨⟨Z320,(R Z4737 u72 72),Z320,Z320⟩,⟨Z1396,(R (R Z5576 u63 63) u127 127),Z1396,Z1396⟩,⟨(R u44 Z2198 44),(R Z7151 u64 64),(R u44 Z2198 44),(R u44 Z2198 44)⟩,Z3455⟩,⟨⟨Z556,Z4919,Z556,Z556⟩,⟨(R u93 Z1527 93),(R (R Z5752 u63 63) u127 127),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2393 45),(R (R Z7465 u16 16) u80 80),(R u45 Z2393 45),(R u45 Z2393 45)⟩,Z3756⟩,⟨⟨Z883,Z5118,Z883,Z883⟩,⟨(R Z1812 u103 103),(R (R Z6312 u16 16) u80 80),(R Z1812 u103 103),(R Z1812 u103 103)⟩,(R u113 Z2617 113),Z4122⟩⟩,⟨⟨⟨Z163,(R (R Z4550 u63 63) u127 127),Z163,Z163⟩,⟨(R u88 Z1229 88),(R (R Z5430 u63 63) u127 127),(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨Z2000,Z6859,Z2000,Z2000⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨(R (R Z379 u16 16) u24 24),(R Z4779 u72 72),(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨Z1425,Z5620,Z1425,Z1425⟩,⟨(R u44 Z2251 44),(R (R Z7303 u16 16) u80 80),(R u44 Z2251 44),(R u44 Z2251 44)⟩,Z3524⟩,⟨⟨(R u44 Z585 44),Z4979,(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R u29 Z1567 29),(R Z5807 u120 120),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2490 49),(R (R (R Z7487 u16 16) u64 64) u80 80),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3829⟩,⟨⟨(R Z960 u20 20),(R (R Z5164 u63 63) u127 127),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u44 Z1829 44),(R (R (R Z6345 u16 16) u64 64) u80 80),(R u44 Z1829 44),(R u44 Z1829 44)⟩,Z2736,Z4168⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4250 u63 63) u127 127),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u29 Z1051 29),(R Z5218 u120 120),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨(R Z1868 u108 108),Z6546,(R Z1868 u108 108),(R Z1868 u108 108)⟩,(R Z2813 u63 63)⟩,⟨⟨Z247,(R Z4627 u103 103),Z247,Z247⟩,⟨Z1330,(R Z5486 u103 103),Z1330,Z1330⟩,⟨Z2050,(R (R Z6944 u16 16) u80 80),Z2050,Z2050⟩,(R (R Z3314 u120 120) u127 127)⟩,⟨⟨Z497,(R (R (R Z4837 u63 63) u72 72) u127 127),Z497,Z497⟩,⟨(R u29 Z1477 29),(R (R Z5671 u63 63) u127 127),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2321 109),(R (R Z7421 u16 16) u80 80),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3614⟩,⟨⟨(R Z694 u16 16),(R (R Z5032 u103 103) u120 120),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u88 Z1650 88),(R (R Z5972 u16 16) u80 80),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u49 Z2526 49),Z7744,(R u49 Z2526 49),(R u49 Z2526 49)⟩,(R (R Z4035 u72 72) u120 120)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4378,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1118 u24 24),Z5259,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1947,(R Z6778 u64 64),Z1947,Z1947⟩,(R u113 Z2939 113)⟩,⟨⟨Z293,(R (R Z4707 u63 63) u127 127),Z293,Z293⟩,⟨Z1360,Z5537,Z1360,Z1360⟩,⟨(R u106 Z2180 106),(R (R Z7078 u16 16) u80 80),(R u106 Z2180 106),(R u106 Z2180 106)⟩,Z3359⟩,⟨⟨Z541,(R (R (R Z4879 u72 72) u103 103) u120 120),Z541,Z541⟩,⟨(R u93 Z1499 93),Z5723,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2358 109),(R (R Z7451 u16 16) u80 80),(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3677⟩,⟨⟨(R Z772 u80 80),Z5068,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1751,(R (R Z6112 u16 16) u80 80),Z1751,Z1751⟩,⟨(R u49 Z2579 49),(R Z7841 u64 64),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z4087⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4510 u63 63) u127 127),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1171 u24 24),(R (R Z5288 u103 103) u120 120),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z1972,(R Z6838 u64 64),Z1972,Z1972⟩,(R (R Z3046 u124 124) u127 127)⟩,⟨⟨(R (R Z348 u72 72) u103 103),(R (R Z4747 u72 72) u120 120),(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨Z1407,Z5587,Z1407,Z1407⟩,⟨Z2231,(R Z7187 u64 64),Z2231,Z2231⟩,Z3462⟩,⟨⟨Z560,Z4931,Z560,Z560⟩,⟨(R u93 Z1531 93),(R (R (R Z5767 u63 63) u103 103) u127 127),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2412 109),(R (R Z7475 u16 16) u80 80),(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3762⟩,⟨⟨(R Z907 u20 20),(R (R Z5126 u63 63) u127 127),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R Z1817 u103 103),(R (R Z6326 u16 16) u80 80),(R Z1817 u103 103),(R Z1817 u103 103)⟩,(R u60 Z2645 60),Z4142⟩⟩,⟨⟨⟨(R Z167 u20 20),(R Z4574 u120 120),(R Z167 u20 20),(R Z167 u20 20)⟩,⟨Z1254,(R Z5439 u120 120),Z1254,Z1254⟩,⟨Z2033,(R Z6873 u64 64),Z2033,Z2033⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R u65 Z441 65),(R Z4800 u72 72),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1440,(R Z5626 u103 103),Z1440,Z1440⟩,⟨(R u60 (R u44 Z2261 44) 60),(R (R Z7398 u16 16) u80 80),(R u60 (R u44 Z2261 44) 60),(R u60 (R u44 Z2261 44) 60)⟩,Z3533⟩,⟨⟨Z599,Z4989,Z599,Z599⟩,⟨(R u93 Z1590 93),(R (R Z5816 u63 63) u127 127),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2508 113),Z7689,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3866⟩,⟨⟨(R u88 (R u84 Z1016 84) 88),(R Z5170 u103 103),(R u88 (R u84 Z1016 84) 88),(R u88 (R u84 Z1016 84) 88)⟩,⟨(R u44 Z1833 44),Z6360,(R u44 Z1833 44),(R u44 Z1833 44)⟩,Z2750,(R Z4176 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4188 u63 63) u127 127),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u88 (R u84 Z1026 84) 88),(R Z5183 u120 120),(R u88 (R u84 Z1026 84) 88),(R u88 (R u84 Z1026 84) 88)⟩,⟨(R u44 Z1838 44),Z6392,(R u44 Z1838 44),(R u44 Z1838 44)⟩,Z2769⟩,⟨⟨(R u84 Z183 84),(R Z4592 u103 103),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u93 Z1292 93),(R Z5456 u103 103),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2038,Z6912,Z2038,Z2038⟩,(R Z3182 u64 64)⟩,⟨⟨Z465,(R Z4811 u72 72),Z465,Z465⟩,⟨(R u84 Z1447 84),(R Z5639 u120 120),(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨(R u45 Z2303 45),(R (R Z7405 u16 16) u80 80),(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3542⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z5003,(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨(R (R Z1627 u16 16) u24 24),(R (R (R (R Z5834 u63 63) u103 103) u120 120) u127 127),(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u113 Z2513 113),Z7720,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3877⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4322,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u93 Z1077 93),Z5230,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u109 Z1905 109),Z6664,(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R (R (R Z2838 u103 103) u120 120) u127 127)⟩,⟨⟨Z261,(R Z4644 u103 103),Z261,Z261⟩,⟨Z1346,Z5501,Z1346,Z1346⟩,⟨Z2083,Z7011,Z2083,Z2083⟩,Z3323⟩,⟨⟨Z502,(R Z4854 u72 72),Z502,Z502⟩,⟨(R u93 Z1487 93),(R (R Z5697 u63 63) u127 127),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2326 109),(R (R Z7439 u16 16) u80 80),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3619⟩,⟨⟨(R Z720 u80 80),(R (R Z5046 u63 63) u127 127),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5996,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2532 49),Z7773,(R u49 Z2532 49),(R u49 Z2532 49)⟩,(R (R (R Z4047 u63 63) u72 72) u127 127)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4426,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u88 Z1125 88),(R Z5269 u103 103),(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨Z1953,(R (R Z6785 u16 16) u80 80),Z1953,Z1953⟩,(R u106 Z2978 106)⟩,⟨⟨(R Z299 u72 72),(R (R (R Z4720 u63 63) u120 120) u127 127),(R Z299 u72 72),(R Z299 u72 72)⟩,⟨Z1380,(R Z5555 u120 120),Z1380,Z1380⟩,⟨(R (R u106 Z2185 106) u108 108),Z7129,(R (R u106 Z2185 106) u108 108),(R (R u106 Z2185 106) u108 108)⟩,Z3397⟩,⟨⟨Z546,(R (R (R Z4897 u63 63) u72 72) u127 127),Z546,Z546⟩,⟨(R u29 Z1504 29),(R Z5730 u103 103),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2363 109),(R (R Z7457 u16 16) u80 80),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3686⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5100,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1761,(R (R Z6294 u16 16) u80 80),Z1761,Z1761⟩,(R u113 Z2602 113),Z4104⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4522 u103 103),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u88 Z1180 88),(R (R Z5306 u63 63) u127 127),(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨Z1983,Z6845,Z1983,Z1983⟩,(R u60 Z3056 60)⟩,⟨⟨Z354,(R Z4757 u72 72),Z354,Z354⟩,⟨Z1413,Z5606,Z1413,Z1413⟩,⟨(R Z2238 u108 108),(R (R (R Z7201 u16 16) u64 64) u80 80),(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3488⟩,⟨⟨Z565,Z4960,Z565,Z565⟩,⟨(R u93 Z1536 93),(R (R Z5788 u63 63) u127 127),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨Z2475,(R (R Z7480 u16 16) u80 80),Z2475,Z2475⟩,Z3793⟩,⟨⟨Z926,(R (R Z5147 u63 63) u127 127),Z926,Z926⟩,⟨Z1822,(R (R Z6336 u16 16) u80 80),Z1822,Z1822⟩,(R u113 Z2708 113),Z4155⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4210,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u88 (R u84 Z1032 84) 88),(R (R Z5192 u63 63) u127 127),(R u88 (R u84 Z1032 84) 88),(R u88 (R u84 Z1032 84) 88)⟩,⟨Z1850,Z6444,Z1850,Z1850⟩,(R Z2781 u120 120)⟩,⟨⟨(R u65 Z221 65),(R Z4607 u120 120),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1315,(R (R Z5472 u63 63) u127 127),Z1315,Z1315⟩,⟨Z2043,(R (R Z6936 u16 16) u80 80),Z2043,Z2043⟩,Z3207⟩,⟨⟨Z486,(R (R Z4818 u72 72) u103 103),Z486,Z486⟩,⟨(R u84 Z1456 84),(R Z5648 u120 120),(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨(R u109 Z2314 109),(R (R Z7409 u16 16) u80 80),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3566⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z5020 u63 63) u127 127),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z5859 u63 63) u120 120) u127 127),(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2517 113),Z7730,(R u113 Z2517 113),(R u113 Z2517 113)⟩,(R Z4014 u72 72)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4350,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1091,(R Z5239 u103 103),Z1091,Z1091⟩,⟨Z1924,Z6695,Z1924,Z1924⟩,Z2852⟩,⟨⟨Z270,(R Z4678 u120 120),Z270,Z270⟩,⟨Z1353,(R (R Z5520 u63 63) u127 127),Z1353,Z1353⟩,⟨(R u109 Z2121 109),Z7060,(R u109 Z2121 109),(R u109 Z2121 109)⟩,Z3335⟩,⟨⟨Z506,(R (R Z4860 u72 72) u103 103),Z506,Z506⟩,⟨(R u93 Z1492 93),(R (R (R Z5704 u63 63) u120 120) u127 127),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2332 45),(R (R (R Z7443 u16 16) u64 64) u80 80),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3639⟩,⟨⟨(R Z745 u16 16),(R Z5052 u120 120),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6024,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2552 113),Z7787,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z4062⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4452,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u88 Z1137 88),(R (R Z5276 u63 63) u127 127),(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨Z1962,(R (R Z6790 u16 16) u80 80),Z1962,Z1962⟩,(R u106 Z2991 106)⟩,⟨⟨Z309,(R Z4733 u72 72),Z309,Z309⟩,⟨Z1390,(R (R Z5562 u103 103) u120 120),Z1390,Z1390⟩,⟨Z2189,Z7146,Z2189,Z2189⟩,Z3451⟩,⟨⟨Z551,Z4906,Z551,Z551⟩,⟨(R u29 Z1508 29),Z5745,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2383 45),(R (R Z7462 u16 16) u80 80),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3738⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5110,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1789,(R (R Z6307 u16 16) u80 80),Z1789,Z1789⟩,(R u113 Z2613 113),(R (R Z4118 u63 63) u127 127)⟩⟩,⟨⟨⟨Z152,(R Z4538 u120 120),Z152,Z152⟩,⟨(R u88 Z1184 88),Z5419,(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨Z1996,Z6853,Z1996,Z1996⟩,(R u60 (R u44 Z3066 44) 60)⟩,⟨⟨(R (R Z374 u16 16) u24 24),(R Z4773 u72 72),(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨Z1419,(R (R Z5616 u63 63) u127 127),Z1419,Z1419⟩,⟨(R u60 (R u44 Z2248 44) 60),(R (R Z7298 u16 16) u80 80),(R u60 (R u44 Z2248 44) 60),(R u60 (R u44 Z2248 44) 60)⟩,Z3498⟩,⟨⟨(R u44 Z575 44),Z4974,(R u44 Z575 44),(R u44 Z575 44)⟩,⟨(R u29 Z1556 29),Z5802,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R Z2485 u80 80),(R (R Z7484 u16 16) u80 80),(R Z2485 u80 80),(R Z2485 u80 80)⟩,Z3823⟩,⟨⟨(R Z957 u20 20),Z5159,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R u44 Z1826 44),(R (R Z6342 u16 16) u80 80),(R u44 Z1826 44),(R u44 Z1826 44)⟩,(R u113 Z2726 113),(R Z4160 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4224 u103 103),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1042,(R Z5214 u103 103),Z1042,Z1042⟩,⟨Z1863,Z6528,Z1863,Z1863⟩,(R Z2786 u120 120)⟩,⟨⟨(R u65 Z233 65),(R (R Z4619 u63 63) u127 127),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1327,(R Z5477 u120 120),Z1327,Z1327⟩,⟨Z2047,(R (R Z6941 u16 16) u80 80),Z2047,Z2047⟩,(R (R (R Z3311 u120 120) u124 124) u127 127)⟩,⟨⟨(R u106 Z492 106),(R Z4828 u72 72),(R u106 Z492 106),(R u106 Z492 106)⟩,⟨(R u29 Z1473 29),Z5661,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2318 109),(R (R Z7417 u16 16) u80 80),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3589⟩,⟨⟨Z671,(R Z5025 u120 120),Z671,Z671⟩,⟨(R u88 Z1641 88),(R (R Z5868 u63 63) u127 127),(R u88 Z1641 88),(R u88 Z1641 88)⟩,⟨Z2522,Z7738,Z2522,Z2522⟩,(R Z4027 u72 72)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4368 u63 63) u127 127),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1114,(R (R Z5246 u63 63) u127 127),Z1114,Z1114⟩,⟨Z1943,(R (R Z6749 u16 16) u80 80),Z1943,Z1943⟩,(R u113 Z2921 113)⟩,⟨⟨Z290,(R (R Z4692 u63 63) u127 127),Z290,Z290⟩,⟨Z1357,Z5532,Z1357,Z1357⟩,⟨(R u106 Z2171 106),(R (R Z7074 u16 16) u80 80),(R u106 Z2171 106),(R u106 Z2171 106)⟩,Z3351⟩,⟨⟨Z522,(R (R Z4872 u72 72) u120 120),Z522,Z522⟩,⟨(R u93 Z1496 93),(R Z5717 u103 103),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2339 45),(R (R Z7448 u16 16) u80 80),(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3671⟩,⟨⟨Z750,Z5060,Z750,Z750⟩,⟨(R Z1737 u42 42),(R (R Z6044 u16 16) u80 80),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u113 Z2557 113),(R Z7817 u64 64),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z4074⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z4467 u63 63) u127 127),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1160,(R (R Z5284 u63 63) u127 127),Z1160,Z1160⟩,⟨Z1968,Z6810,Z1968,Z1968⟩,(R u60 Z3009 60)⟩,⟨⟨Z340,(R Z4739 u72 72),Z340,Z340⟩,⟨Z1400,(R (R Z5580 u63 63) u127 127),Z1400,Z1400⟩,⟨(R u44 Z2199 44),(R Z7166 u64 64),(R u44 Z2199 44),(R u44 Z2199 44)⟩,Z3456⟩,⟨⟨Z557,(R (R Z4920 u63 63) u127 127),Z557,Z557⟩,⟨(R u93 Z1528 93),Z5756,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2395 45),(R (R Z7466 u16 16) u80 80),(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3758⟩,⟨⟨Z901,(R Z5119 u103 103),Z901,Z901⟩,⟨(R Z1813 u103 103),(R (R Z6314 u16 16) u80 80),(R Z1813 u103 103),(R Z1813 u103 103)⟩,Z2626,Z4130⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z4551 u63 63) u127 127),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u88 (R u84 Z1232 84) 88),Z5432,(R u88 (R u84 Z1232 84) 88),(R u88 (R u84 Z1232 84) 88)⟩,⟨Z2001,Z6860,Z2001,Z2001⟩,(R u45 (R u29 Z3124 29) 45)⟩,⟨⟨(R u1 Z408 1),(R (R Z4780 u72 72) u120 120),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u60 Z1426 60),(R Z5621 u120 120),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u60 (R u44 Z2252 44) 60),(R (R Z7305 u16 16) u80 80),(R u60 (R u44 Z2252 44) 60),(R u60 (R u44 Z2252 44) 60)⟩,Z3527⟩,⟨⟨(R Z586 u16 16),Z4980,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u93 Z1580 93),Z5809,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2505 49),(R (R (R Z7488 u16 16) u64 64) u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3830⟩,⟨⟨(R u84 Z967 84),(R Z5166 u103 103),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1830,(R (R (R Z6346 u16 16) u64 64) u80 80),Z1830,Z1830⟩,Z2745,Z4170⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z4251 u63 63) u127 127),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u29 Z1056 29),Z5220,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R Z1869 u108 108),Z6548,(R Z1869 u108 108),(R Z1869 u108 108)⟩,(R (R (R Z2834 u103 103) u120 120) u127 127)⟩,⟨⟨Z249,(R Z4628 u103 103),Z249,Z249⟩,⟨Z1336,(R (R (R Z5487 u63 63) u103 103) u127 127),Z1336,Z1336⟩,⟨Z2067,(R (R (R Z6945 u16 16) u64 64) u80 80),Z2067,Z2067⟩,(R (R (R Z3315 u120 120) u124 124) u127 127)⟩,⟨⟨(R u106 Z498 106),(R (R (R Z4848 u63 63) u72 72) u127 127),(R u106 Z498 106),(R u106 Z498 106)⟩,⟨(R u29 Z1483 29),Z5675,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2322 109),(R (R (R Z7422 u16 16) u64 64) u80 80),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3615⟩,⟨⟨(R Z695 u16 16),(R Z5034 u103 103),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R Z1655 u80 80),Z5980,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u49 Z2528 49),Z7745,(R u49 Z2528 49),(R u49 Z2528 49)⟩,(R (R Z4036 u72 72) u120 120)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4386,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1119 u24 24),(R Z5260 u103 103),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1948,(R (R Z6779 u16 16) u80 80),Z1948,Z1948⟩,Z2942⟩,⟨⟨(R Z294 u72 72),(R (R Z4708 u63 63) u127 127),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1365,(R (R Z5541 u63 63) u127 127),Z1365,Z1365⟩,⟨(R u106 Z2181 106),(R (R Z7079 u16 16) u80 80),(R u106 Z2181 106),(R u106 Z2181 106)⟩,Z3372⟩,⟨⟨Z542,(R (R (R (R Z4882 u63 63) u72 72) u103 103) u127 127),Z542,Z542⟩,⟨Z1500,(R (R Z5724 u63 63) u127 127),Z1500,Z1500⟩,⟨(R u109 Z2359 109),(R (R (R Z7452 u16 16) u64 64) u80 80),(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3679⟩,⟨⟨(R Z773 u80 80),(R Z5069 u120 120),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u106 Z1752 106),Z6116,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u49 Z2588 49),(R Z7842 u64 64),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z4088⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4511 u63 63) u127 127),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1172 u24 24),(R (R (R Z5291 u63 63) u103 103) u127 127),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1973,Z6839,Z1973,Z1973⟩,(R (R Z3047 u124 124) u127 127)⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R (R (R Z4750 u63 63) u72 72) u127 127),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1408,Z5588,Z1408,Z1408⟩,⟨Z2232,(R (R Z7191 u16 16) u80 80),Z2232,Z2232⟩,Z3463⟩,⟨⟨Z561,Z4935,Z561,Z561⟩,⟨(R u93 Z1532 93),(R (R Z5778 u63 63) u127 127),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2421 109),(R (R Z7476 u16 16) u80 80),(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3763⟩,⟨⟨Z908,Z5133,Z908,Z908⟩,⟨Z1818,(R (R Z6328 u16 16) u80 80),Z1818,Z1818⟩,(R Z2651 u20 20),Z4146⟩⟩,⟨⟨⟨(R u84 Z175 84),Z4582,(R u84 Z175 84),(R u84 Z175 84)⟩,⟨(R u29 Z1255 29),Z5441,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2034,Z6874,Z2034,Z2034⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R u65 Z446 65),(R Z4804 u72 72),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u84 Z1441 84),(R Z5627 u103 103),(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u60 (R u44 Z2262 44) 60),(R (R Z7400 u16 16) u80 80),(R u60 (R u44 Z2262 44) 60),(R u60 (R u44 Z2262 44) 60)⟩,Z3534⟩,⟨⟨(R Z612 u80 80),(R (R Z4990 u63 63) u127 127),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u93 Z1591 93),(R Z5823 u103 103),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2509 113),Z7706,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3868⟩,⟨⟨(R u88 (R u84 Z1020 84) 88),(R (R (R Z5171 u63 63) u103 103) u127 127),(R u88 (R u84 Z1020 84) 88),(R u88 (R u84 Z1020 84) 88)⟩,⟨Z1834,Z6364,Z1834,Z1834⟩,Z2752,Z4182⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4194,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u88 (R u84 Z1027 84) 88),Z5185,(R u88 (R u84 Z1027 84) 88),(R u88 (R u84 Z1027 84) 88)⟩,⟨Z1845,Z6396,Z1845,Z1845⟩,Z2777⟩,⟨⟨(R u84 Z187 84),Z4600,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u93 Z1293 93),Z5458,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2039,(R (R Z6932 u16 16) u80 80),Z2039,Z2039⟩,Z3183⟩,⟨⟨Z471,(R (R (R Z4812 u63 63) u72 72) u127 127),Z471,Z471⟩,⟨(R u84 Z1450 84),(R (R Z5642 u63 63) u127 127),(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u45 Z2304 45),(R (R Z7406 u16 16) u80 80),(R u45 Z2304 45),(R u45 Z2304 45)⟩,Z3543⟩,⟨⟨(R (R Z617 u80 80) u108 108),(R Z5004 u103 103),(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨(R (R Z1628 u24 24) u64 64),(R (R (R Z5837 u63 63) u103 103) u127 127),(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u113 Z2514 113),Z7721,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3878⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4326,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u93 Z1082 93),(R Z5231 u120 120),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u109 Z1906 109),Z6668,(R u109 Z1906 109),(R u109 Z1906 109)⟩,Z2841⟩,⟨⟨Z262,(R (R (R Z4646 u63 63) u103 103) u127 127),Z262,Z262⟩,⟨Z1348,(R (R Z5502 u63 63) u127 127),Z1348,Z1348⟩,⟨(R u109 (R u106 Z2110 106) 109),(R Z7030 u64 64),(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,Z3325⟩,⟨⟨(R u106 Z503 106),(R (R Z4855 u72 72) u120 120),(R u106 Z503 106),(R u106 Z503 106)⟩,⟨(R u93 Z1488 93),(R Z5698 u120 120),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2328 109),(R (R Z7440 u16 16) u80 80),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3620⟩,⟨⟨(R Z721 u80 80),(R Z5047 u120 120),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6006,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2549 113),(R Z7775 u64 64),(R u113 Z2549 113),(R u113 Z2549 113)⟩,(R (R (R Z4048 u63 63) u72 72) u127 127)⟩⟩,⟨⟨⟨Z88,Z4430,Z88,Z88⟩,⟨(R u88 Z1132 88),Z5271,(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨Z1954,(R (R Z6787 u16 16) u80 80),Z1954,Z1954⟩,Z2979⟩,⟨⟨Z300,(R (R Z4730 u63 63) u127 127),Z300,Z300⟩,⟨Z1381,(R (R Z5558 u63 63) u127 127),Z1381,Z1381⟩,⟨(R (R u106 Z2186 106) u108 108),Z7137,(R (R u106 Z2186 106) u108 108),(R (R u106 Z2186 106) u108 108)⟩,Z3399⟩,⟨⟨Z547,(R (R Z4899 u72 72) u120 120),Z547,Z547⟩,⟨(R u29 Z1505 29),(R (R (R Z5731 u63 63) u103 103) u127 127),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2364 109),(R (R Z7458 u16 16) u80 80),(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3688⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z5101 u63 63) u127 127),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1765,(R (R Z6296 u16 16) u80 80),Z1765,Z1765⟩,(R u113 Z2603 113),(R Z4106 u120 120)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4530,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u88 Z1181 88),(R Z5308 u120 120),(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨Z1984,(R Z6847 u64 64),Z1984,Z1984⟩,(R u60 (R u44 Z3060 44) 60)⟩,⟨⟨Z357,(R Z4758 u72 72),Z357,Z357⟩,⟨Z1414,(R (R Z5607 u63 63) u127 127),Z1414,Z1414⟩,⟨(R Z2239 u108 108),(R Z7247 u64 64),(R Z2239 u108 108),(R Z2239 u108 108)⟩,Z3489⟩,⟨⟨Z568,(R Z4962 u120 120),Z568,Z568⟩,⟨Z1553,(R Z5791 u103 103),Z1553,Z1553⟩,⟨(R Z2482 u108 108),(R (R Z7481 u16 16) u80 80),(R Z2482 u108 108),(R Z2482 u108 108)⟩,Z3794⟩,⟨⟨Z934,Z5155,Z934,Z934⟩,⟨(R u44 Z1823 44),(R (R Z6338 u16 16) u80 80),(R u44 Z1823 44),(R u44 Z1823 44)⟩,(R u113 Z2713 113),Z4156⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4218,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u88 (R u84 Z1033 84) 88),Z5209,(R u88 (R u84 Z1033 84) 88),(R u88 (R u84 Z1033 84) 88)⟩,⟨Z1851,Z6512,Z1851,Z1851⟩,(R Z2782 u120 120)⟩,⟨⟨(R u65 Z226 65),(R Z4608 u120 120),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1321,(R Z5473 u103 103),Z1321,Z1321⟩,⟨Z2044,(R (R Z6937 u16 16) u80 80),Z2044,Z2044⟩,Z3208⟩,⟨⟨Z488,(R Z4824 u72 72),Z488,Z488⟩,⟨(R Z1462 u124 124),(R (R (R Z5649 u63 63) u120 120) u127 127),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u109 Z2315 109),(R (R (R Z7410 u16 16) u64 64) u80 80),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3572⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z5021 u103 103),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R Z5862 u63 63) u127 127),(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2518 113),Z7733,(R u113 Z2518 113),(R u113 Z2518 113)⟩,(R Z4015 u72 72)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4354 u120 120),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1095,Z5242,Z1095,Z1095⟩,⟨Z1936,Z6696,Z1936,Z1936⟩,(R (R Z2864 u24 24) u64 64)⟩,⟨⟨Z272,Z4688,Z272,Z272⟩,⟨Z1354,Z5526,Z1354,Z1354⟩,⟨(R u109 Z2122 109),(R (R Z7068 u16 16) u80 80),(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z3337⟩,⟨⟨Z512,(R (R Z4864 u72 72) u120 120),Z512,Z512⟩,⟨(R u93 Z1493 93),(R (R Z5707 u63 63) u127 127),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2333 45),(R (R Z7444 u16 16) u80 80),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3641⟩,⟨⟨(R Z746 u16 16),(R (R (R Z5053 u63 63) u120 120) u127 127),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1712,(R Z6026 u64 64),Z1712,Z1712⟩,⟨(R u113 Z2553 113),(R Z7796 u64 64),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z4063⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4454 u120 120),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1141,(R Z5277 u103 103),Z1141,Z1141⟩,⟨Z1963,(R (R Z6791 u16 16) u80 80),Z1963,Z1963⟩,(R u106 Z2992 106)⟩,⟨⟨Z310,(R Z4734 u72 72),Z310,Z310⟩,⟨Z1392,(R (R (R Z5565 u63 63) u103 103) u127 127),Z1392,Z1392⟩,⟨(R u44 Z2191 44),Z7147,(R u44 Z2191 44),(R u44 Z2191 44)⟩,Z3452⟩,⟨⟨Z554,Z4907,Z554,Z554⟩,⟨(R u29 Z1509 29),(R (R Z5746 u63 63) u127 127),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2384 45),(R (R Z7463 u16 16) u80 80),(R u45 Z2384 45),(R u45 Z2384 45)⟩,Z3739⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5111 u120 120),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1799,(R (R Z6308 u16 16) u80 80),Z1799,Z1799⟩,(R u113 Z2615 113),(R (R Z4119 u63 63) u127 127)⟩⟩,⟨⟨⟨Z159,(R Z4539 u120 120),Z159,Z159⟩,⟨Z1200,Z5420,Z1200,Z1200⟩,⟨Z1998,(R Z6855 u64 64),Z1998,Z1998⟩,(R u60 (R u44 Z3068 44) 60)⟩,⟨⟨(R (R Z377 u16 16) u24 24),(R Z4775 u72 72),(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨(R u60 Z1420 60),(R Z5617 u103 103),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u44 Z2249 44),(R (R Z7299 u16 16) u80 80),(R u44 Z2249 44),(R u44 Z2249 44)⟩,Z3500⟩,⟨⟨(R u44 Z580 44),Z4977,(R u44 Z580 44),(R u44 Z580 44)⟩,⟨(R u29 Z1564 29),(R Z5803 u120 120),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R (R Z2486 u80 80) u108 108),(R (R (R Z7485 u16 16) u64 64) u80 80),(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩,Z3826⟩,⟨⟨(R Z958 u20 20),(R Z5161 u120 120),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R u44 Z1827 44),(R (R Z6343 u16 16) u80 80),(R u44 Z1827 44),(R u44 Z1827 44)⟩,Z2731,Z4165⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4238 u120 120),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u29 Z1044 29),Z5216,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z1865 u108 108),Z6534,(R Z1865 u108 108),(R Z1865 u108 108)⟩,Z2787⟩,⟨⟨(R u65 Z239 65),(R (R Z4620 u63 63) u127 127),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1328,(R (R Z5480 u63 63) u127 127),Z1328,Z1328⟩,⟨Z2048,(R (R Z6942 u16 16) u80 80),Z2048,Z2048⟩,(R (R (R Z3312 u120 120) u124 124) u127 127)⟩,⟨⟨(R u106 Z495 106),(R Z4829 u72 72),(R u106 Z495 106),(R u106 Z495 106)⟩,⟨(R u29 Z1474 29),(R (R Z5662 u63 63) u127 127),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2319 109),(R (R Z7418 u16 16) u80 80),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3591⟩,⟨⟨(R Z692 u16 16),(R (R Z5028 u63 63) u127 127),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u88 Z1643 88),(R (R (R Z5871 u63 63) u120 120) u127 127),(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R u49 Z2523 49),(R Z7740 u64 64),(R u49 Z2523 49),(R u49 Z2523 49)⟩,(R Z4030 u72 72)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4370,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1116 u24 24),Z5253,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1945,(R Z6763 u64 64),Z1945,Z1945⟩,(R u113 Z2928 113)⟩,⟨⟨Z291,(R (R Z4705 u63 63) u127 127),Z291,Z291⟩,⟨Z1358,Z5533,Z1358,Z1358⟩,⟨(R u106 Z2172 106),(R (R Z7076 u16 16) u80 80),(R u106 Z2172 106),(R u106 Z2172 106)⟩,Z3352⟩,⟨⟨Z531,(R Z4874 u72 72),Z531,Z531⟩,⟨(R u93 Z1497 93),Z5719,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 (R u106 Z2356 106) 109),(R (R Z7449 u16 16) u80 80),(R u109 (R u106 Z2356 106) 109),(R u109 (R u106 Z2356 106) 109)⟩,Z3672⟩,⟨⟨Z768,Z5064,Z768,Z768⟩,⟨(R u106 Z1749 106),Z6084,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u113 Z2558 113),Z7833,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z4083⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4474,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1167,(R Z5286 u103 103),Z1167,Z1167⟩,⟨Z1969,Z6830,Z1969,Z1969⟩,Z3041⟩,⟨⟨Z343,(R Z4741 u72 72),Z343,Z343⟩,⟨Z1402,(R (R (R Z5583 u63 63) u120 120) u127 127),Z1402,Z1402⟩,⟨Z2229,(R Z7169 u64 64),Z2229,Z2229⟩,Z3458⟩,⟨⟨Z558,Z4922,Z558,Z558⟩,⟨(R u93 Z1529 93),(R Z5762 u103 103),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u45 Z2397 45),(R (R (R Z7467 u16 16) u64 64) u80 80),(R u45 Z2397 45),(R u45 Z2397 45)⟩,Z3759⟩,⟨⟨(R Z904 u20 20),Z5121,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R Z1814 u103 103),(R (R Z6316 u16 16) u80 80),(R Z1814 u103 103),(R Z1814 u103 103)⟩,Z2628,Z4134⟩⟩,⟨⟨⟨(R Z165 u20 20),(R (R Z4552 u63 63) u127 127),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u88 (R u84 Z1238 84) 88),Z5434,(R u88 (R u84 Z1238 84) 88),(R u88 (R u84 Z1238 84) 88)⟩,⟨Z2030,(R Z6862 u64 64),Z2030,Z2030⟩,(R u45 (R u29 Z3125 29) 45)⟩,⟨⟨(R u65 Z434 65),(R (R (R Z4783 u63 63) u72 72) u127 127),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u60 Z1429 60),Z5623,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u60 (R u44 Z2259 44) 60),(R (R (R Z7306 u16 16) u64 64) u80 80),(R u60 (R u44 Z2259 44) 60),(R u60 (R u44 Z2259 44) 60)⟩,Z3528⟩,⟨⟨Z593,Z4981,Z593,Z593⟩,⟨(R u93 Z1581 93),(R (R Z5810 u63 63) u127 127),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2506 113),Z7557,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3832⟩,⟨⟨Z979,(R Z5167 u103 103),Z979,Z979⟩,⟨Z1831,(R (R (R Z6348 u16 16) u64 64) u80 80),Z1831,Z1831⟩,Z2748,(R Z4174 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4252 u63 63) u127 127),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1065,(R (R Z5221 u63 63) u127 127),Z1065,Z1065⟩,⟨(R Z1870 u108 108),Z6578,(R Z1870 u108 108),(R Z1870 u108 108)⟩,(R (R Z2835 u120 120) u127 127)⟩,⟨⟨Z250,(R (R Z4634 u103 103) u120 120),Z250,Z250⟩,⟨Z1337,Z5494,Z1337,Z1337⟩,⟨(R (R (R Z2079 u72 72) u103 103) u120 120),Z6984,(R (R (R Z2079 u72 72) u103 103) u120 120),(R (R (R Z2079 u72 72) u103 103) u120 120)⟩,(R (R Z3316 u120 120) u124 124)⟩,⟨⟨Z499,(R Z4849 u72 72),Z499,Z499⟩,⟨(R u93 Z1484 93),(R (R Z5679 u63 63) u127 127),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2323 109),(R (R Z7435 u16 16) u80 80),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3616⟩,⟨⟨Z714,(R (R (R Z5035 u63 63) u103 103) u127 127),Z714,Z714⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5988,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2529 49),Z7754,(R u49 Z2529 49),(R u49 Z2529 49)⟩,(R Z4043 u72 72)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4418 u63 63) u127 127),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1121 u24 24),Z5263,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1949,(R (R Z6782 u16 16) u80 80),Z1949,Z1949⟩,Z2946⟩,⟨⟨(R Z295 u72 72),(R Z4715 u120 120),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1368,(R Z5547 u120 120),Z1368,Z1368⟩,⟨(R u106 Z2182 106),(R (R Z7080 u16 16) u80 80),(R u106 Z2182 106),(R u106 Z2182 106)⟩,Z3392⟩,⟨⟨Z543,(R (R (R Z4893 u63 63) u72 72) u127 127),Z543,Z543⟩,⟨(R u29 Z1501 29),(R Z5726 u103 103),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 (R u106 Z2360 106) 109),(R (R Z7453 u16 16) u80 80),(R u109 (R u106 Z2360 106) 109),(R u109 (R u106 Z2360 106) 109)⟩,Z3680⟩,⟨⟨(R Z774 u80 80),(R (R Z5072 u63 63) u127 127),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u106 Z1753 106),(R (R Z6176 u16 16) u80 80),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u49 Z2589 49),Z7843,(R u49 Z2589 49),(R u49 Z2589 49)⟩,(R Z4090 u103 103)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4514,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1173 u24 24),(R Z5299 u120 120),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z1974,Z6840,Z1974,Z1974⟩,(R (R Z3048 u124 124) u127 127)⟩,⟨⟨(R (R Z350 u72 72) u103 103),(R Z4751 u72 72),(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨Z1409,Z5589,Z1409,Z1409⟩,⟨Z2235,(R (R Z7198 u16 16) u80 80),Z2235,Z2235⟩,Z3464⟩,⟨⟨Z562,(R (R Z4936 u63 63) u127 127),Z562,Z562⟩,⟨(R u93 Z1533 93),(R Z5779 u120 120),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨Z2435,(R (R Z7477 u16 16) u80 80),Z2435,Z2435⟩,Z3764⟩,⟨⟨(R u84 Z920 84),(R (R Z5137 u63 63) u127 127),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1819,(R (R Z6330 u16 16) u80 80),Z1819,Z1819⟩,(R u84 Z2664 84),Z4147⟩⟩,⟨⟨⟨Z176,(R (R Z4587 u63 63) u127 127),Z176,Z176⟩,⟨(R u93 Z1281 93),(R (R Z5442 u63 63) u127 127),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2035,(R Z6883 u64 64),Z2035,Z2035⟩,Z3158⟩,⟨⟨Z455,(R (R Z4805 u72 72) u103 103),Z455,Z455⟩,⟨Z1442,(R (R Z5628 u103 103) u120 120),Z1442,Z1442⟩,⟨(R u45 Z2297 45),(R (R Z7401 u16 16) u80 80),(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3536⟩,⟨⟨(R (R Z613 u80 80) u108 108),Z4991,(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R u93 Z1593 93),(R (R (R Z5827 u63 63) u103 103) u127 127),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2510 113),Z7707,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3873⟩,⟨⟨(R u88 (R u84 Z1021 84) 88),Z5178,(R u88 (R u84 Z1021 84) 88),(R u88 (R u84 Z1021 84) 88)⟩,⟨(R u44 Z1835 44),Z6366,(R u44 Z1835 44),(R u44 Z1835 44)⟩,Z2753,Z4183⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z4202,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u88 (R u84 Z1028 84) 88),(R (R Z5186 u63 63) u127 127),(R u88 (R u84 Z1028 84) 88),(R u88 (R u84 Z1028 84) 88)⟩,⟨Z1847,Z6416,Z1847,Z1847⟩,Z2778⟩,⟨⟨(R Z189 u72 72),Z4602,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1304,Z5459,Z1304,Z1304⟩,⟨Z2040,(R (R Z6933 u16 16) u80 80),Z2040,Z2040⟩,Z3195⟩,⟨⟨Z476,(R Z4814 u72 72),Z476,Z476⟩,⟨Z1451,(R Z5643 u120 120),Z1451,Z1451⟩,⟨(R u45 Z2312 45),(R (R Z7407 u16 16) u80 80),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3563⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z5007,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R (R Z1629 u16 16) u64 64),(R Z5853 u120 120),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2515 113),Z7723,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3879⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4334,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u93 Z1083 93),(R (R Z5234 u63 63) u127 127),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u109 Z1917 109),(R Z6670 u64 64),(R u109 Z1917 109),(R u109 Z1917 109)⟩,Z2843⟩,⟨⟨Z263,(R (R (R Z4647 u63 63) u103 103) u127 127),Z263,Z263⟩,⟨Z1349,(R (R (R Z5505 u63 63) u120 120) u127 127),Z1349,Z1349⟩,⟨(R u109 (R u106 Z2115 106) 109),Z7032,(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,Z3328⟩,⟨⟨(R u106 Z504 106),(R Z4857 u72 72),(R u106 Z504 106),(R u106 Z504 106)⟩,⟨(R u93 Z1489 93),Z5700,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2329,(R (R Z7441 u16 16) u80 80),Z2329,Z2329⟩,Z3632⟩,⟨⟨Z722,Z5049,Z722,Z722⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6008,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2550 113),Z7782,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z4050⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4434,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u88 Z1135 88),(R Z5273 u120 120),(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨Z1956,(R (R Z6788 u16 16) u80 80),Z1956,Z1956⟩,(R u106 Z2989 106)⟩,⟨⟨Z305,(R (R Z4731 u63 63) u127 127),Z305,Z305⟩,⟨Z1383,(R Z5560 u103 103),Z1383,Z1383⟩,⟨(R u106 Z2187 106),Z7139,(R u106 Z2187 106),(R u106 Z2187 106)⟩,Z3417⟩,⟨⟨Z548,(R (R (R (R Z4900 u63 63) u72 72) u120 120) u127 127),Z548,Z548⟩,⟨(R u29 Z1506 29),(R (R Z5742 u63 63) u127 127),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2365 109),(R (R Z7459 u16 16) u80 80),(R u109 Z2365 109),(R u109 Z2365 109)⟩,Z3733⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5104,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1770,(R (R Z6298 u16 16) u80 80),Z1770,Z1770⟩,(R u113 Z2604 113),Z4114⟩⟩,⟨⟨⟨Z139,Z4531,Z139,Z139⟩,⟨(R u88 Z1182 88),(R (R (R Z5309 u63 63) u120 120) u127 127),(R u88 Z1182 88),(R u88 Z1182 88)⟩,⟨Z1987,Z6848,Z1987,Z1987⟩,(R u60 Z3061 60)⟩,⟨⟨Z360,(R (R (R Z4767 u63 63) u72 72) u127 127),Z360,Z360⟩,⟨Z1416,(R Z5609 u103 103),Z1416,Z1416⟩,⟨(R Z2240 u108 108),(R (R Z7294 u16 16) u80 80),(R Z2240 u108 108),(R Z2240 u108 108)⟩,Z3495⟩,⟨⟨(R u44 Z569 44),(R (R Z4965 u63 63) u127 127),(R u44 Z569 44),(R u44 Z569 44)⟩,⟨(R u29 Z1554 29),(R Z5794 u103 103),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R (R Z2483 u80 80) u108 108),(R (R (R Z7482 u16 16) u64 64) u80 80),(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩,Z3800⟩,⟨⟨Z953,(R (R Z5156 u63 63) u127 127),Z953,Z953⟩,⟨Z1824,(R (R Z6340 u16 16) u80 80),Z1824,Z1824⟩,(R u113 Z2714 113),(R Z4158 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4220,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u88 (R u84 Z1034 84) 88),Z5212,(R u88 (R u84 Z1034 84) 88),(R u88 (R u84 Z1034 84) 88)⟩,⟨Z1856,Z6520,Z1856,Z1856⟩,(R Z2783 u120 120)⟩,⟨⟨(R u65 Z227 65),Z4615,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1322,Z5475,Z1322,Z1322⟩,⟨Z2045,(R (R Z6938 u16 16) u80 80),Z2045,Z2045⟩,Z3209⟩,⟨⟨(R u106 Z489 106),(R (R (R Z4825 u63 63) u72 72) u127 127),(R u106 Z489 106),(R u106 Z489 106)⟩,⟨(R u29 Z1468 29),(R (R Z5652 u63 63) u127 127),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2316 109),(R (R Z7414 u16 16) u80 80),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3574⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z5023,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u88 Z1637 88),(R Z5864 u120 120),(R u88 Z1637 88),(R u88 Z1637 88)⟩,⟨(R u113 Z2519 113),Z7735,(R u113 Z2519 113),(R u113 Z2519 113)⟩,(R (R Z4019 u72 72) u103 103)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4362,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1102,(R Z5243 u120 120),Z1102,Z1102⟩,⟨Z1937,Z6704,Z1937,Z1937⟩,(R (R Z2865 u24 24) u64 64)⟩,⟨⟨Z281,(R (R Z4690 u63 63) u127 127),Z281,Z281⟩,⟨Z1355,Z5527,Z1355,Z1355⟩,⟨(R u109 Z2128 109),(R (R Z7071 u16 16) u80 80),(R u109 Z2128 109),(R u109 Z2128 109)⟩,Z3339⟩,⟨⟨Z518,(R (R (R Z4867 u63 63) u72 72) u127 127),Z518,Z518⟩,⟨(R u93 Z1494 93),Z5712,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2337 45),(R (R Z7445 u16 16) u80 80),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3642⟩,⟨⟨(R Z747 u16 16),(R (R Z5056 u63 63) u127 127),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1735,Z6030,Z1735,Z1735⟩,⟨(R u113 Z2554 113),Z7806,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z4070⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4462,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1146,(R Z5281 u120 120),Z1146,Z1146⟩,⟨Z1966,(R (R (R Z6792 u16 16) u64 64) u80 80),Z1966,Z1966⟩,(R Z2994 u124 124)⟩,⟨⟨Z315,(R Z4736 u72 72),Z315,Z315⟩,⟨Z1393,(R Z5573 u120 120),Z1393,Z1393⟩,⟨(R u44 Z2197 44),Z7148,(R u44 Z2197 44),(R u44 Z2197 44)⟩,Z3454⟩,⟨⟨Z555,(R Z4913 u103 103),Z555,Z555⟩,⟨(R u29 Z1510 29),(R (R (R Z5749 u63 63) u120 120) u127 127),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u45 Z2386 45),(R (R Z7464 u16 16) u80 80),(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3741⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z5114 u63 63) u127 127),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1800,(R (R Z6310 u16 16) u80 80),Z1800,Z1800⟩,(R u113 Z2616 113),(R (R Z4120 u63 63) u127 127)⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4546,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u88 (R u84 Z1228 84) 88),(R Z5427 u120 120),(R u88 (R u84 Z1228 84) 88),(R u88 (R u84 Z1228 84) 88)⟩,⟨Z1999,Z6857,Z1999,Z1999⟩,(R u60 (R u44 Z3072 44) 60)⟩,⟨⟨(R (R Z378 u16 16) u24 24),(R (R Z4776 u72 72) u103 103),(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨(R u60 Z1423 60),Z5619,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u60 (R u44 Z2250 44) 60),(R (R Z7301 u16 16) u80 80),(R u60 (R u44 Z2250 44) 60),(R u60 (R u44 Z2250 44) 60)⟩,Z3505⟩,⟨⟨(R u44 Z581 44),(R (R Z4978 u63 63) u127 127),(R u44 Z581 44),(R u44 Z581 44)⟩,⟨(R u29 Z1565 29),(R (R Z5806 u63 63) u127 127),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R (R Z2487 u80 80) u108 108),(R (R Z7486 u16 16) u80 80),(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩,Z3827⟩,⟨⟨(R Z959 u20 20),Z5163,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1828,(R (R Z6344 u16 16) u80 80),Z1828,Z1828⟩,Z2734,Z4167⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4240 u120 120),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u29 Z1050 29),Z5217,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨(R Z1866 u108 108),Z6536,(R Z1866 u108 108),(R Z1866 u108 108)⟩,Z2797⟩,⟨⟨Z244,(R Z4626 u103 103),Z244,Z244⟩,⟨Z1329,(R (R Z5484 u103 103) u120 120),Z1329,Z1329⟩,⟨Z2049,(R (R Z6943 u16 16) u80 80),Z2049,Z2049⟩,(R (R Z3313 u124 124) u127 127)⟩,⟨⟨Z496,(R Z4833 u72 72),Z496,Z496⟩,⟨(R u29 Z1476 29),Z5666,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 Z2320 109),(R (R Z7420 u16 16) u80 80),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3613⟩,⟨⟨(R Z693 u16 16),(R Z5030 u103 103),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u88 Z1647 88),(R (R Z5970 u16 16) u80 80),(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u49 Z2525 49),Z7742,(R u49 Z2525 49),(R u49 Z2525 49)⟩,(R Z4032 u72 72)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4374,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1117 u24 24),(R (R Z5257 u63 63) u127 127),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1946,(R (R Z6764 u16 16) u80 80),Z1946,Z1946⟩,(R u113 Z2934 113)⟩,⟨⟨Z292,(R (R Z4706 u63 63) u127 127),Z292,Z292⟩,⟨Z1359,Z5536,Z1359,Z1359⟩,⟨(R u106 Z2179 106),(R (R Z7077 u16 16) u80 80),(R u106 Z2179 106),(R u106 Z2179 106)⟩,Z3357⟩,⟨⟨Z539,(R (R (R Z4875 u63 63) u72 72) u127 127),Z539,Z539⟩,⟨(R u93 Z1498 93),Z5720,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2357 109),(R (R Z7450 u16 16) u80 80),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3675⟩,⟨⟨(R Z771 u80 80),(R Z5065 u103 103),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1750,(R (R Z6110 u16 16) u80 80),Z1750,Z1750⟩,⟨(R u49 Z2576 49),Z7840,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z4086⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4482 u103 103),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1169 u24 24),(R Z5287 u103 103),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1971,Z6831,Z1971,Z1971⟩,Z3045⟩,⟨⟨(R Z347 u72 72),(R (R Z4743 u72 72) u103 103),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1406,(R (R Z5586 u63 63) u127 127),Z1406,Z1406⟩,⟨Z2230,(R (R Z7173 u16 16) u80 80),Z2230,Z2230⟩,Z3460⟩,⟨⟨Z559,(R Z4929 u103 103),Z559,Z559⟩,⟨(R u93 Z1530 93),(R (R Z5764 u103 103) u120 120),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2409 109),(R (R Z7474 u16 16) u80 80),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3761⟩,⟨⟨(R Z906 u20 20),Z5125,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1815,(R (R Z6318 u16 16) u80 80),Z1815,Z1815⟩,(R u60 Z2633 60),Z4138⟩⟩,⟨⟨⟨(R Z166 u20 20),(R Z4559 u103 103),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R (R u88 (R Z1251 u72 72) 88) u120 120),(R Z5435 u103 103),(R (R u88 (R Z1251 u72 72) 88) u120 120),(R (R u88 (R Z1251 u72 72) 88) u120 120)⟩,⟨Z2032,Z6869,Z2032,Z2032⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨(R u65 Z440 65),(R Z4799 u72 72),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u60 Z1432 60),(R (R Z5624 u63 63) u127 127),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u44 Z2260 44),(R Z7369 u64 64),(R u44 Z2260 44),(R u44 Z2260 44)⟩,Z3531⟩,⟨⟨Z594,(R Z4983 u103 103),Z594,Z594⟩,⟨(R u93 Z1582 93),(R (R (R Z5813 u63 63) u120 120) u127 127),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2507 113),Z7589,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3861⟩,⟨⟨Z988,(R (R Z5168 u103 103) u120 120),Z988,Z988⟩,⟨(R u44 Z1832 44),Z6352,(R u44 Z1832 44),(R u44 Z1832 44)⟩,Z2749,(R Z4175 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4313,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u93 Z1070 93),Z5225,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1871,Z6580,Z1871,Z1871⟩,(R (R Z2836 u103 103) u120 120)⟩,⟨⟨Z258,(R (R Z4635 u103 103) u120 120),Z258,Z258⟩,⟨Z1343,(R (R Z5498 u63 63) u127 127),Z1343,Z1343⟩,⟨(R (R (R Z2080 u72 72) u103 103) u120 120),Z6987,(R (R (R Z2080 u72 72) u103 103) u120 120),(R (R (R Z2080 u72 72) u103 103) u120 120)⟩,Z3317⟩,⟨⟨(R u106 Z500 106),(R Z4850 u72 72),(R u106 Z500 106),(R u106 Z500 106)⟩,⟨(R u93 Z1485 93),(R Z5682 u103 103),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2324 109),(R (R Z7436 u16 16) u80 80),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3617⟩,⟨⟨(R Z718 u80 80),(R Z5043 u120 120),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5992,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2530 49),(R Z7758 u64 64),(R u49 Z2530 49),(R u49 Z2530 49)⟩,(R (R (R Z4045 u63 63) u72 72) u127 127)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4419 u63 63) u127 127),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u88 Z1122 88),Z5266,(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z1950,(R (R Z6783 u16 16) u80 80),Z1950,Z1950⟩,(R u60 Z2947 60)⟩,⟨⟨(R Z296 u72 72),(R (R (R Z4718 u63 63) u120 120) u127 127),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1369,(R (R Z5550 u63 63) u127 127),Z1369,Z1369⟩,⟨(R (R u106 Z2183 106) u108 108),(R (R (R Z7081 u16 16) u64 64) u80 80),(R (R u106 Z2183 106) u108 108),(R (R u106 Z2183 106) u108 108)⟩,Z3393⟩,⟨⟨Z544,(R (R Z4894 u72 72) u120 120),Z544,Z544⟩,⟨(R u29 Z1502 29),(R Z5727 u103 103),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 (R u106 Z2361 106) 109),(R (R Z7455 u16 16) u80 80),(R u109 (R u106 Z2361 106) 109),(R u109 (R u106 Z2361 106) 109)⟩,Z3682⟩,⟨⟨Z776,Z5088,Z776,Z776⟩,⟨(R u106 Z1755 106),(R (R Z6234 u16 16) u80 80),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u49 Z2590 49),(R Z7852 u64 64),(R u49 Z2590 49),(R u49 Z2590 49)⟩,(R Z4092 u103 103)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4518,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u88 Z1177 88),(R (R Z5302 u63 63) u127 127),(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨Z1975,Z6842,Z1975,Z1975⟩,(R (R Z3050 u124 124) u127 127)⟩,⟨⟨(R (R Z351 u72 72) u103 103),(R Z4754 u72 72),(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨Z1410,(R (R Z5597 u63 63) u127 127),Z1410,Z1410⟩,⟨(R Z2236 u108 108),(R (R Z7199 u16 16) u80 80),(R Z2236 u108 108),(R Z2236 u108 108)⟩,Z3465⟩,⟨⟨Z563,Z4952,Z563,Z563⟩,⟨(R u93 Z1534 93),(R (R Z5782 u63 63) u127 127),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R (R Z7478 u16 16) u64 64) u80 80),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3765⟩,⟨⟨(R u84 Z921 84),(R Z5140 u103 103),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R u44 Z1820 44),(R (R Z6332 u16 16) u80 80),(R u44 Z1820 44),(R u44 Z1820 44)⟩,(R u84 Z2670 84),Z4152⟩⟩,⟨⟨⟨(R u84 Z177 84),(R (R Z4588 u63 63) u127 127),(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R u93 Z1286 93),Z5449,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2036,(R (R Z6886 u16 16) u80 80),Z2036,Z2036⟩,(R Z3180 u64 64)⟩,⟨⟨Z459,(R Z4808 u72 72),Z459,Z459⟩,⟨(R u84 Z1444 84),(R Z5630 u103 103),(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u45 Z2299 45),(R (R Z7402 u16 16) u80 80),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3538⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z4997,(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨(R Z1604 u127 127),(R (R (R Z5831 u63 63) u103 103) u127 127),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u113 Z2511 113),Z7710,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3874⟩,⟨⟨(R u88 (R u84 Z1022 84) 88),(R Z5179 u120 120),(R u88 (R u84 Z1022 84) 88),(R u88 (R u84 Z1022 84) 88)⟩,⟨(R u44 Z1836 44),Z6368,(R u44 Z1836 44),(R u44 Z1836 44)⟩,Z2754,(R (R Z4186 u63 63) u127 127)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24332 ok24332)
